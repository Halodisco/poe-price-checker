#!/usr/bin/env python3
"""PoE prices - everything in ONE file: the price engine, its base (trade-site connection, limits, stat list, poe.ninja, craft advice)
and both overlays.

Start (when you log into the game):   py poe_prices.py
    -> the Ctrl+D price overlay, plus the Ctrl+F craft overlay in a second process. Close the window (or Ctrl+C) to stop both.
    py poe_prices.py --price      only the Ctrl+D price overlay
    py poe_prices.py --craft      only the Ctrl+F craft overlay
    py poe_prices.py --demo       test the look of the price box without the game
Engine commands (testing / sales tracking):
    py -I poe_prices.py engine track 8      once a day: record which priced listings disappeared (were most likely bought)
    py -I poe_prices.py engine eval         how close the engine's prices were to what sold
    py -I poe_prices.py engine price item.txt
Settings: poe_overlay_config.json (Ctrl+D) and poe_craft_config.json (Ctrl+F), next to this file.
Logs, only when KEEP_LOG is on: engine_price_log.jsonl, engine_watch.json, engine_sales.jsonl. Saved: engine_rate.json (last divine rate read),
engine_league.json (last league found), next to this file.

Each part below is the code of one former file. THIS file is the one to edit: the old checker's own pricing and the old-vs-engine
`compare` command were removed 2026-11-10 (the copies in old_checker_archive are history only).
"""
import os, subprocess, sys, types

VERSION = "1.0.73"

HERE = os.path.dirname(os.path.abspath(__file__))
_PARTS = {}


# ========================================================================================================================
# PART: poe_price_engine_base  (was poe_price_engine_base.py)
# ========================================================================================================================
_PARTS['poe_price_engine_base'] = r'''#!/usr/bin/env python3
"""The engine's base: the trade-site connection and its rate limits, the stat list, item reading, league / divine rate,
and poe.ninja prices. It no longer prices items itself (the old checker's own pricing was removed 2026-11-10;
the engine below does all pricing). Python 3.8+, no extra packages.

Optional: set POESESSID env var if the trade site returns HTTP 403.
"""
import gzip, http.client, json, math, os, re, statistics, sys, threading, time, urllib.error, urllib.parse, urllib.request
from datetime import datetime, timezone

BASE = "https://www.pathofexile.com"
UA = "poe-price-checker/1.0 (personal use)"
LOCAL_RE = re.compile(r"Claw|Dagger|Sword|Axe|Mace|Sceptre|Stave|Staff|Bow|Wand|Shield|Gloves|Boots|Helmet|Body Armour", re.I)
_stats, _last = {}, [0.0]
_twins = {}     # (text with every number as "#", type) -> the site's texts it could be (see load_stats)
_choices = {}   # (full text, type) -> ["stat id|choice number"] for stats whose value is picked from a list (see load_stats)
# rares are searched by item category (stats only), not by exact base type
CATEGORY = {"Boots": "armour.boots", "Helmets": "armour.helmet", "Gloves": "armour.gloves", "Body Armours": "armour.chest",
            "Shields": "armour.shield", "Quivers": "armour.quiver", "Amulets": "accessory.amulet", "Rings": "accessory.ring",
            "Belts": "accessory.belt", "Wands": "weapon.wand", "Claws": "weapon.claw", "Daggers": "weapon.dagger",
            "Rune Daggers": "weapon.runedagger", "Sceptres": "weapon.sceptre", "Bows": "weapon.bow", "Staves": "weapon.staff",
            "Warstaves": "weapon.warstaff", "One Hand Swords": "weapon.onesword", "Thrusting One Hand Swords": "weapon.onesword",
            "Two Hand Swords": "weapon.twosword", "One Hand Axes": "weapon.oneaxe", "Two Hand Axes": "weapon.twoaxe",
            "One Hand Maces": "weapon.onemace", "Two Hand Maces": "weapon.twomace", "Jewels": "jewel.base", "Abyss Jewels": "jewel.abyss"}


_call_lock = threading.Lock()


def call(method, path, body=None):
    """One trade-site request, throttled to stay under GGG's rate limits. One request at a time: the overlay's price check,
    craft advisor and divine-rate update run in separate threads and would otherwise break the spacing between requests."""
    with _call_lock:
        return _call(method, path, body)


def call_all(paths):
    """Several GETs that are all needed anyway (both pages of listings), sent together (0.4 s apart) instead of each waiting for the
    one before: on a slow evening the site takes 3-7 s per answer (2026-12-23). Same number of requests, same limits. -> answers in order"""
    out, errs = [None] * len(paths), [None] * len(paths)
    def one(i):
        try:
            out[i] = _call("GET", paths[i])
        except Exception as e:
            errs[i] = e
    with _call_lock:
        ts = [threading.Thread(target=one, args=(i,), daemon=True) for i in range(1, len(paths))]
        for t in ts:
            t.start()
        one(0)
        for t in ts:
            t.join()
    bad = next((e for e in errs if e), None)
    if bad:
        raise bad
    return out


# ---- GGG rate limits. Every response says the rules for that kind of request ("8:10:60,15:60:120,60:300:1800" = at most 8 per 10 s,
# 15 per 60 s, 60 per 300 s; breaking one locks you out for the last number of seconds) and how many requests were already made in
# each window (that count includes the OTHER overlay too: limits are per connection). Requests are spaced so no rule is ever reached.
_rl = {}           # request kind -> {"rules": [(max hits, period s)], "times": [request times], "blocked_until": t}
MAX_RL_WAIT = 45   # longer than this: stop and tell the user instead of freezing the overlay
_rl_gate = threading.RLock()   # the record and the spacing: one request at a time checks the limits and is written down (see call_all)


def _rl_kind(path):
    for k in ("search", "fetch", "exchange", "data"):
        if path.startswith("/api/trade/" + k):
            return k
    return "other"


# The limits are per connection, but each program keeps its own record: the price overlay, the craft overlay and a command-line
# run are separate programs, and a program's FIRST request knew nothing of what the others had just sent (2026-11-12: a run started
# seconds after another one's 5 searches was refused, 60 s lockout; the site then showed 23 of 30 searches used in 5 minutes).
# So the record is shared in a small file next to the script: read before every request, written after every response.
try:
    RL_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "engine_ratelimit.json")
except NameError:
    RL_PATH = os.path.join(os.getcwd(), "engine_ratelimit.json")


def _rl_load():
    """Merge what the other programs recorded into this one's record."""
    try:
        with open(RL_PATH, encoding="utf-8") as f:
            saved = json.load(f)
    except Exception:
        return
    now = time.time()
    for kind, sv in saved.items():
        try:
            st = _rl.setdefault(kind, {"rules": [], "times": []})
            longest = max([p for _, p in (st["rules"] or sv.get("rules") or [])] + [300])
            st["times"] = sorted(t for t in set(st["times"]) | set(sv.get("times", [])) if now - t < longest)
            if not st["rules"] and sv.get("rules"):
                st["rules"] = [tuple(r) for r in sv["rules"]]
            if sv.get("extra_at", 0) > st.get("extra_at", 0):   # the newest reading of "requests made by something else"
                st["extra"], st["extra_at"] = list(sv.get("extra", [])), sv["extra_at"]
            st["blocked_until"] = max(st.get("blocked_until", 0), sv.get("blocked_until", 0))
        except Exception:
            pass


def swap_in(tmp, path):
    """Swap a written temporary file in. Retried: on Windows the swap fails while the price check and the craft check (two
    processes) have the file open at the same moment - the save was then lost and the .tmp left behind (bug hunt, 2026-12-11)."""
    for i in range(4):
        try:
            os.replace(tmp, path)
            return
        except OSError:
            if i == 3:
                try:
                    os.remove(tmp)
                except OSError:
                    pass
                raise
            time.sleep(0.05)


def _rl_save():
    try:
        tmp = "%s.%d.tmp" % (RL_PATH, os.getpid())
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({k: {"rules": st.get("rules", []), "times": st.get("times", []), "extra": st.get("extra", []),
                           "extra_at": st.get("extra_at", 0), "blocked_until": st.get("blocked_until", 0)} for k, st in _rl.items()}, f)
        swap_in(tmp, RL_PATH)
    except Exception:
        pass  # never break a request over the bookkeeping


def _rl_wait(kind):
    """Seconds to wait so the next request of this kind stays one under every limit."""
    _rl_load()
    st = _rl.get(kind)
    if not st:
        return 0.0
    now = time.time()
    wait = max(0.0, st.get("blocked_until", 0) - now)
    for hits, period in st["rules"]:
        recent = sorted(t for t in st["times"] + st.get("extra", []) if now - t < period)
        allowed = max(1, hits - 1)  # keep one request spare
        if len(recent) >= allowed:
            wait = max(wait, period - (now - recent[len(recent) - allowed]) + 0.5)
    return wait


def _rl_update(kind, headers, sent):
    """Read the limit rules and the current counts from a response."""
    with _rl_gate:
        _rl_read(kind, headers, sent)


def _rl_read(kind, headers, sent):
    try:
        st = _rl.setdefault(kind, {"rules": [], "times": []})
        if sent not in st["times"]:   # normally there since it was sent (see _call)
            st["times"].append(sent)
        rules, now = [], time.time()
        known = list(st["times"])   # every program's own requests (shared file) ...
        extra = []                  # ... plus what the site counts beyond those (the browser, anything else): worked out anew each time
        for name in (headers.get("X-Rate-Limit-Rules") or "").split(","):
            name = name.strip()
            lim, state = headers.get("X-Rate-Limit-%s" % name), headers.get("X-Rate-Limit-%s-State" % name)
            if not lim:
                continue
            lims = [tuple(int(x) for x in part.split(":")) for part in lim.split(",")]
            states = [tuple(int(x) for x in part.split(":")) for part in (state or "").split(",") if part]
            for (hits, period, _pen) in lims:
                rules.append((hits, period))
                used = next((h for h, p, _ in states if p == period), 0)
                mine = len([t for t in known + extra if now - t < period])
                if used > mine:  # requests from the browser (or anything not in the shared record): count them too. The site doesn't
                    more = used - mine  # say WHEN they were made, so they are spread evenly over the window (one is always kept spare)
                    extra += [now - period * (i + 1) / (more + 1) for i in range(more)]
            for (_h, _p, active) in states:
                if active > 0:  # already locked out
                    st["blocked_until"] = now + active
        if rules:
            st["rules"] = rules
            longest = max(p for _, p in rules)
            st["times"] = [t for t in st["times"] if now - t < longest]
            st["extra"], st["extra_at"] = extra, now
        retry = headers.get("Retry-After")
        if retry:   # refused: every program waits it out, not only this one
            st["blocked_until"] = max(st.get("blocked_until", 0), now + int(retry) + 1)
    except Exception:
        pass  # never break a request over the bookkeeping
    _rl_save()


def _call(method, path, body=None):
    # baseline spacing; the site's own limits (below) can make it wait longer. Was 4.2 / 1.3 s, which made a 5-search check take
    # 21 s although a search answers in about 0.5 s. The site allows searches 5 per 10 s, 15 per 60 s, 30 per 300 s and fetches
    # 12 per 4 s, 16 per 12 s, 50 per 300 s (read live 2026-11-12): a single check may go faster, the limits below still hold.
    gap = 2.5 if method == "POST" else 0.4   # 2.5 s: never more than 4 searches in 10 s from spacing alone (the limit is 5)
    headers = {"User-Agent": UA, "Accept": "application/json"}
    if os.environ.get("POESESSID"):
        headers["Cookie"] = "POESESSID=" + os.environ["POESESSID"]
    data = None
    if body is not None:
        data = json.dumps(body).encode()
        headers["Content-Type"] = "application/json"
    kind = _rl_kind(path)
    net_retry = False
    for _ in range(4):
        with _rl_gate:
            wait, gap = gap - (time.time() - _last[0]), 0.4   # (a retry has waited already)
            if wait > 0:
                time.sleep(wait)
            waited = 0
            while True:   # looked at again after each wait: the craft advisor's own process may have searched meanwhile
                w = _rl_wait(kind)
                if w <= 0:
                    break
                w += os.getpid() % 10 * 0.05   # (two programs waiting for the same moment don't wake together)
                if waited + w > MAX_RL_WAIT + 0.5:
                    raise RuntimeError("Trade site limit almost reached - wait about %d seconds, then try again" % math.ceil(w))
                time.sleep(w)
                waited += w
            _last[0] = sent = time.time()
            # written down when it is SENT, not when it is answered: another request must count it while it is still under way
            _rl.setdefault(kind, {"rules": [], "times": []})["times"].append(sent)
            _rl_save()
        req = urllib.request.Request(BASE + path, data=data, headers=headers, method=method)
        try:
            with urllib.request.urlopen(req, timeout=20) as r:
                _rl_update(kind, r.headers, sent)
                try:
                    d = json.load(r)
                except ValueError:
                    raise RuntimeError("The trade site sent no usable answer (maintenance?) - try again in a few minutes")
                if isinstance(d, dict) and d.get("error") and "result" not in d:
                    raise RuntimeError("The trade site answered: %s" % ((d["error"] or {}).get("message") if isinstance(d["error"], dict) else d["error"]))
                return d
        except urllib.error.HTTPError as e:
            _rl_update(kind, e.headers or {}, sent)
            if e.code == 429:
                try:
                    wait_s = int((e.headers or {}).get("Retry-After", "5")) + 1
                except ValueError:   # a date instead of seconds
                    wait_s = 61
                if wait_s > 20:  # don't hang the page: tell the user instead
                    raise RuntimeError("Trade site rate limit hit - wait about %d seconds, then try again" % wait_s)
                time.sleep(wait_s)
                continue
            if e.code in (502, 503, 504) and not net_retry:
                net_retry = True   # the site's servers hiccupped: one more try
                time.sleep(3)
                continue
            hint = " (it is blocking this connection: try again later)" if e.code == 403 else ""
            raise RuntimeError("Trade site returned HTTP %d%s" % (e.code, hint))
        except (OSError, http.client.HTTPException) as e:
            # dropped connection / TLS hiccup / timeout (2026-11: 5 checks failed on "SSL: UNEXPECTED_EOF" or "handshake timed
            # out", each fine when pasted again): try once more before giving up
            # The request may have reached the site before the connection dropped: count it in the shared record, as the site
            # does (eleventh review, 2026-12-11: retries were counted once by us and twice by the site - how lockouts start).
            # (it is in the record already, since it was sent)
            # a search that timed out AFTER it was sent may have been run by the site: don't send it again (only a failed
            # connection - nothing sent - is retried for searches)
            if method == "POST" and not isinstance(e, urllib.error.URLError):
                raise RuntimeError("The trade site did not answer in time - wait a moment, then try again")
            if net_retry:
                raise RuntimeError("Could not reach the trade site (%s) - check your connection and try again" % (getattr(e, "reason", None) or e))
            net_retry = True
            time.sleep(2)
            continue
    raise RuntimeError("Rate limited repeatedly - wait a minute and retry")


def load_stats():
    if _stats:
        return
    for g in call("GET", "/api/trade/data/stats")["result"]:
        for e in g["entries"]:
            t = e["text"]
            # one stat with a list of choices is listed once per choice, as "stat id|choice number" with the choice's full text
            # (a cluster jewel's "Added Small Passive Skills grant: 12% increased Fire Damage" = enchant.stat_3948993189|13): keep those
            if e["id"].count("|") > 1:
                continue   # "Skills Socketed in your Helmet are Supported by...": the site found 0 for the one tried live (2026-12-25)
            if "|" in e["id"]:
                _choices.setdefault((t.lower(), e["type"]), []).append(e["id"])
            # (two-line stats are kept under their full text, line break included: some Foulborn mods are one - see foulborn_keys)
            loc = t.endswith(" (Local)")
            slot = "local" if loc else "global"
            # ~250 mod texts have more than one id on the trade site (e.g. "+#% chance to Suppress Spell Damage"), and items carry
            # only one of them: keep every id ("alts") and search them all, instead of keeping only the last one read (your fix, 2026-11-08)
            keys = [t.replace(" (Local)", "").lower()]
            q = re.match(r"^(.*) \((staves|shields)\)$", keys[0])  # "... while wielding a Staff (Staves)": the same mod, a local version
            if q:
                keys.append(q.group(1))
            for k in keys:
                d = _stats.setdefault((k, e["type"]), {})
                if d.get(slot) and d[slot] != e["id"]:
                    alts = d.setdefault("alts", {}).setdefault(slot, [])
                    if e["id"] not in alts:
                        alts.append(e["id"])
                else:
                    d[slot] = e["id"]
    # "Socketed Gems are supported by Level # X" on uniques: the site lists an 'indexable_support' id that matches no item (The Broken Crown:
    # 0 found), while the items carry the normal stat, the same number as the implicit version: use that
    for (t, ty), d in _stats.items():
        imp = (_stats.get((t, "implicit")) or {}).get("global", "")
        if ty == "explicit" and "indexable_support" in d.get("global", "") and imp.startswith("implicit.stat_"):
            d["global"] = "explicit." + imp.split(".", 1)[1]
        # the Elder / Shaper ones on rares ("of the Elder": Socketed Gems are Supported by Level 16 Chance to Poison) are stored
        # as "explicit.effect_..." under the text "... Chance to Poison Support" (Skull Paw: 0 found, so no price at all)
        elif ty == "explicit" and "indexable_support" in d.get("global", ""):
            eff = (_stats.get((t + " support", "explicit")) or {}).get("global", "")
            if eff.startswith("explicit.effect_"):
                d["global"] = eff
    # wording that differs between the item and the trade site (fixed lines on uniques): item text -> trade text, value sign
    for item_text, site_text, sign in (("reflects # physical damage to attackers on block", "reflects # to # physical damage to attackers on block", 1),
                                       ("-#% to amount of suppressed spell damage prevented", "prevent +#% of suppressed spell damage", -1)):
        for ty in ("explicit", "implicit"):
            if (site_text, ty) in _stats and (item_text, ty) not in _stats:
                _stats[(item_text, ty)] = dict(_stats[(site_text, ty)], sign=sign)
    # "Grants Level 22 Intimidating Cry Skill" / "+0.2 metres to Melee Strike Range if..." on the item, "Grants Level # Intimidating Cry" /
    # "+# metre to..." on the site: neither was searched (2026-12-25)
    # (not the Aspects: a beast craft anyone can add. Searched, a quiver with Aspect of the Crab got no price at all)
    for (t, ty), d in list(_stats.items()):
        for item_text in ([t + " skill"] if re.match(r"grants level # (?!aspect of|.*\bskill\b)[^\n]+$", t) else []) + ([t.replace("# metre ", "# metres ")] if "# metre " in t else []):
            _stats.setdefault((item_text, ty), d)
    # stats with fixed numbers in their text ("1 Added Passive Skill is ...", "Grants Level 20 ...") can't be found once the item's numbers
    # become '#': add a '#' version of each. "mask" marks which numbers are real values; fixed numbers are not searched as values.
    alias = {}
    for (t, ty), d in _stats.items():
        if re.search(r"\d", t):
            alias.setdefault((re.sub(r"\d+(?:\.\d+)?", "#", t), ty), []).append(
                dict(d, mask=[tok == "#" for tok in re.findall(r"#|\d+(?:\.\d+)?", t)]))
    # two stats that differ only in a fixed number ("... Onslaught for 4 seconds on Kill" / "for 10 seconds"): see keep_numbers
    for (t, ty), d in list(_stats.items()):
        k = (re.sub(r"\d+(?:\.\d+)?", "#", t), ty)
        if len(alias.get(k, ())) > 1 and k not in _stats and re.search(r"\d", t):
            _twins.setdefault(k, []).append(t)
    for k, ds in alias.items():
        if k not in _stats and len(ds) == 1:  # skip ambiguous ones (two different stats with the same '#' text)
            _stats[k] = ds[0]


def norm(s):
    """'+116(98-123) to Accuracy Rating' -> ('+# to Accuracy Rating', [116.0])"""
    s = re.sub(r"\s+\u2014.*$", "", s)
    s = re.sub(r"\(\d+(?:\.\d+)?-\d+(?:\.\d+)?\)", "", s)
    nums = [float(x) for x in re.findall(r"\d+(?:\.\d+)?", s)]
    return re.sub(r"\d+(?:\.\d+)?", "#", s).strip(), nums


def parse_item(text):
    lines = [l.strip() for l in text.strip().splitlines() if l.strip()]
    it = {"class": "", "rarity": "", "name": "", "base": "", "corrupted": False, "lines": []}
    for l in lines:
        if l.startswith("Item Class:"):
            it["class"] = l.split(":", 1)[1].strip()
        elif l.startswith("Rarity:"):
            it["rarity"] = l.split(":", 1)[1].strip()
    start = next((n for n, l in enumerate(lines) if l.startswith("Rarity:")), None)
    if start is None:
        raise ValueError("No 'Rarity:' line found - paste the full item text")
    names = []
    for l in lines[start + 1:]:
        if l.startswith("--"):
            break
        names.append(l)
    if it["rarity"] not in ("Rare", "Unique"):
        raise ValueError("Only Rare and Unique items are supported (got %s)" % (it["rarity"] or "unknown"))
    if len(names) < 2:
        raise ValueError("Could not read item name and base type")
    it["name"], it["base"] = names[0], names[1]
    # Foulborn uniques: the trade site knows them by the plain name plus its "Foulborn" filter (the full name was refused with
    # HTTP 400: Foulborn The Formless Inferno, Foulborn Hand of Thought and Motion)
    # states that change what a rare is worth to a crafter (a fractured mod can't be lost; mirrored / split ones can't be changed)
    for flag, line in (("fractured", "Fractured Item"), ("synthesised", "Synthesised Item"), ("mirrored", "Mirrored"), ("split", "Split")):
        it[flag] = line in lines
    # "Synthesised Topaz Ring": the trade site knows the base as plain "Topaz Ring" plus its synthesised filter (the full name was
    # refused with HTTP 400: Circle of Regret, 2026-12-18)
    if it["base"].startswith("Synthesised "):
        it["base"], it["synthesised"] = it["base"][len("Synthesised "):], True
    it["foulborn"] = it["rarity"] == "Unique" and it["name"].startswith("Foulborn ")
    if it["foulborn"]:
        it["name"] = it["name"][len("Foulborn "):]
    # Vestigial uniques (Legion's Crystal of Permutation): "Vestigial <base>" on the base line, with an implicit from another unique
    it["vestigial"] = it["rarity"] == "Unique" and it["base"].startswith("Vestigial ")
    if it["vestigial"]:
        it["base"] = it["base"][len("Vestigial "):]
    # weapon stats: searched as DPS filters instead of separate damage / attack speed mods
    pairs = lambda l: [(float(a), float(b)) for a, b in re.findall(r"(\d+(?:\.\d+)?)-(\d+(?:\.\d+)?)", l.split(":", 1)[1])]
    phys = ele = 0.0
    aps = 0.0
    for l in lines:
        if l.startswith("Physical Damage:"):
            phys = sum((a + b) / 2 for a, b in pairs(l))
        elif l.startswith(("Elemental Damage:",)):
            ele = sum((a + b) / 2 for a, b in pairs(l))
        elif l.startswith("Attacks per Second:"):
            m = re.search(r"\d+(?:\.\d+)?", l.split(":", 1)[1])
            aps = float(m.group()) if m else 0.0
    it["weapon"] = {"pdps": phys * aps, "edps": ele * aps, "aps": aps} if aps and (phys or ele) else None
    for l in lines:
        m = re.match(r"Critical Strike Chance:\s*(\d+(?:\.\d+)?)%", l)
        if m and it["weapon"]:
            it["weapon"]["crit"] = float(m.group(1))
    # armour pieces: total armour / evasion / energy shield (shown on the item) are searched instead of the separate defence mods
    defs = {}
    for l in lines:
        m = re.match(r"(Armour|Evasion Rating|Energy Shield|Ward):\s*(\d+)", l)
        if m:
            defs[{"Armour": "ar", "Evasion Rating": "ev", "Energy Shield": "es", "Ward": "ward"}[m.group(1)]] = int(m.group(2))
    it["defences"] = defs
    qm = next((re.match(r"Quality:\s*\+?(\d+)%", l) for l in lines if l.startswith("Quality:")), None)
    it["quality"] = int(qm.group(1)) if qm else 0
    # largest linked group of sockets ("W-W-W-W-W W" -> 5); only matters for body armours
    it["links"], it["sockets"] = 0, 0
    for l in lines:
        if l.startswith("Sockets:"):
            groups = l.split(":", 1)[1].split()
            it["links"] = max((len(g.split("-")) for g in groups), default=0)
            it["sockets"] = sum(len(g.split("-")) for g in groups)
    kind, under_header, special = "explicit", False, False
    it.update(prefixes=0, suffixes=0, crafted_n=0, headers=False, special_impl=set())
    for l in lines:
        if l.startswith("--"):
            kind, under_header, special = "explicit", False, False
            continue
        if l == "Corrupted":
            it["corrupted"] = True
        if l.startswith("{"):  # advanced-copy header: "{ Prefix Modifier ... }"
            kind = "implicit" if "Implicit" in l else "crafted" if "Master Crafted" in l else "explicit"
            # random implicits from corruption or the Eater of Worlds / Searing Exarch altars (not the base type's own implicit)
            special = kind == "implicit" and any(s in l for s in ("Corruption", "Eater of Worlds", "Searing Exarch"))
            under_header = True
            it["headers"] = True
            it["prefixes"] += "Prefix Modifier" in l
            it["suffixes"] += "Suffix Modifier" in l
            it["crafted_n"] += "Master Crafted" in l
            continue
        if l.startswith("("):
            continue
        k = kind
        m = re.search(r"\s\((implicit|enchant|crafted|fractured)\)$", l)  # plain-copy tags
        if m:
            k, l = m.group(1), l[:m.start()]
        if k == "fractured":
            k = "explicit"  # a fractured mod is a normal mod for pricing: the site's explicit filter matches fractured mods too
        key, nums = norm(l)
        if special and k == "implicit":
            it["special_impl"].add(key.lower())
        it["lines"].append((key, nums, k, under_header))
    return it


# low-value mods that buyers rarely pay for: on rares they are left out of the search so they can't hide cheaper, better items
FILLER_RE = re.compile(r"accuracy rating|maximum mana|stun and block recovery|light radius|rarity of items|item rarity|reflects|mana regeneration rate|per enemy killed|per enemy hit|trigger a socketed|more cost|stun duration|avoid being|chance to maim on hit|chance to poison on hit|chance to cause bleeding|chance to blind enemies on hit|to strength$|to dexterity$|to intelligence$")


# item types that can have 5 or 6 linked sockets
LINK_CLASSES = {"Body Armours", "Bows", "Staves", "Warstaves", "Two Hand Swords", "Two Hand Axes", "Two Hand Maces"}
ATTACK_ONLY = {"Bows", "Claws", "One Hand Swords", "Thrusting One Hand Swords", "Two Hand Swords", "One Hand Axes", "Two Hand Axes",
               "One Hand Maces", "Two Hand Maces", "Warstaves"}   # weapons that never cast: spell mods on them are dead mods
# accuracy is filler, except a high flat roll on gloves and attack weapons (attack builds pay for it) (your choice, 2026-11-08)
ACCURACY_CLASSES = {"Gloves", "Daggers"} | ATTACK_ONLY
HIGH_ACCURACY = 250


HIGH_ATTR = 40   # a single attribute from +40 is a real stat (top-tier rolls), below it filler


def is_filler(key, value, cls):
    k = key.lower()
    if k == "+# to accuracy rating" and cls in ACCURACY_CLASSES and (value or 0) >= HIGH_ACCURACY:
        return False
    if re.search(r"to (strength|dexterity|intelligence)$", k) and (value or 0) >= HIGH_ATTR:
        # +59 Dex / +46 Int (T1 / T2) were left out as filler, so the search found gloves without them (Bramble Grasp,
        # 2026-12-19: Awakened PoE Trade searched both). They still weigh little and are the first left out if nothing matches.
        return False
    return bool(FILLER_RE.search(k))

# how much a mod adds to an item's price (higher = keep it in the search longest). When nothing matches, the LEAST valuable mod is dropped first.
MOD_VALUE = [(re.compile(r"to level of (all |socketed )?.*gems"), 10), (re.compile(r"suppress spell damage"), 10), (re.compile(r"maximum life$"), 10), (re.compile(r"movement speed"), 9), (re.compile(r"total elemental resistance"), 8),
             (re.compile(r"attack speed|cast speed"), 8), (re.compile(r"chaos resistance"), 7), (re.compile(r"critical strike (chance|multiplier)"), 7),
             (re.compile(r"adds # to # |increased (physical|elemental|spell) damage|damage over time|damage with"), 6),
             (re.compile(r"maximum energy shield|to all attributes|all elemental"), 5), (re.compile(r"to (strength|dexterity|intelligence)$|mana"), 2)]


def mod_value(text):
    for rx, v in MOD_VALUE:
        if rx.search(text):
            return v
    return 4


ARMOUR_CLASSES = {"Gloves", "Boots", "Helmets", "Body Armours", "Shields"}
LOCAL_DEF = re.compile(r"^#% increased (armour|evasion rating|energy shield|armour and evasion|armour and energy shield|evasion and energy shield|armour, evasion and energy shield|ward)$|^\+# to (armour|evasion rating|maximum energy shield|ward)$")
LOCAL_WEAPON = re.compile(r"^#% increased (attack speed|physical damage|critical strike chance)$|^\+# to accuracy rating$|^adds # to # (physical|fire|cold|lightning|chaos) damage$")


def is_local_mod(key, cls):
    """On a unique, defences on armour pieces and speed / damage on weapons are the item's own (Local) stats on the trade site."""
    k = key.lower()
    if cls in ARMOUR_CLASSES:
        return bool(LOCAL_DEF.match(k))
    return bool(LOCAL_RE.search(cls or "")) and bool(LOCAL_WEAPON.match(k))


def to_chaos(price, rate):
    c = {"chaos": 1, "divine": rate}.get(price.get("currency"))
    return price["amount"] * c if c else None


# ---- poe.ninja (a separate site: does not use GGG's trade search limits). Gems are priced from it; uniques show its price as a
# reference and fall back to it when the trade search finds no close copy (your choice, 2026-11-08)
NINJA_URL = "https://poe.ninja/poe1/api/economy/stash/current/item/overview?league=%s&type=%s"
def ninja_slug(league):
    """The league in poe.ninja's page addresses: "Covens" covens, "Hardcore Covens" covenshc."""
    l = league.lower()
    return urllib.parse.quote((l[9:] + "hc" if l.startswith("hardcore ") and l != "hardcore ruthless" else l).replace(" ", ""))


NINJA_PAGE = "https://poe.ninja/poe1/economy/%s/%s?name=%s"
NINJA_UNIQUE_TYPES = ("UniqueArmour", "UniqueWeapon", "UniqueAccessory", "UniqueJewel", "UniqueFlask")
NINJA_MIN_COUNT = 5   # fewer data points than this are 'low confidence' on poe.ninja itself (e.g. a 1500 div Scales of Justice)
_ninja = {}           # (league, type) -> (time read, lines); read again after 30 minutes


_ninja_locks = {}


def ninja_warm(league, types=NINJA_UNIQUE_TYPES, max_age=1800):
    """Read these poe.ninja lists together (each took ~0.5 s, one after another, before the first unique's price)."""
    old = [t for t in types if time.time() - (_ninja.get((league, t)) or (0,))[0] >= max_age]
    ts = [threading.Thread(target=ninja_lines, args=(league, t, max_age), daemon=True) for t in old]
    for t in ts:
        t.start()
    for t in ts:
        t.join()


def ninja_lines(league, typ, max_age=1800):
    hit = _ninja.get((league, typ))
    if hit and time.time() - hit[0] < max_age:
        return hit[1]
    with _ninja_locks.setdefault((league, typ), threading.Lock()):   # already being read by another thread: wait for that one
        return _ninja_read(league, typ, max_age)


_ninja_down = set()   # poe.ninja lists that could not be read, and that no earlier copy is kept of


def _ninja_read(league, typ, max_age):
    hit = _ninja.get((league, typ))
    if hit and time.time() - hit[0] < max_age:
        return hit[1]
    try:
        # compressed: the base-type list is 8 MB plain (the connection dropped it halfway, 2026-12-10) and under 1 MB gzipped
        req = urllib.request.Request(NINJA_URL % (urllib.parse.quote(league), typ),
                                     headers={"User-Agent": UA, "Accept": "application/json", "Accept-Encoding": "gzip"})
        with urllib.request.urlopen(req, timeout=15) as r:
            raw = r.read()
            if r.headers.get("Content-Encoding") == "gzip":
                raw = gzip.decompress(raw)
            lines = json.loads(raw).get("lines", [])
        _ninja_down.discard(typ)
    except Exception:
        lines = hit[1] if hit else []   # poe.ninja down: keep the last list (or none); never breaks a check
        if not lines:
            _ninja_down.add(typ)
        # ...and ask again in 2 minutes, not 30: without the list, which version of a unique mine is isn't known (review, 2026-12-25)
        _ninja[(league, typ)] = (time.time() - max(0, max_age - 120), lines)
        return lines
    _ninja[(league, typ)] = (time.time(), lines)
    return lines


def mod_text(line):
    """A mod line without its numbers, so poe.ninja's "(30-39)% chance ..." and an item's "35(30-39)% chance ..." are the same text."""
    n = r"-?\d+(?:\.\d+)?"
    line = re.sub(r"\s+\u2014 Unscalable Value$", "", line.strip())
    line = re.sub(r"(?:%s)?\(%s-%s\)" % (n, n, n), "#", line)
    return re.sub(n, "#", line).lower()


def ninja_mod_lines(line):
    """The Foulborn mod lines of one poe.ninja entry, as mod_text."""
    return {mod_text(x) for m in line.get("mutatedModifiers") or [] for x in (m.get("text") or "").split("\n") if x.strip()}


def line_pattern(line):
    """One poe.ninja mod line as a pattern an item's line can be tested with: rolled "(24-32)" = any number, fixed numbers exact."""
    n = r"-?\d+(?:\.\d+)?"
    parts = re.split(r"\(%s-%s\)" % (n, n), line.strip().lower())
    return re.compile(n.join(re.escape(p) for p in parts) + r"\Z")


def plain_line(line):
    """An item's mod line as poe.ninja would show it for one copy: "35(30-39)% chance" -> "35% chance"."""
    n = r"-?\d+(?:\.\d+)?"
    return re.sub(r"(?<=\d)\(%s-%s\)" % (n, n), "", re.sub(r"\s+\u2014 Unscalable Value$", "", line.strip())).lower()


def version_lines(entries):
    """What tells the versions of a unique apart (Bubonic Trail: "Has 2 Abyssal Sockets" / "Has 1 Abyssal Socket"): for each
    poe.ninja entry, its explicit lines that not every other entry has too (rolled ranges don't count as a difference)."""
    n = r"-?\d+(?:\.\d+)?"
    texts = []
    for l in entries:
        ls = [x.strip() for m in l.get("explicitModifiers") or [] for x in (m.get("text") or "").split("\n") if x.strip()]
        texts.append({re.sub(r"\(%s-%s\)" % (n, n), "(#)", x).lower(): x for x in ls})
    known = [set(d) for d in texts if d]   # (an entry poe.ninja has no mod lines for says nothing about the others)
    shared = set.intersection(*known) if known else set()
    return [[x for k, x in d.items() if k not in shared] for d in texts]


def same_version(it, entries):
    """The entries that are the same version as mine. One entry, or all alike: those. None recognised: [] - never a guess, versions
    can be 100,000 times apart (Voices with 7 passives 1c, with 1 passive 297,000c)."""
    if len(entries) < 2:
        return entries
    mine = [plain_line(x) for x in it.get("mod_lines") or []]
    best, out = 0, []
    diff = version_lines(entries)
    if not any(diff):
        return entries
    for l, lines in zip(entries, diff):
        if lines and all(any(line_pattern(x).match(y) for y in mine) for x in lines):
            if len(lines) > best:
                best, out = len(lines), []
            if len(lines) == best:
                out.append(l)
    return out


def ninja_unique(it, league):
    """poe.ninja's line for this unique (same name and base, same 5L / 6L), or None. Its price is for any rolls."""
    links = it.get("links", 0) if it["class"] in LINK_CLASSES and it.get("links", 0) >= 5 else 0
    name = ("Foulborn " if it.get("foulborn") else "") + it["name"]   # poe.ninja keeps the Foulborn ones under their own name
    for typ in NINJA_UNIQUE_TYPES:
        found = [l for l in ninja_lines(league, typ) if l.get("name") == name and l.get("baseType") == it["base"]
                 and (l.get("links") or 0) == links]
        if found and it.get("foulborn"):
            # priced per Foulborn mod: only the variant with exactly my Foulborn mod(s), a wrong one could be far off (2026-12-21)
            found = [l for l in found if it.get("foulborn_mods") and ninja_mod_lines(l) == it["foulborn_mods"]]
            if not found:
                return None
        if found:
            # the version is chosen among ALL entries, then a rarely seen one is dropped: never another version's price instead
            versions = len(found) > 1 and any(version_lines(found))
            found = [l for l in same_version(it, found) if (l.get("count") or 0) >= NINJA_MIN_COUNT]
            return dict(max(found, key=lambda l: l.get("listingCount") or 0), _type=typ, _versions=versions) if found else None
    return None


def add_ninja(out, it, league, rate):
    """Uniques: show poe.ninja's price next to the roll-based one; use it when the trade search found no close copy."""
    if it.get("rarity") != "Unique":
        return out
    nl = ninja_unique(it, league)
    if not nl:
        return out
    c = nl["chaosValue"]
    if it.get("vestigial"):
        # poe.ninja has no Vestigial prices: the normal copy's price is only shown, never used
        out["notes"] = "; ".join(x for x in (out.get("notes"), "poe.ninja: %s for a normal copy, without the Vestigial implicit" % (
            ("%g div" % round(c / rate, 2)) if c >= rate else "%gc" % round(c))) if x)
        return out
    out["ninja_chaos"] = c
    note = "poe.ninja: %s for this %s with any rolls (%d listed)" % (("%g div" % round(c / rate, 2)) if c >= rate else "%gc" % round(c),
                                                                      "Foulborn version" if it.get("foulborn") else "version" if nl.get("_versions") else "unique", nl.get("listingCount") or 0)
    if out.get("suggested_chaos") is None and not it.get("any_copy"):   # (Impossible Escape: 10c for any, 23 divine for the best)
        out["suggested_chaos"] = out["fair_chaos"] = tidy(c, rate)
        out["confidence"], out["low_conf"] = "Low", "no close copy on trade: poe.ninja's price for any rolls"
        out["source"] = "poe.ninja price (any rolls)"
        page = {"UniqueArmour": "unique-armours", "UniqueWeapon": "unique-weapons", "UniqueAccessory": "unique-accessories",
                "UniqueJewel": "unique-jewels", "UniqueFlask": "unique-flasks"}[nl["_type"]]
        out["link"] = NINJA_PAGE % (ninja_slug(league), page, urllib.parse.quote(it["name"]))
    out["notes"] = "; ".join(x for x in (out.get("notes"), note) if x)
    return out


VAAL_TIP = 1.25   # the Vaal Orb tip is shown only when the AVERAGE result is worth at least this many times the gem...
VAAL_TIP_MIN = 5   # ...and at least this many chaos more


def vaal_tip(text, league, rate, name, lvl, q, corrupted, price):
    """A gem at its highest level that is worth a Vaal Orb gamble, the likely loss first. Wiki (Vaal Orb): level, quality, Vaal version
    and nothing are 1 in 4 each, level goes up or down (so 1 in 8 for the extra one). Results without a known price count as 0 in the
    average (reviewer, 2026-12-25: comparing only the best prize told people to gamble gems that lose on average)."""
    if corrupted or not re.search(r"^Level:\s*\d+\s*\(Max\)", text, re.M):
        return ""
    show = lambda c: "%g div" % round(c / rate, 2) if c >= rate else "%dc" % round(c) if c >= 1 else "1c"
    gems = [l for l in ninja_lines(league, "SkillGem") if l.get("corrupted") and (l.get("count") or 0) >= NINJA_MIN_COUNT
            and (l.get("listingCount") or 0) >= NINJA_MIN_COUNT]
    worth = lambda nm, level, qs: max((l["chaosValue"] for l in gems if l.get("name") == nm and l.get("gemLevel") == level
                                       and (l.get("gemQuality") or 0) in qs), default=None)
    up, vaal, same = worth(name, lvl + 1, [q]), worth("Vaal " + name, lvl, [q]), worth(name, lvl, [q])
    if same is None or up is None:
        return ""
    if up / 8 + (vaal or 0) / 4 + same / 4 < max(VAAL_TIP * price, price + VAAL_TIP_MIN):
        return ""
    wins = [(1, "1 in 8 makes level %d (%s)" % (lvl + 1, show(up)))] if up > price else []
    if vaal is not None and vaal > price:
        wins.append((2, "1 in 4 makes Vaal %s (%s)" % (name, show(vaal))))
    # the rest is worth at most: unchanged, a better quality (up to 23%), or a Vaal version that isn't worth more than mine
    rest = max(x for x in (same, worth(name, lvl, range(q, min(23, q + 10) + 1)), vaal if vaal is not None and vaal <= price else None) if x is not None)
    # (a better quality alone can be worth more than the gem: Faster Casting 75c, 158c at 23%)
    left = "about %s or less" % show(rest) if rest <= 1.1 * price else "about %s, or up to %s with better quality" % (show(same), show(rest))
    return "Vaal Orb gamble, can't be undone: %d in 8 leave it at %s, %s" % (8 - sum(w for w, _ in wins), left, ", ".join(x for _, x in wins))


GEM_LISTED = 5   # a gem variant with this many listings counts, also when poe.ninja has few data points for it


def gem_check(text, league, rate):
    """Skill / support gems: poe.ninja's price for the same gem, level, quality and corruption (no trade searches)."""
    lines = [l.strip() for l in text.splitlines() if l.strip()]
    i = next(n for n, l in enumerate(lines) if l.startswith("Rarity:"))
    name = lines[i + 1]
    # a Vaal gem has the NORMAL gem's name on top ("Grace") and its own ("Vaal Grace") further down, alone between two dashed lines
    vaal = next((x[0] for x in ([l.strip() for l in s.splitlines() if l.strip()] for s in text.split("--------")[1:]) if len(x) == 1 and x[0].startswith("Vaal ")), None)
    if vaal:   # (a transfigured one is "Vaal Ground Slam (Ground Slam of Earthshaking)" on poe.ninja)
        name = "%s (%s)" % (vaal, name) if " of " in name and any(l.get("name") == "%s (%s)" % (vaal, name) for l in ninja_lines(league, "SkillGem")) else vaal
    lvl_m = next((re.match(r"Level:\s*(\d+)", l) for l in lines if re.match(r"Level:\s*\d+", l)), None)   # the gem's level comes before its requirements
    lvl = int(lvl_m.group(1)) if lvl_m else 1
    q_m = next((re.match(r"Quality:\s*\+?(\d+)%", l) for l in lines if l.startswith("Quality:")), None)
    q = int(q_m.group(1)) if q_m else 0
    corrupted = "Corrupted" in lines
    all_same = [l for l in ninja_lines(league, "SkillGem") if l.get("name") == name and bool(l.get("corrupted")) == corrupted
                and l.get("gemLevel") == lvl]
    # poe.ninja hides variants with few data points; one with few points AND few listings is used only when nothing better exists
    # (marked Low confidence below)
    solid = lambda l: (l.get("count") or 0) >= NINJA_MIN_COUNT or (l.get("listingCount") or 0) >= GEM_LISTED
    # never above a gem that is as good or better: the cheapest with at least my quality (review, 2026-12-25: a 21/0 Trinity was 856c,
    # the 21/20's price, while its own entry said 28c), else the closest lower quality poe.ninja tracks (a 20/23 is priced like a 20/20)
    up, down = ([l for l in all_same if ((l.get("gemQuality") or 0) >= q) == side] for side in (True, False))
    pick = None
    for pool in ([l for l in up if solid(l)], [l for l in down if solid(l)], up, down):
        if pool:
            pick = min(pool, key=lambda l: (l["chaosValue"], abs((l.get("gemQuality") or 0) - q)) if pool[0] in up else (-(l.get("gemQuality") or 0), 0))
            break
    desc = "level %d, %d%% quality%s" % (lvl, q, ", corrupted" if corrupted else "")
    out = {"name": name, "base": "Gem: " + desc, "listings": [], "unmatched": [], "ignored": [], "dead": [], "left_out": [],
           "link": NINJA_PAGE % (ninja_slug(league), "skill-gems", urllib.parse.quote(name)),
           "summary": "poe.ninja, same gem: " + desc, "level": "poe.ninja gem price", "total": 0}
    if not pick:
        out["level"] += ": not tracked for " + desc
        return out
    out["total"] = pick.get("listingCount") or 0
    out["suggested_chaos"] = out["fair_chaos"] = tidy(pick["chaosValue"], rate)
    out["source"] = "poe.ninja price"
    pq = pick.get("gemQuality") or 0
    out["notes"] = "poe.ninja variant %s (%d listed)%s" % (pick.get("variant") or "%d/%d" % (lvl, pq), out["total"],
                                                          "" if pq == q else "; your quality %d%% is priced as %d%%" % (q, pq))
    out["confidence"] = "High" if out["total"] >= 20 and pq == q else "Medium"
    out["low_conf"] = ""
    if out["total"] < 10 and (pick.get("count") or 0) < NINJA_MIN_COUNT:
        out["confidence"] = "Low"
        out["notes"] += "; only %d listed, so check the trade site too" % out["total"]
    if (pick.get("count") or 0) >= NINJA_MIN_COUNT:
        out["tip"] = vaal_tip(text, league, rate, name, lvl, q, corrupted, pick["chaosValue"])
    if not solid(pick):
        out["confidence"], out["low_conf"] = "Low", "poe.ninja has few data points for this gem (it hides it on its site)"
    return out


PERMANENT = {"standard", "hardcore", "ruthless", "hardcore ruthless"}


def trade_leagues():
    """Leagues the trade site can search, newest first, without duplicates."""
    seen = []
    for l in call("GET", "/api/trade/data/leagues").get("result", []):
        if l["id"] not in seen:
            seen.append(l["id"])
    return seen


class LeagueUnsure(RuntimeError):
    """Your characters could not be read just now. leagues = the ones that exist, main = the likeliest."""


UNREAD = "a guess: your characters could not be read (private profile, or a wrong account name in the settings?)"
PRIVATE = "a guess: your last character is in a league without a public trade site"


def detect_league(accounts):
    """Which league to price in: (league, why). Raises LeagueUnsure instead of guessing 3. when the character page did not answer.
    1. the character you last played (if the site flags one), 2. the newest trade league you have a character in,
    3. the current main trade league (softcore, not Ruthless). Solo Self-Found leagues can't trade, so they are skipped."""
    tl = trade_leagues()
    if not tl:
        raise RuntimeError("the trade site sent no list of leagues")
    main = next((l for l in tl if l.lower() not in PERMANENT and not l.lower().startswith(("hardcore", "hc ", "ruthless"))), tl[0])
    chars, down = [], None
    for acc in [a.strip() for a in (accounts or "").split(",") if a.strip()]:
        try:
            url = "%s/character-window/get-characters?accountName=%s&realm=pc" % (BASE, urllib.parse.quote(acc))
            with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": UA}), timeout=15) as r:
                chars += [c for c in json.load(r) if isinstance(c, dict)]
        except Exception as e:
            if not (400 <= getattr(e, "code", 0) < 500 and e.code != 429):   # (4xx: a private profile or a wrong name - it stays so)
                down = e
    last = next((c for c in chars if c.get("lastActive")), None)
    if last and last.get("league") in tl:
        return last["league"], "your last played character (%s)" % last.get("name", "?")
    mine = {c.get("league") for c in chars}
    newest = next((l for l in tl if l in mine and l.lower() not in PERMANENT), None)
    if newest:
        return newest, "newest league you have a character in"
    if down:
        # (a Hardcore player got softcore prices after one failed look-up: reviewer, 2026-12-25)
        err = LeagueUnsure("your characters could not be read: %s" % down)
        err.leagues, err.main = tl, main
        raise err
    if (accounts or "").strip(" ,") and (not chars or (last and "ssf" not in str(last.get("league")).lower())):
        # a private profile, a mistyped name or a private league: the box says so (review, 2026-12-25: a Hardcore player with a
        # private profile got softcore prices without a word)
        return main, UNREAD if not chars else PRIVATE
    return main, "current main trade league"


RATE_OFFERS = 8   # fewer divine sellers than this on the trade site say nothing about the rate


def get_chaos_per_divine(league):
    """Today's chaos per divine: poe.ninja's figure from the game's own Currency Exchange, where nearly everyone trades them now. The
    trade site's bulk offers only when poe.ninja can't be read, and only from RATE_OFFERS sellers up: three of them asking 240 / 270 /
    280 set it to 270 while it was about 215 (your report, 2026-12-25). Returns None if neither works."""
    try:
        req = urllib.request.Request("https://poe.ninja/poe1/api/economy/exchange/current/overview?league=%s&type=Currency" % urllib.parse.quote(league),
                                     headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=15) as r:
            for line in json.load(r).get("lines", []):
                if line.get("id") == "divine" and line.get("primaryValue"):
                    return round(float(line["primaryValue"]), 1)
    except Exception:
        pass
    try:
        res = call("POST", "/api/trade/exchange/" + urllib.parse.quote(league),
                   {"query": {"status": {"option": "online"}, "have": ["chaos"], "want": ["divine"]}, "sort": {"have": "asc"}})
        rates = []
        for v in (res.get("result") or {}).values():
            for o in (v.get("listing", {}).get("offers") or [])[:1]:
                ex, itm = o.get("exchange", {}), o.get("item", {})
                if ex.get("currency") == "chaos" and itm.get("currency") == "divine" and itm.get("amount"):
                    rates.append(ex["amount"] / itm["amount"])
        rates = sorted(rates)[:12]
        if len(rates) >= RATE_OFFERS:
            return round(statistics.median(rates), 1)
    except Exception:
        pass
    return None


def tidy(c, rate, down=False):
    """Round to the NEAREST tidy price: whole chaos under 10c, steps of 5c under a divine, quarter divines up to 5 div, half divines above.
    down=True rounds down to the step instead."""
    near = (lambda x: math.floor(x + 1e-9)) if down else (lambda x: math.floor(x + 0.5))
    d = c / rate
    if d >= 5:
        return near(d * 2) / 2 * rate
    if d >= 1:
        return near(d * 4) / 4 * rate
    if c >= 10:
        return near(c / 5) * 5
    return max(1, near(c))


def open_affixes(it):
    """Free prefix / suffix slots of a rare that can still be crafted on (needs the advanced copy, Ctrl+Alt+C)."""
    if it["rarity"] != "Rare" or it.get("corrupted") or not it.get("headers") or not craft_group(it["class"]):
        return None
    pre, suf = 3 - it["prefixes"], 3 - it["suffixes"]
    return {"prefix": pre, "suffix": suf} if pre > 0 or suf > 0 else None


INC_DEF = {"armour": "ar", "evasion rating": "ev", "evasion": "ev", "energy shield": "es", "ward": "ward"}


def at_20_quality(it):
    """The trade site measures armour / evasion / energy shield and physical DPS as if the item had 20% quality (or its own, if higher).
    Convert my item's shown values the same way, so the searches compare like with like."""
    q = it.get("quality", 0)
    if q >= 20:
        return
    # shown value x 120 / (100 + quality), like weapons: the site's own figure on 10 of 10 chests (live, 2026-12-25). Adding the quality
    # to the item's own "% increased" armour came out up to 11% too low
    it["defences"] = {k: int(round(v * 120.0 / (100 + q))) for k, v in it.get("defences", {}).items()}
    if it.get("weapon"):
        # weapons: the trade site simply takes the shown physical DPS x 1.2 (seen on my own listing, 2026-11-12: shown 166.4, the
        # site says 200; the game-accurate figure with 126% increased Physical Damage is 181, and a search around 181 missed it)
        it["weapon"]["pdps"] = it["weapon"]["pdps"] * 120.0 / (100 + q)


# item types the craft advisor (engine part: `_advise`) knows bench crafts for
CRAFT_CLASSES = {"Gloves", "Boots", "Helmets", "Body Armours", "Shields", "Rings", "Amulets", "Belts", "Quivers"}


def craft_group(cls):
    return cls in CRAFT_CLASSES or CATEGORY.get(cls, "").startswith("weapon.")


'''


# ========================================================================================================================
# PART: poe_price_engine  (was poe_price_engine.py)
# ========================================================================================================================
_PARTS['poe_price_engine'] = r'''#!/usr/bin/env python3
"""poe_price_engine.py - a second, independent PoE 1 price checker ("engine"), built on these ideas:

  1. Understand the item: every trade id of a mod, the TIER and ROLL QUALITY of each roll (from the advanced copy, Ctrl+Alt+C),
     TOTALS where buyers think in totals (life, elemental / chaos resistance, spell damage, attack / cast speed, gem levels, DPS,
     armour / evasion / ES), and the item's BUILD TYPE (attack, caster, minion) so mods that don't matter to its buyer are ignored.
  2. Price it like a player. RARES (since 1.0.14): up to 6 KEY STATS (weighted per item type, by tier), searched the way
     Awakened PoE Trade ticks them - each at least ~85% of mine, no maximum (1 search); too few found: "any K-1 of them", then
     "any K-2" (1 search each). Every listing fetched is compared with mine on EVERY weighted stat (worse / better share):
       close matches (within 20% both ways, not missing an important stat) -> middle of the 3 cheapest, each adjusted
       clearly better items                                                 -> cap: mine is worth at most their price
       none close                                                           -> a judgement from the nearest; only weaker
                                                                               items listed -> "at least X" (or X - Y)
     UNIQUES: each roll within a window (tight, wider, one / two rolls fewer, at most 3 searches), then a ceiling search.
     Instant buyout only; listing age plays no part (prices from stats only). poe.ninja is a second opinion on uniques.
  3. Show the reasoning (key stats, what was ignored and why, the listings the price came from).
  4. Testing built in: every check is logged (engine_price_log.jsonl) and its search is put on a watch list. `track` re-runs watched
     searches later and records listings that disappeared (most were bought) in engine_sales.jsonl; `eval` scores past prices
     against those.

Gems, divination cards and currency come from poe.ninja (no trade searches). Uniques also show poe.ninja's price.
The trade-site connection, rate limits, league / divine rate, stat list and poe.ninja come from the base part above.
Craft advice (Ctrl+F) prices the item again with each fitting bench craft on it (see _advise).

Use:  py -I poe_prices.py engine price item.txt      price an item copied with Ctrl+Alt+C and saved to a text file
      py -I poe_prices.py engine track 8             re-run up to 8 watched searches, record disappeared listings
      py -I poe_prices.py engine eval                score the engine's past prices against disappeared listings
"""
import collections, hashlib, contextlib, copy, json, math, os, re, statistics, sys, time, urllib.parse, urllib.request
from collections import defaultdict
from datetime import datetime, timezone

HERE = os.path.dirname(os.path.abspath(__file__))
base = sys.modules["poe_price_engine_base"]   # bundled in poe_prices.py

# from the base (the overlay calls these too)
load_stats = base.load_stats
LEAGUE_PATH = os.path.join(HERE, "engine_league.json")   # the last league found: used when it can't be found at start-up


def detect_league(accounts):
    """The league to price in (see the base). Every one found is saved for saved_league."""
    lg, why = base.detect_league(accounts)
    try:
        _write_json(LEAGUE_PATH, {"league": lg, "time": _now()})
    except Exception:
        pass
    return lg, why


def saved_league():
    """The last league found, or None."""
    try:
        with open(LEAGUE_PATH, encoding="utf-8") as f:
            return json.load(f)["league"] or None
    except Exception:
        return None


RATE_PATH = os.path.join(HERE, "engine_rate.json")   # the last divine rate read, per league: the fallback when today's can't be read


def get_chaos_per_divine(league):
    """Today's chaos per divine (see the base); every rate read is saved, so a later failed lookup falls back to a recent real rate
    instead of a fixed number from the settings (which was 4x off in Allflame: 130 vs 516)."""
    r = base.get_chaos_per_divine(league)
    if r and 20 <= r <= 5000:
        try:
            d = json.load(open(RATE_PATH, encoding="utf-8")) if os.path.exists(RATE_PATH) else {}
            d[league] = {"rate": r, "time": _now()}
            _write_json(RATE_PATH, d)
        except Exception:
            pass
    return r


def saved_rate(league=None):
    """The last rate read for this league (any league when not given / not known yet: the most recent one), or None."""
    try:
        d = json.load(open(RATE_PATH, encoding="utf-8"))
        e = d.get(league) if league in d else max(d.values(), key=lambda x: x["time"]) if (d and league is None) else None
        return float(e["rate"]) if e else None
    except Exception:
        return None

LOG_PATH = os.path.join(HERE, "engine_price_log.jsonl")      # own log: the scheduled review of the old checker doesn't see it
KEEP_LOG = False   # the price log and the sales tracking are for testing prices: build_share.py switches both off in the public file
WATCH_PATH = os.path.join(HERE, "engine_watch.json")
SALES_PATH = os.path.join(HERE, "engine_sales.jsonl")
MIN_LIKE = 5           # widen the "like yours" search until at least this many are listed
GAP_CHAOS = 5           # two prices this many chaos apart (and far apart in share) really disagree
NINJA_GAP = 3          # uniques: more than this many times away from poe.ninja's price lowers the confidence one step
SMALL_STATS = 3        # a rare with one stat that matters: up to this many small ones are searched too (see key_stats)
SMALL_FEW = 20         # ...and fewer items than this with all of them: checked against the main stat alone (see jewel_check)
SMALL_SKIP = re.compile(r"evasion rating|to armour|leeched as|regenerate ")   # nobody picks an item for a small roll of these
NO_OTHER_RINGS = "explicit.stat_64726306"   # "Can't use other Rings"
RARE_KEYS = 6          # key stats per rare in the search (eighth review, 2026-12-11)
LIFE_FROM_STR = True   # the trade site's "total maximum Life" counts Strength / 2 (checked live 2026-11-08: +55 life +35 str matched 60+)
WEAPON_CLASSES = {"Wands", "Daggers", "Rune Daggers", "Sceptres", "Staves", "Warstaves", "Bows", "Claws", "One Hand Swords",
                  "Thrusting One Hand Swords", "Two Hand Swords", "One Hand Axes", "Two Hand Axes", "One Hand Maces", "Two Hand Maces"}
ARMOUR = {"Gloves", "Boots", "Helmets", "Body Armours", "Shields"}

# ------------------------------------------------------------------------------------------------------------- 1. the item
NUM = r"-?\d+(?:\.\d+)?"
# "10(20)% increased Elemental Damage" = an old roll of a mod that is a fixed 20 today: it read as "#(#)%", no trade stat (2026-12-25)
VAL = re.compile(r"(%s)(?:\((%s)(?:-(%s))?\))?" % (NUM, NUM, NUM))


INFLUENCE = re.compile(r"^(Searing Exarch|Eater of Worlds|Shaper|Elder|Crusader|Hunter|Redeemer|Warlord|Synthesised|Fractured) Item$")   # a label, not a mod


def keep_numbers(mods):
    """"10% chance to gain Onslaught for 4 seconds on Kill": the site has it for 4 and for 10 seconds, so with every number as "#" it
    could be either, and was never searched (review, 2026-12-25). The fixed number on the line says which."""
    for m in mods:
        for t in base._twins.get((m["key"].lower(), m["kind"]), ()):
            tk = re.findall(r"#|\d+(?:\.\d+)?", t)
            if len(tk) == len(m["vals"]) and all(x == "#" or float(x) == v for x, v in zip(tk, m["vals"])):
                keep, it = [x == "#" for x in tk], iter(tk)
                m["key"] = re.sub("#", lambda _: next(it), m["key"])
                m["vals"] = [v for v, k in zip(m["vals"], keep) if k]
                m["ranges"] = [r for r, k in zip(m["ranges"], keep) if k]
                m["value"] = sum(m["vals"]) / len(m["vals"]) if m["vals"] else None
                break
    return mods


def parse_mods(text):
    """Every mod line with its kind, tier, affix, values and their roll ranges (advanced copy). Plain copies: no ranges / tiers."""
    mods, kind, tier, affix, special, adv, head_frac = [], None, None, None, False, False, False
    foul = vest = False   # under a "{ Foulborn Unique Modifier ... }" / "{ Vestigial Implicit Modifier ... }" header
    group = 0   # one number per mod: a hybrid mod's two lines ("54% physical damage" + "123 accuracy") share it
    for raw in text.splitlines():
        # the game puts an invisible zero-width space in some skill names ("Grants Level 22 \u200bRallying Cry"): the trade stat
        # has none, so the mod was "no trade stat" and never searched (Brimstone Buckle, 2026-12-18)
        l = raw.replace("\u200b", "").strip()
        if not l or l.startswith("("):
            continue
        if l.startswith("--"):
            kind = None if adv else kind
            continue
        if l.startswith("{"):
            adv = True
            group += 1
            l = re.sub(r'"[^"]*"', '""', l)   # not the mod's NAME: "of Enchanting" is cast speed on an abyss jewel (Hollow Arbiter, 2026-12-26)
            kind = "implicit" if "Implicit" in l else "crafted" if "Crafted" in l else "enchant" if "Enchant" in l else "explicit"
            special = kind == "implicit" and any(s in l for s in ("Corruption", "Eater of Worlds", "Searing Exarch"))
            t = re.search(r"\(Tier: (\d+)\)", l)
            tier = int(t.group(1)) if t else None
            affix = "prefix" if "Prefix" in l else "suffix" if "Suffix" in l else None
            foul, vest = l.startswith("{ Foulborn "), l.startswith("{ Vestigial ")
            head_frac = bool(re.match(r"\{ Fractured ", l))   # advanced copy: "{ Fractured Prefix Modifier ... }" (not a mod name)
            continue
        tag = re.search(r" \((implicit|crafted|fractured|enchant)\)$", l)
        k = kind
        # the fractured mod: what a crafter buys the base for (plain copy: "(fractured)" after the line)
        frac = (bool(tag) and tag.group(1) == "fractured") or (adv and head_frac and k == "explicit")
        if tag:
            k, l = ("explicit" if tag.group(1) == "fractured" else tag.group(1)), l[:tag.start()]
        elif not adv:
            k = "explicit"
        # "Name: value" lines are item properties - except an enchant ("Added Small Passive Skills grant: 12% increased Fire Damage")
        # ...and a cluster jewel's rolled "Added Small Passive Skills also grant: +18 to Evasion" (Dusk Stone: skipped, so listings
        # that have the same lines counted as better than mine)
        if k is None or (": " in l and k != "enchant" and not l.startswith(("Added Small Passive Skills also grant", "Left ring slot: ", "Right ring slot: "))) or l in ("Corrupted", "Mirrored", "Unidentified") or l.startswith(("Item Class", "Rarity", "Note")) or INFLUENCE.match(l):
            continue
        l = re.sub(r"\s+— Unscalable Value$", "", l)
        text_line = l
        vals, rngs = [], []
        for mm in VAL.finditer(l):
            vals.append(float(mm.group(1)))
            rngs.append((float(mm.group(2)), float(mm.group(3) or mm.group(2))) if mm.group(2) is not None else None)
        if not adv and not vals and not tag:
            continue  # plain copy: lines without numbers are flavour text / properties, not mods
        # where the roll sits in its range, 0 (worst) to 1 (best). A roll OUTSIDE today's range (an old item: +1% where the mod
        # now rolls 2-3) counts as the nearer end - it used to come out as a perfect roll
        q = [min(1.0, max(0.0, (v - lo) / (hi - lo))) for v, r in zip(vals, rngs) if r for lo, hi in [r] if hi != lo]
        if not adv:
            group += 1  # plain copy: no mod headers, so every line counts as its own mod
        if adv and mods and mods[-1]["group"] == group and mods[-1]["kind"] == k and mods[-1]["key"].endswith(" while"):
            # one sentence over two lines, and one stat on the site ("... taken as Lightning Damage while / affected by Purity of Lightning")
            p = mods[-1]
            p["key"], p["line"] = p["key"] + "\n" + VAL.sub("#", l).strip(), p["line"] + "\n" + text_line
            p["vals"], p["ranges"] = p["vals"] + vals, p["ranges"] + rngs
            continue
        mods.append({"key": VAL.sub("#", l).strip(), "kind": k, "vals": vals, "ranges": rngs, "tier": tier if k != "implicit" else None,
                     "group": group, "line": text_line, "fractured": frac, "foulborn": foul, "vestigial": vest,
                     "affix": affix, "special": special and k == "implicit", "value": sum(vals) / len(vals) if vals else None,
                     "quality": round(sum(q) / len(q), 2) if q else None})
    return keep_numbers(mods)


def other_wording(k):
    """The same mod as the trade site may word it: [(text, sign)]. These were "no trade stat", so a chest with an additional Curse was
    priced like one without it (review, 2026-12-25). sign 1: the number means the same; -1: only asked whether it is there; 100: no
    number on the item, a chance on the site ("Unnerve Enemies for 4 seconds on Hit" = 100%, not the 25-40% others have)."""
    out = []
    for f, sign in ((lambda s: s.replace("metres", "metre"), 1), (lambda s: re.sub(r"\bhave #% to", "have +#% to", s), 1),
                    (lambda s: re.sub(r"\bnearby enemies$", "nearby enemy", s), 1),   # "target 2 additional nearby Enemies"
                    (lambda s: re.sub(r"\bunique enemy is nearby$", "unique enemy is within 6 metres", s), 1),   # Morbid Barb's crit multiplier
                    (lambda s: re.sub(r"\b(have|cost) #(?= .*mana)", r"\1 +#", s), 1),   # "Skills have -7 to Total Mana Cost", "Cost -7 Mana"
                    (lambda s: re.sub(r"^-?# (?=.*(damage taken from|total mana cost of skills))", "+# ", s), 1),   # "-30 Physical Damage taken..."
                    (lambda s: s if ONE_MORE.match(s) else re.sub(r"\ban additional (\w+)", r"# additional \1s", s), -1),
                    (lambda s: re.sub(r"\balways\b", "have #% chance to", s), 100),
                    (lambda s: s if "#%" in s else "#% chance to " + s, 100)):
        for x, old in [(k, 1)] + list(out):
            y = f(x)
            if y != x and all(y != z for z, _ in out):
                out.append((y, -1 if -1 in (old, sign) else max(old, sign)))
    return out


def stat_ids(it, key, kind, reworded=False):
    """All trade-site ids for one mod line (the main one + the same text's other ids), the value mask and sign; ([], ..) if none."""
    k = key.lower()
    s = base._stats
    d = (s.get((k, "explicit")) or s.get((k, kind))) if kind == "crafted" else (s.get((k, kind)) or (None if kind == "implicit" else s.get((k, "explicit"))))
    if not d and it["rarity"] == "Unique" and not reworded:
        # "-4% to all maximum Elemental Resistances" (Melding of the Flesh) is "+#% to ..." on the site (review, 2026-12-25)
        for k2 in ("+" + k if k.startswith("#") else k, re.sub(r"\bhave (#%?) to", r"have +\1 to", k)):
            if k2 != k and stat_ids(it, k2, kind, True)[0]:
                return stat_ids(it, k2, kind, True)
    if d and d.get("mask") and not any(d["mask"]) and it["rarity"] != "Unique":
        # "within 1.8 metres" was asked for as the site's fixed "within 1.5 metres"; it also has "within # metre"
        d = s.get((k.replace("# metres", "# metre"), kind)) or d
    if not d and k == "+#% chance to block" and kind != "implicit":
        d = s.get(("+#% chance to block (shields)", "explicit"))
    if not d and it["rarity"] != "Unique" and not reworded:
        for k2, how in other_wording(k):
            ids, mask, sign = stat_ids(it, k2, kind, True)
            if ids:
                return ids, mask, how if how != 1 else sign
    if not d:
        return [], None, 1
    # an item's own (Local) stats: defences on unique armour pieces, damage / speed / crit / accuracy on any weapon
    local = kind in ("explicit", "crafted", "fractured") and base.is_local_mod(key, it["class"]) and (it["rarity"] == "Unique" or it["class"] in WEAPON_CLASSES)
    sid = d.get("local") if local and d.get("local") else (d.get("global") or d.get("local"))
    alts = [x for x in (d.get("alts") or {}).get("local" if sid == d.get("local") else "global", []) if x != sid]
    return [sid] + alts, d.get("mask"), d.get("sign", 1)


# totals the trade site can search directly ("pseudo" stats): the item's own number for each, from all its mods (implicits too)
TOTAL_IDS = {"life": "pseudo.pseudo_total_life", "eleres": "pseudo.pseudo_total_elemental_resistance",
             "chaosres": "pseudo.pseudo_total_chaos_resistance", "es": "pseudo.pseudo_total_energy_shield", "mana": "pseudo.pseudo_total_mana",
             "spelldmg": "pseudo.pseudo_increased_spell_damage", "atkspeed": "pseudo.pseudo_total_attack_speed",
             "castspeed": "pseudo.pseudo_total_cast_speed", "movespeed": "pseudo.pseudo_increased_movement_speed",
             "critmulti": "pseudo.pseudo_global_critical_strike_multiplier", "str": "pseudo.pseudo_total_strength",
             "dex": "pseudo.pseudo_total_dexterity", "int": "pseudo.pseudo_total_intelligence"}
TOTAL_LABEL = {"life": "total life", "eleres": "total elemental res", "chaosres": "chaos res", "es": "total energy shield", "mana": "mana",
               "spelldmg": "total spell damage", "atkspeed": "attack speed", "castspeed": "cast speed", "movespeed": "movement speed",
               "critmulti": "crit multiplier", "str": "strength", "dex": "dexterity", "int": "intelligence"}
ATTR = {"strength": "str", "dexterity": "dex", "intelligence": "int"}


def totals(it, mods):
    """{total name: value} and the set of mod keys that went into a total (those are not searched one by one)."""
    t, used, best_tier = defaultdict(float), set(), {}
    weapon, armour = it["class"] in WEAPON_CLASSES, it["class"] in ARMOUR
    # a unique with a negative elemental res (Valyrium: +33% fire, -40% cold): each line on its own. As "total res 33" it couldn't match
    # its own search: the site takes the -40 off (2026-12-26: five checks found none of 1300 copies)
    minus = it["rarity"] == "Unique" and any((m["value"] or 0) < 0 and re.match(
        r"#% to (all elemental resistances|(fire|cold|lightning) resistance)$", m["key"].lower()) for m in mods)
    for m in mods:
        k, v = m["key"].lower(), m["value"]
        if v is None or m["kind"] == "enchant" or (minus and re.match(
                r"\+#% to (all elemental|fire|cold|lightning)( and (fire|cold|lightning))? resistances?$", k)):
            continue
        hit, before = True, dict(t)
        if re.match(r"^\+#% to (fire|cold|lightning) resistance$", k):
            t["eleres"] += v
        elif re.match(r"^\+#% to (fire|cold|lightning) and (fire|cold|lightning) resistances$", k):
            t["eleres"] += 2 * v
        elif k == "+#% to all elemental resistances":
            t["eleres"] += 3 * v
        elif re.match(r"^\+#% to (fire|cold|lightning) and chaos resistances$", k):
            t["eleres"] += v
            t["chaosres"] += v
        elif k == "+#% to chaos resistance":
            t["chaosres"] += v
        elif k == "+# to maximum life":
            t["life"] += v
        elif k == "+# to maximum mana":
            t["mana"] += v
        elif k == "+# to maximum energy shield" and not armour:
            t["es"] += v
        elif k == "#% increased spell damage":
            t["spelldmg"] += v
        elif k == "#% increased attack speed" and not weapon:
            t["atkspeed"] += v
        elif k == "#% increased cast speed":
            t["castspeed"] += v
        elif k == "#% increased movement speed":
            t["movespeed"] += v
        elif k == "+#% to global critical strike multiplier":
            t["critmulti"] += v
        elif re.match(r"^\+# to (strength|dexterity|intelligence)$", k):
            t[ATTR[k.split()[-1]]] += v
        elif re.match(r"^\+# to (strength|dexterity|intelligence) and (strength|dexterity|intelligence)$", k):
            a = re.findall(r"strength|dexterity|intelligence", k)
            for x in a:
                t[ATTR[x]] += v
        elif k == "+# to all attributes":
            for x in ("str", "dex", "int"):
                t[x] += v
        else:
            g = re.match(r"^\+# to level of socketed (\w+ )?gems$", k)
            name = "gems:" + (g.group(1) or "all ").strip() if g else None
            if g and gem_total_id(name) in known_ids():   # the site has no total for some (AoE gems: HTTP 400): search the mod itself
                t[name] += v
            else:
                hit = False
        if hit:
            used.add(m["key"])
            if m["kind"] == "explicit" and m.get("tier"):   # the best tier among the rolled mods behind each total
                for name in t:
                    if t[name] != before.get(name, 0):
                        best_tier[name] = min(best_tier.get(name, 99), m["tier"])
    # ...only on top of real life: 62 strength alone gave an amulet "total life 31", its most important stat, while strength was
    # counted already (Carrion Noose, 2026-12-25). A listing with only strength then looked as if it had life mine lacks
    if LIFE_FROM_STR and t.get("str") and t.get("life"):
        t["life"] += t["str"] / 2
    # "+1 to Level of Socketed Gems" raises fire, cold, bow... gems too, and the site's totals count it: "+1 all, +2 cold" is 3 cold
    if t.get("gems:all"):
        for name in [n for n in t if n.startswith("gems:") and n != "gems:all"]:
            t[name] += t["gems:all"]
    return {k: round(v, 2) for k, v in t.items() if v > 0}, used, best_tier


def tier_factor(tier):
    """How much a mod's TIER changes its weight as a key stat (advanced copy only; tier 1 is the best roll range of a mod).
    A top-tier roll is what buyers pay for, also on a mod the weight tables don't know; a low tier is close to filler
    (Skull Jack: tier 9 strength, Beast Locket: tier 5 cold damage). No tier known (plain copy, implicits, crafted, uniques): 1."""
    if not tier:
        return 1.0
    return 1.3 if tier == 1 else 1.15 if tier == 2 else 1.0 if tier <= 4 else 0.85 if tier <= 6 else 0.65


_known = set()


def known_ids():
    """Every stat id on the trade site's stat list (filled once the list is loaded)."""
    if not _known and base._stats:
        for d in base._stats.values():
            _known.update(x for x in (d.get("global"), d.get("local")) if x)
            for alts in (d.get("alts") or {}).values():
                _known.update(alts)
    return _known


def gem_total_id(name):
    return "pseudo.pseudo_total_additional_gem_levels" if name == "gems:all" else "pseudo.pseudo_total_additional_%s_gem_levels" % name[5:]


# build type: which kind of buyer the item is for. Mods for another kind of build are ignored (shown as "does nothing for ...")
R_SPELL = re.compile(r"spell|cast speed")
R_ATTACK = re.compile(r"attack|accuracy|^adds # to # (fire|cold|lightning|physical|chaos) damage$|increased physical damage$")
R_MINION = re.compile(r"minion")


def build_type(it, mods):
    ex = [m for m in mods if m["kind"] in ("explicit", "crafted")]
    if it["class"] in base.ATTACK_ONLY:
        return "attack"
    # count MODS, not lines: a hybrid "physical damage + accuracy" mod is one attack mod (Tempest Edge was read as an attack dagger)
    count = lambda rx: len({m["group"] for m in ex if rx(m["key"].lower())})
    n = {"minion": count(lambda k: R_MINION.search(k)), "spell": count(lambda k: R_SPELL.search(k) and not R_MINION.search(k)),
         "attack": count(lambda k: R_ATTACK.search(k) and not R_MINION.search(k))}
    if it["class"] in WEAPON_CLASSES:
        # weapons: weigh the mods by what they are worth (weight x tier), not count them - one weak attack roll made caster
        # weapons "attack" and their spell gem levels were set aside as useless (review, 2026-12-11: Tempest Scratch, a rune
        # dagger with +1 lightning spell gems, priced 2c; Doom Crusher; Tempest Edge). Only a clear winner (twice the rest, and
        # worth something) decides; otherwise no type: nothing is set aside and the weapon's DPS is not a must-have.
        def worth(rx):
            best = {}
            for m in ex:
                k = m["key"].lower()
                if rx(k):
                    v = sum(m["vals"]) / len(m["vals"]) if m["vals"] else None
                    best[m["group"]] = max(best.get(m["group"], 0), mod_weight(it, m["key"], v) * tier_factor(m.get("tier")))
            return sum(best.values())
        s = {"minion": worth(lambda k: R_MINION.search(k)), "spell": worth(lambda k: R_SPELL.search(k) and not R_MINION.search(k)),
             "attack": worth(lambda k: R_ATTACK.search(k) and not R_MINION.search(k))}
        top = max(s, key=s.get)
        rest = max(v for k, v in s.items() if k != top)
        if s[top] >= 5 and s[top] >= 2 * rest:
            return top
        # a minion weapon with a stray attack / spell roll: more minion mods (its implicit too - a Convoking Wand's) than attack and
        # spell mods together (reviewer, 2026-12-17: Armageddon Song, 4 minion mods + attack speed + 2 spell mods, got no type, so
        # its physical DPS stayed a key stat and the price came from wands a minion buyer doesn't want)
        mn = len({m["group"] for m in mods if m["kind"] in ("explicit", "crafted", "implicit") and R_MINION.search(m["key"].lower())})
        return "minion" if mn >= 2 and mn > n["spell"] + n["attack"] else None
    top = max(n, key=n.get)
    rest = max(v for k, v in n.items() if k != top)
    if n[top] >= 2 and n[top] >= 2 * rest + 1:
        return top
    return None


def off_type(role, key):
    """True when this mod does nothing for this build type."""
    k = key.lower()
    if "block" in k or "suppress" in k:
        return False   # defence: "Chance to Block Attack Damage" is no attack stat, every build wants it (Armageddon Pillar)
    if role == "attack":
        return bool(R_SPELL.search(k)) and not R_MINION.search(k)
    if role == "spell":
        return bool(R_ATTACK.search(k)) and not R_MINION.search(k)
    if role == "minion":
        return (bool(R_SPELL.search(k)) or bool(R_ATTACK.search(k))) and not R_MINION.search(k)
    return False


# ------------------------------------------------------------------------------------------------------------- 2. key stats
# how much each stat drives the price, per item type (my game knowledge; `eval` shows if they need changing)
_DEF = {"life": 10, "eleres": 8, "chaosres": 6, "es": 5, "str": 2, "dex": 2, "int": 2, "mana": 1}
WEIGHTS = {
    "Gloves": dict(_DEF, atkspeed=7, critmulti=5, suppress=9),
    "Boots": dict(_DEF, movespeed=10, suppress=9),
    "Helmets": dict(_DEF, suppress=6),
    "Body Armours": dict(_DEF, suppress=9),
    "Shields": dict(_DEF, suppress=8, spelldmg=6, critmulti=5),
    # chaos res on a ring counts as much as elemental res (2026-12-26: the ten cheapest life + res rings 1c, with 15+ chaos res up to 5c;
    # 10 of 19 logged rings with it from 5c, 19 of 84 without)
    "Rings": dict(_DEF, chaosres=8, atkspeed=6, castspeed=6, critmulti=6, spelldmg=5),
    "Amulets": dict(_DEF, critmulti=8, spelldmg=7, castspeed=6, atkspeed=6),
    "Belts": dict(_DEF, str=3),
    "Quivers": dict(_DEF, critmulti=8, atkspeed=6),
}
WEAPON_W = {"dps": 10, "critmulti": 7, "spelldmg": 10, "castspeed": 8, "mana": 1, "str": 1, "dex": 1, "int": 1}
MOD_W = [(re.compile(r"to level of (all |socketed )?.*gems"), 10), (re.compile(r"suppress spell damage"), 9),
         (re.compile(r"damage over time multiplier"), 9), (re.compile(r"critical strike chance"), 6),
         (re.compile(r"additional arrow"), 9),   # the mod a bow is bought for
         (re.compile(r"damage as extra"), 7),   # "gain #% of physical damage as extra fire damage": a real damage mod, above utility lines
         (re.compile(r"^minions (deal|have)"), 6), (re.compile(r"chance to block"), 5)]


IN_DPS = re.compile(r"^adds # to # (fire|cold|lightning|physical) damage$|increased physical damage$|increased attack speed$")


def fill(key, vals):
    """'Adds # to # Fire Damage' + [20, 35] -> 'Adds 20 to 35 Fire Damage'."""
    vals = list(vals)
    return re.sub("#", lambda _: "%g" % vals.pop(0) if vals else "#", key.replace("\n", " "))


ONE_MORE = re.compile(r"^(.*\b(?:fires?|pierce) )an additional (Arrow|Projectile|Target)\b(.*)$", re.I)
SKILL_MOD = re.compile(r"^grants level # .+ skill$|^trigger level # .+ when |^curse enemies with .+ on hit"
                       r"|^socketed gems are supported by level # ")   # Pandemonium Mitts: two Elder supports ranked under 39 life


# niche jewel mods nobody pays for (Rapture Creed, 2026-12-18: "cast speed while holding a shield" weighed like cast speed, so a
# 1c jewel of shield / totem / shock mods found no match and was priced "at least 5c / 95c" from jewels with other mods)
JEWEL_NICHE = re.compile(r"while holding a shield|while wielding a staff|^totems gain|totem life|^#% chance to (shock|freeze|ignite)$"
                         r"|(shock|freeze|chill|ignite) duration on enemies|effect of chill on you")


# Checked live, 2026-12-26, on amulets with crit chance, crit multiplier and res: 24% of all ask 50c or less, 32% of those with 33%+
# evasion, 24% with 33%+ armour (buyers don't pay for either; they set Behemoth Idol's price), 19% with flat physical (4% ask 20c or
# less, 11% of all: worth a little). On rings the ten cheapest with flat physical were 1c, like those without.
AMULET_DEF = re.compile(r"^#% increased (armour|evasion rating)$")
PHYS_W = {"Rings": 3, "Amulets": 4}


def mod_weight(it, key, value):
    k = key.lower()
    if base.is_filler(key, value, it["class"]):
        return 0
    if is_jewel(it) and "reservation efficiency" in k:
        return 3.2   # "mana" in its text made it count as a small mana roll (Brood Heart, 2026-12-24)
    if is_jewel(it) and JEWEL_NICHE.search(k):
        return 1
    if is_jewel(it) and k == "+#% to critical strike multiplier with elemental skills":
        return 8   # 5 of 1141 life jewels with 12%+ of it ask 20c or less
    if it["class"] in ("Amulets", "Helmets", "Body Armours") and "reservation efficiency of skills" in k:
        return 7   # room for another aura: a mod these are bought for. "mana" in its text made it count as a small mana roll (2026-12-24)
    if it["class"] == "Amulets" and AMULET_DEF.search(k):
        return 2   # not searched, also at tier 1
    if it["class"] in PHYS_W and k == "adds # to # physical damage to attacks":
        return PHYS_W[it["class"]]
    for rx, w in MOD_W:
        if rx.search(k):
            return w
    return round(base.mod_value(k) * 0.8, 1)


def score(e):
    """A key stat's importance: its weight, moved up to 30% either way by how good the roll is inside its range."""
    return e["weight"] * (0.7 + 0.6 * (e["quality"] if e.get("quality") is not None else 0.5))


def presence_ids(it, key, kind):
    """Trade ids to ask only whether a line is THERE, not its roll: also when the site words it the other way round ("-30% to Fire
    Resistance" is "+#% to ..." there, "20% reduced" is "#% increased" with a negative value)."""
    flip = {"reduced": "increased", "increased": "reduced", "slower": "faster", "faster": "slower", "less": "more", "more": "less"}
    turned = re.sub(r"\b(%s)\b" % "|".join(flip), lambda m: flip[m.group(1)], key, count=1)
    for k in (key, "+" + key, turned):
        ids = stat_ids(it, k, kind)[0]
        if ids:
            return ids
    return []


def foulborn_keys(it, mods, ignored):
    """A Foulborn unique's changed mod(s): each copy has its own, and it is what the copy is bought for, so it is required in every
    search ("must"). They are fixed lines, and were skipped like the lines every copy has: The Three Dragons was priced from
    copies with any Foulborn mod (2026-12-21). One the site has no stat for goes to it["foulborn_missing"], which the box shows."""
    req, it["foulborn_missing"], it["foulborn_rest"], it["foulborn_loose"] = [], [], [], []
    if not it.get("foulborn"):
        return req
    mine = [m for m in mods if m.get("foulborn")]
    # ...and its other, original lines must be there too (any roll; added in `build`): a second Foulborn mod replaces one of them, so
    # this keeps other versions out. They are not always dearer: Ancestral Vision with only the suppress mod is 16 div, with a
    # second one 2 div, and those set its price (2026-12-21).
    unique_lines = [m for m in mods if m["kind"] == "explicit" and (m.get("foulborn") or mine)]
    for g in sorted({m["group"] for m in unique_lines}):
        lines = [m for m in unique_lines if m["group"] == g]
        whole = dict(lines[0], key="\n".join(m["key"] for m in lines), line=" / ".join(m["line"] for m in lines),
                     vals=[v for m in lines for v in m["vals"]], ranges=[r for m in lines for r in m["ranges"]])
        # a two-line mod is one stat on the site, else one stat per line
        for m in [whole] if stat_ids(it, whole["key"], whole["kind"])[0] else lines:
            ids, mask, sign = stat_ids(it, m["key"], m["kind"])
            if not m.get("foulborn"):
                ids = ids or presence_ids(it, m["key"], m["kind"])
                (it["foulborn_rest"] if ids else it["foulborn_loose"]).append(ids or m["line"])
                continue
            if not ids:
                it["foulborn_missing"].append(m["line"])
                ignored.append({"label": m["line"] + " (Foulborn mod: no trade stat)", "weight": 0})
                continue
            vals = [x for x, real in zip(m["vals"], mask) if real] if mask and len(mask) == len(m["vals"]) else m["vals"]
            req.append({"label": fill(m["key"].replace("\n", " / "), m["vals"]) + " (Foulborn)", "ids": ids,
                        "value": sum(vals) / len(vals) if vals and sign > 0 else None, "quality": None,
                        "range": next((r for r in m["ranges"] if r), None), "weight": 10, "kind": "mod", "special": False, "must": True})
    if not mine:
        it["foulborn_missing"].append("not readable from this copy")
    return req


# lines whose NUMBER is the version of a unique, required even when poe.ninja can't be read
VERSION_NUM = re.compile(r"^(has # abyssal sockets?|leftmost # magic utility flasks? constantly .*|adds # small passive skills? which grants? nothing)$")
ONE = {"has # abyssal socket": "Has # Abyssal Sockets", "adds # small passive skill which grants nothing": "Adds # Small Passive Skills which grant nothing",
       "leftmost # magic utility flask constantly applies its flask effect to you": "Leftmost # Magic Utility Flasks constantly apply their Flask Effects to you"}


# uniques with a line that is fixed on the item but different from copy to copy (which notable, ring size, keystone, gem...): the line
# that says which one mine is. poe.ninja has only one price for all of them (review, 2026-12-25: a Forbidden Flame with the notable
# that sells for 10 divine was priced 6c, like any Forbidden Flame)
VARIES = {"Forbidden Flame": r"allocates ", "Forbidden Flesh": r"allocates ", "Thread of Hope": r"only affects passives in ",
          "Impossible Escape": r"passives?( skills)? in radius of ", "Megalomaniac": r"# added passive skill is ",
          "Replica Dragonfang's Flight": r"\+# to level of all .* gems$", "Skin of the Lords": r"(?!sockets cannot)[^#]+$",
          "Sublime Vision": r"[^#]+$|.* while ", "Aul's Uprising": r".*reservation", "Split Personality": r"\+# to ",
          "The Balance of Terror": r".*if you've cast ", "The Light of Meaning": r"passive skills in radius also grant "}


def trade_id(i, lim=None):
    """A search filter for one trade id. "id|number" is one choice of a list and is asked for by that whole id: as {"option": number}
    the site found it for some (Forbidden Flame) and nothing for others (The Dark Monarch: 0 of 331, tried live 2026-12-25)."""
    return {"id": i, "value": lim} if lim and "|" not in i else {"id": i}


def version_rest(it, mods, league):
    """A unique with several versions (Bubonic Trail, Voices, Ralakesh's Impatience...): the lines that say which one mine is, each
    required in every search -> it["version_rest"]. They are fixed lines, and were skipped as "every copy has it": a 926c Bubonic
    Trail with 2 abyssal sockets was compared with the 2c ones with 1 (2026-12-21)."""
    it["version_rest"], it["version_loose"], it["version_lines"] = [], [], set()
    it["version_some"], it["version_need"] = [], None   # lines only some copies have; how many of them a search asks for (None = all)
    if it["rarity"] != "Unique":
        return
    base.ninja_warm(league)
    entries = [l for typ in base.NINJA_UNIQUE_TYPES for l in base.ninja_lines(league, typ)
               if l.get("name") == it["name"] and l.get("baseType") == it["base"] and not l.get("links")]
    tells = [base.line_pattern(x) for lines in (base.version_lines(entries) if len(entries) > 1 else []) for x in lines]
    it["ninja_down"] = not entries and any(typ in base._ninja_down for typ in base.NINJA_UNIQUE_TYPES)
    varies, found_own = VARIES.get(it["name"]), False
    it["any_copy"] = bool(varies) or it["name"] == "Watcher's Eye"   # poe.ninja's one price is for any of its versions (see add_ninja)
    # poe.ninja marks the lines not every copy has ("optional": Militant Faith's devotion lines, a Circle's Herald): one without a
    # roll was skipped as "every copy has it" (review, 2026-12-25). Rolled ones are key stats already.
    some, own_groups = [], set()
    for l in entries if not it.get("foulborn") else ():   # (a Foulborn copy's other lines are all required: foulborn_rest)
        for x in l.get("explicitModifiers") or []:
            if x.get("optional"):
                some.append([base.line_pattern(y) for y in re.sub(r"\bwhile\n", "while ", x.get("text") or "").split("\n") if y.strip()])
    lines_of = defaultdict(list)
    for m in mods:
        if m["kind"] == "explicit" and not m.get("foulborn"):
            lines_of[m["group"]].append(m)
    for g, ms in lines_of.items():
        texts = [base.plain_line(m["line"].replace("\n", " ")) for m in ms]
        if any(len(p) == len(texts) and all(a.match(b) for a, b in zip(p, texts)) for p in some):
            if any(r and r[0] != r[1] for m in ms for r in m["ranges"]):
                found_own = True   # rolled: searched with its roll
            else:
                own_groups.add(g)
    done = set()
    if it["name"] != "Watcher's Eye":   # (its aura mods are all key stats: see key_stats)
        for g in sorted(own_groups):
            ms = lines_of[g]
            if any(VERSION_NUM.match(m["key"].lower()) or any(p.match(base.plain_line(m["line"])) for p in tells) for m in ms):
                continue   # (says which of poe.ninja's versions it is: below)
            if varies and any(re.match(r"passives?( skills)? in radius of ", m["key"].lower()) for m in ms):
                continue   # (Impossible Escape: below)
            ids = presence_ids(it, "\n".join(m["key"] for m in ms), "explicit")
            whole = "\n".join(m["line"] for m in ms).lower()
            ids = [i for i in base._choices.get((whole, "explicit"), [])] or ids
            for m in ms if not ids else ():
                ids = ids or [i for i in base._choices.get((m["line"].lower(), "explicit"), [])] or presence_ids(it, m["key"], "explicit")
            one = None if ids or len(ms) > 1 else ONE_MORE.match(ms[0]["key"])
            for plural in ("s", "") if one else ():   # "an additional Target": the site has "# additional Targets"
                ids = ids or presence_ids(it, "%s# additional %s%s%s" % (one.group(1), one.group(2), plural, one.group(3)), "explicit")
            if not ids:
                continue   # shown as "no trade stat" (see key_stats)
            done.add(g)
            found_own = True
            v = {}
            if len(ms) == 1 and len(ms[0]["vals"]) == 1 and ms[0]["vals"][0] > 0 and stat_ids(it, ms[0]["key"], "explicit")[2] > 0 and ids == stat_ids(it, ms[0]["key"], "explicit")[0]:
                v = {"value": {"min": ms[0]["vals"][0]}}
            f = [dict(trade_id(i), **({} if "|" in i else v)) for i in ids]
            one_line = varies and it["name"] != "Megalomaniac"
            (it["version_rest"] if one_line else it["version_some"]).append(f)
            it["version_lines"] |= {m["line"].lower() for m in ms}
    for m in mods:
        if m["group"] in done:
            continue
        if m["kind"] != "explicit" or m.get("foulborn"):
            continue
        num = bool(VERSION_NUM.match(m["key"].lower()))
        own = bool(varies and re.match(varies, m["key"].lower()))
        if not num and not own and not any(p.match(base.plain_line(m["line"])) for p in tells):
            continue
        ids, found_own = [], found_own or own
        radius = re.match(r"passives?(?: skills)? in radius of (.+?) can be allocated", m["line"].lower())
        if own and radius:   # one stat of three lines on the site ("... can be Allocated / without being connected to your tree / Passage")
            ids = [i for (k, ty), v in base._choices.items() if ty == "explicit" and "in radius of %s can be" % radius.group(1) in k for i in v]
        for k in (m["key"], ONE.get(m["key"].lower()), next((a for a, b in ONE.items() if b.lower() == m["key"].lower()), None)):
            ids += [i for i in (presence_ids(it, k, "explicit") if k else []) if i not in ids]
        if not ids:
            it["version_loose"].append(m["line"])
            continue
        v = {"value": {"min": m["vals"][0], "max": m["vals"][0]}} if num and m["vals"] else {}
        (it["version_some"] if it["name"] == "Megalomaniac" else it["version_rest"]).append([dict(trade_id(i), **v) for i in ids])
        it["version_lines"] |= {m["line"].lower()} | ({"without being connected to your tree", "passage"} if own and radius else set())
    if varies and not found_own:
        it["version_loose"].append("the line that makes this copy different")


def vestigial_keys(it, mods, ignored):
    """A Vestigial unique is bought for its extra implicit: required in every search, like a Foulborn mod."""
    req, it["vestigial_missing"] = [], []
    if not it.get("vestigial"):
        return req
    mine = [m for m in mods if m.get("vestigial")]
    for m in mine:
        ids, mask, sign = stat_ids(it, m["key"], "implicit")
        if not ids:
            it["vestigial_missing"].append(m["line"])
            ignored.append({"label": m["line"] + " (Vestigial implicit: no trade stat)", "weight": 0})
            continue
        vals = [x for x, real in zip(m["vals"], mask) if real] if mask and len(mask) == len(m["vals"]) else m["vals"]
        req.append({"label": fill(m["key"], m["vals"]) + " (Vestigial)", "ids": ids,
                    "value": sum(vals) / len(vals) if vals and sign > 0 else None, "quality": None,
                    "range": next((r for r in m["ranges"] if r), None), "weight": 10, "kind": "mod", "special": False, "must": True})
    if not mine:
        it["vestigial_missing"].append("not readable from this copy")
    return req


# Synthesis implicits nobody pays extra for on a unique. Searched as key stats they left only a few copies with the same random line,
# and those asking prices set the price (Circle of Regret, 2026-12-23: 50c from 6 rings with 8 life per hit; 219 with that implicit
# and 3759 with its Herald of Thunder roll started at 1c). Lines `mod_weight` calls filler (life / mana per hit or kill...) count too.
PLAIN_SYNTH = re.compile(
    r"#% increased ((global )?(physical|fire|cold|lightning|chaos|elemental) )?damage( with ailments| with vaal skills| while leeching.*| if corrupted)?$"
    r"|#% increased (armour|evasion rating|endurance charge duration|frenzy charge duration|power charge duration|energy shield recharge rate)$"
    r"|regenerate # (life|mana) per second$|prevent \+?#% of reflected|[+-]?# (physical|fire|cold|lightning|chaos) damage taken"
    r"|\+?# to (strength|dexterity|intelligence)$"
    # 239 rings with "recover 1% of life on kill" start at 1c; one was priced 15c for it (2026-12-23)
    r"|recover #% of (life|mana|energy shield) on kill$|#% of .*damage leeched as (life|mana)$")


def whole_lines(it, mods):
    """A unique's mod written over two or three lines that is ONE stat on the trade site (The Taming: "40% increased Damage with Hits
    and Ailments / per Freeze, Shock ..."): neither half has a stat, so its roll was never searched (review, 2026-12-25)."""
    out, i = [], 0
    while i < len(mods):
        m, n = mods[i], 1
        if not stat_ids(it, m["key"], m["kind"])[0]:
            for k in (3, 2):
                g = mods[i:i + k]
                # (mine: lines of one mod; a listing's lines have no mod numbers, so there it is the text alone that says so)
                if (len(g) == k and all(x["kind"] == m["kind"] for x in g) and (it.get("listing") or all(x["group"] == m["group"] for x in g))
                        and base._stats.get(("\n".join(x["key"] for x in g).lower(), m["kind"]))):
                    vals, q = [v for x in g for v in x["vals"]], [x["quality"] for x in g if x["quality"] is not None]
                    m, n = dict(m, key="\n".join(x["key"] for x in g), line="\n".join(x["line"] for x in g), vals=vals,
                                ranges=[r for x in g for r in x["ranges"]], quality=q[0] if q else None,
                                value=sum(vals) / len(vals) if vals else None), k
                    break
        out.append(m)
        i += n
    return out


# lines where less is better for the player: "20% reduced Charges per use", "8% less Damage taken"
GOOD_LESS = re.compile(r"% (reduced|less) .*(\btaken\b|\bon you\b|mana cost|cost of|charges (used|per use)|attribute requirements)", re.I)


# ...and rolled lines where MORE is worse: "100% increased Charges per use", "50% increased Physical Damage taken", "Removes 12% of Life"
BAD_MORE = re.compile(r"^(?!.*(\breduced\b|\bless\b|enem(y|ies)|taken (recouped|as|from)\b))"
                      r"(.*increased .*\b(charges (used|per use)|damage taken)\b|.*strength requirement|removes #% of .*life)", re.I)
FLASK_LINE = re.compile(r"^(lasts|recovers|consumes|currently has) #", re.I)   # a flask's properties, not its mods


DULL = re.compile(r"attribute requirements|rarity of items|abyssal socket|jewel socket|aspect of", re.I)   # not searched, but no reason to warn


def key_stats(it, mods, role):
    """The item's key stats, most valuable first: [{label, ids, value, quality, range, weight, kind}], and what was set aside why."""
    it["blind"] = False   # a rolled mod the trade site can't be asked for: the box warns
    if it["rarity"] == "Unique":
        mods = whole_lines(it, mods)
    tots, in_total, tot_tier = totals(it, mods)
    w = WEAPON_W if it["class"] in WEAPON_CLASSES else WEIGHTS.get(it["class"], _DEF)
    keys, ignored, dead, floors = [], [], [], []
    # an ordinary / abyss jewel: EVERY stat is searched (your rule, 2026-12-24). The ones worth little ("minor") only join the search:
    # the comparison weighs them as before, and they are the first left out when too few jewels match
    every, attrs = is_jewel(it), set()
    multi_attr = any(re.search(r"to all attributes$|to (strength|dexterity) and ", m["key"].lower()) for m in mods)
    for name, v in tots.items():
        if name.startswith("gems:"):
            wt = 9
            label = "+%g socketed %s gem levels" % (v, name[5:])
            ids = [gem_total_id(name)]
        else:
            wt = w.get(name, {"str": 2, "dex": 2, "int": 2}.get(name, 3))
            if name == "critmulti" and every:
                wt = 8   # sells a jewel as much as % life (2026-12-26: of 1909 with 6%+ life and 9%+ of it none ask 20c or less; it was 3)
            label = "%s %g" % (TOTAL_LABEL[name], v)
            ids = [TOTAL_IDS[name]]
        off = bool(role and off_type(role, TOTAL_LABEL.get(name, name)))
        if off and not every:
            dead.append(label)
            continue
        if off:
            wt = min(wt, 1)
        if name == "life" and v < 30:
            wt = 0
        if name in ("str", "dex", "int") and v is not None and not it["class"] in WEAPON_CLASSES:
            # by how much: "+4 to all Attributes" counted as three full attribute stats (weight 6 of 35), so every ring without it
            # came out 17% worse - Maelström Spiral, 2026-12-16: a 7c ring better on life / ES / everything was only a "close match"
            wt = round(wt * min(1.0, v / ATTR_FULL), 2)
        if it["rarity"] == "Rare" and tot_tier.get(name):   # the best tier among the rolled mods behind this total
            full, wt = wt, round(wt * tier_factor(tot_tier[name]), 2)
            if full >= 3 > wt and not every:
                label += " (low tier %d)" % tot_tier[name]
        if name in ("str", "dex", "int") and (v or 0) >= base.HIGH_ATTR and it["rarity"] == "Rare" and not is_jewel(it):
            # a high single attribute (+59 Dex / +46 Int) is searched, at the lowest key weight so it's the first left out if nothing
            # matches (Bramble Grasp, 2026-12-19: both were ignored at weight 2; Awakened PoE Trade searched them)
            wt = max(wt, 3)
        if name == "str" and (v or 0) >= 60 and it["rarity"] == "Unique" and not tots.get("life"):
            wt = max(wt, 3)   # (it was searched as "total life" made from this strength: Extractor Mentis, 2026-12-25)
        # "+12 to all Attributes" is three totals of 12: searched once, or leaving out that one mod would take three steps
        again = every and wt < 3 and name in ("str", "dex", "int") and v in attrs and multi_attr
        if name == "life" and v < 30 and not any("maximum life" in m["key"].lower() for m in mods if m["key"] in in_total):
            again = True   # only the life that strength gives: no mod of its own
        if every and name == "str" and tots.get("dex") == v == tots.get("int"):
            label = "all attributes %g" % v
        if name in ("str", "dex", "int"):
            attrs.add(v)
        (keys if wt >= 3 or (every and not again) else ignored).append({
            "label": label, "ids": ids, "value": v, "quality": None, "range": None, "weight": wt, "kind": "total", "name": name,
            "minor": every and wt < 3})
    required = cluster_enchants(it, mods, ignored) + foulborn_keys(it, mods, ignored) + vestigial_keys(it, mods, ignored)
    if it["class"] == "Amulets" and it["rarity"] == "Rare":
        # the anoint ("Allocates Whispers of Doom") can be worth several divines: only amulets with the SAME anoint compare. The
        # site has one "Allocates #" stat with a numbered choice per notable. Required in every search ("must"), compared there
        # (so not again stat by stat: dup_total). (review, 2026-12-11: anoints were skipped as enchants)
        for m in mods:
            if m["kind"] == "enchant" and m["line"].lower().startswith("allocates "):
                found = [c.split("|", 1) for c in base._choices.get((m["line"].lower(), "enchant"), [])]
                found = [(sid, int(n)) for sid, n in found if n.isdigit()]
                if found:
                    required.append({"label": m["line"] + " (anoint)", "ids": [sid for sid, _ in found], "options": [n for _, n in found],
                                     "value": None, "quality": None, "range": None, "weight": 10, "kind": "mod", "must": True,
                                     "dup_total": True})
                else:
                    ignored.append({"label": m["line"] + " (anoint: no trade stat)", "weight": 0})
    synth_group = None
    if it["rarity"] == "Rare" and it.get("synthesised"):
        # only the ONE best synthesised implicit is boosted: a weak second one (+5 strength) must not push life or res out
        imp = [m for m in mods if m["kind"] == "implicit" and m["key"] not in in_total]
        if imp:
            avg = lambda m: sum(m["vals"]) / len(m["vals"]) if m["vals"] else None
            synth_group = max(imp, key=lambda m: mod_weight(it, m["key"], avg(m)))["group"]
    masked = lambda m, mask: [x for x, real in zip(m["vals"], mask) if real] if mask and len(mask) == len(m["vals"]) else m["vals"]
    if it["rarity"] == "Rare" and "frac_ids" not in it and any(m.get("fractured") for m in mods):
        # Which fractured mod is worth a key is decided ONCE, on my own item (it has tiers; listings don't), and listings get the
        # same decision through listing_it's copy of `it`: a listing's line is my fractured key only if it is the same stat. One key
        # per fractured mod: a two-line mod (Vengeance Razor: bleed chance + bleed damage) is keyed on its most valuable line.
        # A JUNK one (Miracle Scratch: tier 12 +33 mana) adds nothing for a crafter: the item is then priced as a plain rare too.
        chosen = set()
        for g in sorted({m["group"] for m in mods if m.get("fractured")}):
            cand = []
            for m in mods:
                if m["group"] == g and m.get("fractured"):
                    ids, mask, sign = stat_ids(it, m["key"], "fractured")
                    if ids:
                        vals = masked(m, mask)
                        cand.append((mod_weight(it, m["key"], sum(vals) / len(vals) if vals else None) * tier_factor(m.get("tier")), ids[0]))
            if cand and max(cand)[0] >= 3:
                chosen.add(max(cand)[1])
        it["frac_ids"], it["frac_junk"] = chosen, not chosen
    # a skill / socketed-support mod's other line ("Socketed Gems are Supported by Level 18 Volley" + "19% increased Projectile
    # Speed") always comes with it: every item with that mod has it, so it isn't a second key stat. Counted twice it made a wand
    # without a separate projectile speed suffix look ~20% worse (Armageddon Barb, 2026-12-18: 100c from 1 listing, 37 set aside)
    skill_groups = {m["group"] for m in mods if it["rarity"] == "Rare" and m["kind"] == "explicit" and SKILL_MOD.search(m["key"].lower())}
    part_of_skill = lambda m: (m["group"] in skill_groups and m["kind"] == "explicit" and not SKILL_MOD.search(m["key"].lower())
                               and m["key"] not in in_total)
    # the trade site adds same-stat lines into one number (Volley's 19% + a 32% suffix = 51% projectile speed on every listing):
    # a separate mod of the same stat is compared at that sum, not at its own 32
    skill_extra = {}
    for m in mods:
        if part_of_skill(m) and m["vals"]:
            skill_extra[m["key"]] = skill_extra.get(m["key"], 0) + sum(m["vals"]) / len(m["vals"])
    # two rolled mods of one stat ("35% increased Damage" + "13%" for minions) are one number on the trade site, 48%: searched apart,
    # "at least 30" and "at least 8" let much weaker wands in (Behemoth Spire, 2026-12-25)
    twins = defaultdict(list)
    for m in mods if it["rarity"] == "Rare" else ():
        if m["kind"] == "explicit" and m["vals"] and not m.get("fractured") and m["key"] not in in_total and not part_of_skill(m):
            twins[m["key"]].append(m)
    twins = {k: x for k, x in twins.items() if len(x) > 1 and len({len(m["vals"]) for m in x}) == 1}
    for k, x in twins.items():
        both = dict(x[0], twins=True, vals=[round(sum(c), 2) for c in zip(*(m["vals"] for m in x))])
        both["ranges"] = [(sum(r[0] for r in c), sum(r[1] for r in c)) if all(c) else None for c in zip(*(m["ranges"] for m in x))]
        both["value"] = sum(both["vals"]) / len(both["vals"])
        q = [m["quality"] for m in x if m["quality"] is not None]
        both["quality"] = round(sum(q) / len(q), 2) if q else None
        # it matters as much as the better of the two lines: two small accuracy rolls don't make a stat worth searching (Phoenix Siege)
        top = max(x, key=lambda m: mod_weight(it, k, m["value"]) * tier_factor(m.get("tier")))
        both["tier"], both["weigh"] = top.get("tier"), top["value"]
        twins[k] = both
    done = set()
    for m in mods:
        if m["key"] in twins and m["kind"] == "explicit" and not m.get("fractured"):
            if m["key"] in done:
                continue
            done.add(m["key"])
            m = twins[m["key"]]
        if it.get("foulborn") and m.get("foulborn"):
            continue   # required already (see foulborn_keys)
        if it.get("vestigial") and m.get("vestigial"):
            continue   # required already (see vestigial_keys)
        if part_of_skill(m):
            sid, smask, _s = stat_ids(it, m["key"], m["kind"])
            sv = masked(m, smask)
            ignored.append({"label": fill(m["key"], m["vals"]) + " (part of the skill / support mod)", "weight": 0,
                            "left_id": sid[0] if sid else None, "left_v": sum(sv) / len(sv) if sv else None})
            continue
        frac, fids = False, None
        if it["rarity"] == "Rare" and m.get("fractured") and it.get("frac_ids"):
            fids, fmask, fsign = stat_ids(it, m["key"], "fractured")
            frac = bool(fids) and fids[0] in it["frac_ids"]
        if (m["key"] in in_total and not frac) or m["kind"] == "enchant":
            continue  # already counted in a total (a fractured mod is ALSO searched on its own, as fractured)
        if frac:
            # a fractured item is bought for its fractured mod (it can't be lost when crafting): only items with the SAME mod
            # fractured compare (Miracle Scratch: priced from fractured wands with other fractured mods). Always a key, never dropped.
            vals = masked(m, fmask)
            # "dup_total": the same roll is also inside a total key (life, gem levels): the comparison counts it once (stat_vector)
            keys.append({"label": fill(m["key"], m["vals"]) + " (fractured)", "ids": fids, "value": sum(vals) / len(vals) if vals and fsign > 0 else None,
                         "quality": m["quality"], "range": next((r for r in m["ranges"] if r), None), "weight": 10, "kind": "mod",
                         "special": False, "fractured": True, "dup_total": m["key"] in in_total})
            continue
        if it["rarity"] == "Rare" and m["kind"] in ("explicit", "crafted") and (
                (it["class"] in WEAPON_CLASSES and IN_DPS.search(m["key"].lower())) or (it["class"] in ARMOUR and base.LOCAL_DEF.match(m["key"].lower()))):
            continue  # already counted in the weapon's DPS / the item's armour, evasion, energy shield
        off = bool(role and off_type(role, m["key"]))
        if off and not every:
            dead.append(m["key"])
            continue
        if (role in ("spell", "minion") and it["class"] in WEAPON_CLASSES and m["kind"] in ("explicit", "crafted")
                and base.is_local_mod(m["key"], it["class"])):
            # the weapon's OWN attack stats (local crit chance, attack speed, physical / added damage, accuracy) do nothing for a
            # spell or minion user of the wand / sceptre / staff: set aside like its DPS (review, 2026-12-10)
            dead.append(m["key"])
            continue
        ids, mask, sign = stat_ids(it, m["key"], m["kind"])
        one = None if ids else ONE_MORE.match(m["key"])
        if one:
            # the item says "fire an additional Arrow", the trade site only has "fire # additional Arrows": search it as exactly 1
            # (Rune Nock: the bow's best mod was set aside as "no trade stat" and it was priced like a bow without it)
            for plural in ("s", ""):
                k2 = "%s# additional %s%s%s" % (one.group(1), one.group(2), plural, one.group(3))
                ids, mask, sign = stat_ids(it, k2, m["kind"])
                if ids:
                    m = dict(m, key=k2, vals=[1.0], ranges=[None], quality=None)
                    break
        flip = False
        if not ids and ("% reduced " in m["key"] and (every or it["rarity"] == "Rare" and m["key"].lower().endswith(" on you")) or it["rarity"] == "Unique" and GOOD_LESS.search(m["key"])):
            # "33% reduced Bleed Duration on you": the site only has "#% increased", with -33 on such a jewel
            ids, mask, sign = presence_ids(it, m["key"], m["kind"]), None, 1
            flip = bool(ids)
        if not ids and m["line"].lower() in it.get("version_lines", ()):
            continue   # searched, as the line that says which version it is
        if not ids and "Flask" in it["class"] and FLASK_LINE.match(m["key"]):
            continue
        if not ids:
            ignored.append({"label": m["key"] + " (no trade stat)", "weight": 0})
            if it["rarity"] == "Rare" and (m.get("affix") and m["kind"] == "explicit" or m["special"]) and not DULL.search(m["key"]):
                it["blind"] = True
            continue
        vals = [x for x, real in zip(m["vals"], mask) if real] if mask and len(mask) == len(m["vals"]) else m["vals"]
        if sign < 0:
            vals = []
        elif sign == 100:
            vals = [100.0]
        v = sum(vals) / len(vals) if vals else None
        if v is not None and m["kind"] == "explicit" and m["group"] not in skill_groups and skill_extra.get(m["key"]):
            v += skill_extra[m["key"]]   # compared as the site's sum (see skill_extra)
        wt = mod_weight(it, m["key"], m.get("weigh", v))
        if it["rarity"] == "Rare" and m["kind"] == "explicit" and it["class"] in ("Rings", "Amulets") and "total mana cost" in m["key"].lower():
            wt = max(wt, 5)   # "Non-Channelling Skills have -10 to Total Mana Cost": rolled, not the bench craft anyone can add
        low_tier = ""
        if it["rarity"] == "Rare" and m["kind"] == "explicit" and m.get("tier"):
            full, wt = wt, round(wt * tier_factor(m["tier"]), 2)
            if full >= 3 > wt:
                low_tier = " (low tier %d)" % m["tier"]
        old = next((r for r in m["ranges"] if r), None)
        if it["rarity"] == "Rare" and old and old[0] == old[1] and v is not None and 0 < v < old[0]:
            # "10(20)%": an old roll under what the mod always gives today is worth that much less (Dread Bulwark, 2026-12-25: a 1c
            # shield was priced "at least 5c" from shields with twice its bonus)
            wt = round(wt * v / old[0], 2)
        if it["rarity"] == "Rare" and m["kind"] == "explicit" and SKILL_MOD.search(m["key"].lower()):
            # a rolled mod that grants / triggers a skill or curses on hit (Shaper, Elder... items) is what the item is bought for:
            # never dropped before resistances (Skull Turn: Assassin's Mark on hit was left out, 5c next to rings listed for 3 divine)
            wt = max(wt, 9)
        if it["rarity"] == "Rare" and m["kind"] == "implicit" and it.get("synthesised") and m["group"] == synth_group:
            # a synthesised item's implicits are rolled (synthesis), not the base's: they are what it is bought for, and only other
            # synthesised items have them (Sol Palm: Frenzy Charge on Kill was left out, so it got no price among synthesised gloves)
            wt = max(wt, 8)
        elif it["rarity"] == "Rare" and m["kind"] == "implicit" and not m["special"] and not it.get("synthesised"):
            wt *= 0.5  # a base's own implicit comes with the base (Carrion Needle's 45% crit): it rarely makes one item worth more
        if off or flip:
            wt = min(wt, 1)   # a jewel's stat for another kind of build / a small "on you" line: searched, but worth little
        rng = next((r for r in m["ranges"] if r), None)
        if it["class"] in WEAPON_CLASSES and m["key"].lower() == "adds # to # chaos damage":
            wt = 9  # chaos damage is not in physical / elemental DPS: it defines a chaos weapon (Pandemonium Song), never dropped first
        watcher = it["rarity"] == "Unique" and it.get("name") == "Watcher's Eye" and m["kind"] == "explicit"
        if watcher and not re.match(r"#% increased maximum (life|energy shield|mana)$", m["key"].lower()):
            # a Watcher's Eye is bought for its aura mods, each random, even a fixed "+1% max res while affected by Purity of
            # Elements" (2026-12-20: that one was skipped as "every copy has it", priced 10c as any Discipline eye)
            # (all but the three every eye has: Pride's say "while using Pride" and were left out without a word, 2026-12-25)
            wt = 10
        elif watcher:
            continue   # its % life / ES / mana: every eye has them, nobody pays for the roll
        if watcher:
            pass
        elif it["rarity"] == "Unique":
            if m["special"]:
                wt = max(wt, 8)  # a corruption / altar implicit: only some copies have it (Snakebite's Vulnerability on hit)
            elif (not rng or rng[0] == rng[1]) and m["kind"] == "implicit" and it.get("synthesised"):
                # a fixed synthesis implicit (a curse on hit, Onslaught, 4% life): only some copies have it, so it is NOT like the
                # fixed lines below. A good one counts like a corruption implicit; it was skipped without a word (2026-12-23)
                good = (mod_weight(it, m["key"], v) >= 3 and not PLAIN_SYNTH.match(m["key"].lower())
                        and not (R_MINION.search(m["key"].lower()) and role != "minion"))
                wt = max(wt, 8) if good else 1
            elif any(r and r[0] == r[1] and x != r[0] for x, r in zip(m["vals"], m["ranges"])) and rng[0] == rng[1]:
                ignored.append({"label": fill(m["key"], m["vals"]) + " (old roll)", "weight": 0})   # "+12(20)% Chance to Block"
                continue
            elif not rng or rng[0] == rng[1]:
                continue  # a fixed line: every copy of this unique has it, nothing to compare
            else:
                wt = max(wt, 4)
                # what a unique is bought for is its own rolls (Circle of Regret, 2026-12-18: a synthesised "minions have 7%
                # movement speed" was kept and both Herald of Thunder rolls were dropped first):
                # (only implicits: a unique's OWN minion rolls are what Violent Dead / Soulwrest are bought for)
                if m["kind"] == "implicit" and R_MINION.search(m["key"].lower()) and role != "minion":
                    wt = 1      # a minion implicit (synthesis) on gear that isn't for minions: nobody pays for it
                elif m["kind"] == "implicit" and it.get("synthesised") and (mod_weight(it, m["key"], v) < 3 or PLAIN_SYNTH.match(m["key"].lower())):
                    wt = 1      # an ordinary synthesis implicit: shown, not searched (see PLAIN_SYNTH)
                elif m["kind"] == "implicit" and not it.get("synthesised"):
                    wt = 3      # a base implicit (a dagger's crit): still searched, but dropped before the unique's own rolls
                                # (drop_first, see drop_least). A GOOD synthesis implicit (speed, crit, life, a curse on hit...)
                                # keeps its weight: a synthesised unique can be bought for it
        if it["base"].endswith("Cluster Jewel"):
            # a cluster jewel is bought for its notables; the small passives' extra "+18 to Evasion" is filler (Dusk Stone: the two
            # small extras weighed more than Hulking Corpses itself)
            kl = m["key"].lower()
            if "added passive skill is " in kl:
                wt = max(wt, 10)
            elif kl.startswith("added small passive skills also grant"):
                wt = min(wt, 0.75)   # two of them missing = ~12% worse: a jewel with the same notables stays a close match
        summed = m["kind"] == "explicit" and m["group"] not in skill_groups and skill_extra.get(m["key"]) and v is not None
        entry = {"label": (fill(m["key"], [round(v)]) + " (both lines)" if summed else fill(m["key"], m["vals"]) + (" (both lines)" if m.get("twins") else "")) + (low_tier if wt < 3 and not every else ""),
                 "ids": ids, "value": v, "quality": None if summed else m["quality"],
                 # a rare's implicit that comes with its base (not corruption / altar / synthesis): see min_only
                 "base_imp": it["rarity"] == "Rare" and m["kind"] == "implicit" and not m["special"] and not it.get("synthesised"),
                 "range": rng, "weight": wt, "kind": "mod", "special": m["special"], "tier": m.get("tier") if m["kind"] == "explicit" else None,
                 # an implicit only some copies of this unique have (corruption, altar, synthesis): see implicit_check
                 "minor": every and wt < 3, "flip": flip,
                 "bad": bool(it["rarity"] == "Unique" and v is not None and v > 0 and BAD_MORE.search(m["key"])),
                 # "applying -17% to Cold Resistance" on enemies: the lower, the better
                 "low": bool(v is not None and v < 0 and re.search(r"exposure|\benem(y|ies)\b.*resistance|damage taken from|damage taken$|total mana cost|skills cost #", m["key"].lower())),
                 "extra_imp": it["rarity"] == "Unique" and m["kind"] == "implicit" and bool(m["special"] or it.get("synthesised")),
                 "drop_first": bool(it["rarity"] == "Unique" and m["kind"] == "implicit" and not m["special"]
                                    and not it.get("synthesised")),
                 # a top-tier (1-2) roll of a stat that matters: a listing WITHOUT it can't be a close match, even when it was left
                 # out of the search (Cataclysm Road: T1 92.6 life regen, 1c from boots with no regen at all; Awakened: 10c)
                 # ...a ROLL: a fixed one-tier mod ("Remove Ignite and Burning when you use a Flask", always "tier 1") isn't a top roll
                 # (Brimstone Buckle, 2026-12-18: 10,000 similar belts at 1c without it could not count, so one at 90c set 70c)
                 # ...and not on a jewel: jewel mods have 1-2 tiers, so every one is "tier 1" and every listing was "missing one of
                 # your important stats" (Rapture Creed, 2026-12-18: a 1c jewel priced "at least 95c" from jewels with other mods)
                 "top": bool(it["rarity"] == "Rare" and m["kind"] == "explicit" and m.get("tier") and m["tier"] <= 2 and wt >= 3
                             and rng and rng[0] != rng[1] and not is_jewel(it))}
        (keys if wt >= 3 or every else ignored).append(entry)
    # weapon DPS only matters to attack builds: a minion or spell wand / sceptre isn't bought for it (Storm Scratch, a minion wand:
    # "physical DPS 88" was a key that is never dropped, so only minion wands with similar physical damage were compared)
    # a unique weapon whose damage / speed ROLLS are already searched: its DPS is the same thing counted again (review, 2026-12-11:
    # Hezmana's Bloodlust needed DPS 442 AND "adds 8 to 24 physical" AND "107% increased physical damage"): uniques are compared
    # by their rolls
    uniq_rolls = it["rarity"] == "Unique" and any(m["kind"] == "explicit" and IN_DPS.search(m["key"].lower()) and any(r for r in m["ranges"] if r and r[0] != r[1])
                                                  for m in mods)
    if it["class"] in WEAPON_CLASSES and it.get("weapon") and role not in ("spell", "minion") and not uniq_rolls:
        wpn = it["weapon"]
        main_dps = max(wpn.get("pdps", 0), wpn.get("edps", 0))
        for k in ("pdps", "edps"):
            name = "physical DPS" if k == "pdps" else "elemental DPS"
            if 30 <= wpn.get(k, 0) < 0.5 * main_dps:
                # under half the weapon's other damage: a buyer doesn't search it, and requiring it too pushed real mods out
                # of the search (Morbid Blow: elemental DPS 50 was kept next to physical DPS 107 and fire resistance was dropped)
                ignored.append({"label": "%s %d (minor next to the weapon's other damage)" % (name, wpn[k]), "weight": 0})
            elif wpn.get(k, 0) >= 30:
                # bows: bought first for gem levels, an additional arrow, crit, attack speed - their own damage matters less
                # (elemental bow builds barely use it): a normal stat below those, and droppable ("soft") when too little is found.
                # Melee weapons: DPS stays the must-have it is (your rule, 2026-12-10)
                # also soft: a caster-capable weapon whose type is unclear (wand, dagger, sceptre, staff with both attack and spell
                # mods) - its DPS may or may not be what a buyer wants
                bow = it["class"] == "Bows" or (role is None and it["class"] in ("Wands", "Daggers", "Rune Daggers", "Sceptres", "Staves", "Warstaves"))
                keys.append({"label": "%s %d" % ("physical DPS" if k == "pdps" else "elemental DPS", wpn[k]), "weapon": k, "value": wpn[k],
                             "quality": None, "range": None, "weight": 7 if bow else WEAPON_W["dps"], "kind": "weapon", "soft": bow})
    if it["class"] in ARMOUR and it.get("defences") and it["rarity"] == "Rare":
        # ONE key stat for the piece's armour / evasion / energy shield together (at 20% quality): buyers compare similar defences
        # (Blight Salvation: 575 evasion + 114 ES vs helmets with far less, 3c vs 40c)
        defs = {k: v for k, v in it["defences"].items() if v >= 50}
        if defs:
            name = {"ar": "armour", "ev": "evasion", "es": "energy shield", "ward": "ward"}
            wt = {"Body Armours": 8, "Shields": 4}.get(it["class"], 7)   # shields: block / life / res matter more
            # helmets / gloves / boots: buyers pay for life, res, speed... - their base defences only come with the base. Only when
            # a defence mod was rolled ("#% increased Evasion", "+# to Armour") are high defences part of what the item is bought
            # for. Without one, defences barely count (not searched, a small weight in the comparison), so a listing on another
            # base isn't "weaker" for it and good comparables aren't cut out (your rule, 2026-12-10)
            # ...and only a TOP-tier one (1-3): a low-tier defence roll is filler, and Awakened PoE Trade users rarely tick defences
            # on these pieces either (Wrath Palm: a low evasion roll made every search ask for gloves with ~431 evasion)
            def_mod = any(m["kind"] == "explicit" and base.LOCAL_DEF.match(m["key"].lower()) and m.get("tier") and m["tier"] <= 3 for m in mods)
            # body armours and shields too (review, 2026-12-11: Miracle Cloak, a life / res chest, was only compared with chests
            # of ~1413 armour / 336 ES; Dragon Charm's base-only 103 ES was required): a top-tier defence roll keeps the key
            soft_def = not def_mod
            if soft_def:
                # "evasion on gloves still matters a bit, but its own stats matter more" (your rule, 2026-12-11): not searched as a
                # key, weight 3 in the comparison (life ~10, res ~8): a glove with half my evasion counts a few % weaker. A body
                # armour's defences count a little more (5): a chest's base is a bigger part of what it gives
                wt = 5 if it["class"] == "Body Armours" else 3
            entry = {"label": " / ".join("%s %d" % (name[k], v) for k, v in defs.items()) + " (at 20% quality)", "defs": defs,
                     "value": max(defs.values()), "quality": None, "range": None, "weight": wt, "kind": "defence"}
            (ignored if soft_def else keys).append(entry)
            if soft_def:
                # still the same KIND of base, and not far below mine: a floor on my main defence type (70% of mine, no maximum),
                # so an energy shield helmet isn't compared with armour helmets. Not a key stat (outside the limit, never dropped).
                main = max(defs, key=defs.get)
                # 60%: a floor, not a cut-off - between 60% and mine the weight-3 comparison grades it (review, 2026-12-11)
                floors.append({"label": "%s %d+ (same kind of base)" % (name[main], defs[main] * 6 // 10), "kind": "defence_floor",
                               "def": main, "value": defs[main] * 6 // 10, "weight": 0, "quality": None, "range": None})
    if it["rarity"] == "Rare" and not every and not it["base"].endswith("Cluster Jewel") and len([k for k in keys if k["kind"] != "enchant"]) == 1:
        # ONE stat that matters (Entropy Circle, your report 2026-12-25: a ring with 123 resistance, 29 strength and 60 mana was searched
        # by resistance alone: 10,000 rings, 1c, while with strength they start at 5c): its best small stats join the search as
        # "minor", as on a jewel: weighed as before, and the first left out when too few match
        small = sorted((e for e in ignored if e.get("kind") in ("total", "mod") and e.get("ids") and e.get("weight", 0) >= 1 and not e.get("base_imp")
                        and (e.get("tier") or 1) < 6 and not SMALL_SKIP.search(e["label"].lower())),
                       key=lambda e: -e["weight"])[:SMALL_STATS]
        ignored = [e for e in ignored if not any(e is x for x in small)]
        keys += [dict(e, minor=True, label=re.sub(r" \(low tier \d+\)$", "", e["label"])) for e in small]
    keys.sort(key=score, reverse=True)
    # uniques: all their rolls; rares: RARE_KEYS
    # rares: up to RARE_KEYS (eighth review, 2026-12-11: with 4, the stat that mattered was often the one cut - Cataclysm Road's
    # T1 life regen). Searched as "at least ~85% of mine", then "any one / two missing", so more stats no longer means no results.
    limit = 6 if it["rarity"] == "Unique" else 99 if every else RARE_KEYS
    # a fractured key is never cut by the limit (a low roll scored below DPS / life and was left out, so items with OTHER fractured
    # mods compared): it is kept first, and takes one of the slots, so a search doesn't get stricter than before
    frac_k = [k for k in keys if k.get("fractured")]
    keys = [k for k in keys if not k.get("fractured")]
    limit = max(2, limit - len(frac_k)) if frac_k else limit
    if floors or (it["class"] in ("Helmets", "Gloves", "Boots") and it["rarity"] == "Rare" and not any(k["kind"] == "defence" for k in keys)):
        # the base floor takes the slot the defence key had: the freed slot must not pull in a minor stat as a must-have
        # (live test, 2026-12-11: +14% rarity made Wrath Palm 60c -> 120c, +300 accuracy made Rage Paw 20c -> 1c). Also a piece
        # with no defence key at all (all defences under 50): the same 3 stats, not a 4th minor one
        limit = max(2, limit - 1)
    extra = keys[limit:]
    # one top-tier (1-2) mod that the cut left out is searched too: otherwise the cheapest listings fetched are items WITHOUT it
    # (Cataclysm Road: T1 92.6 life regen left out, 10 of 10 fetched boots had none, 1c; Awakened, which ticks it, 10c). It is
    # the first stat dropped when too few match, and then the comparison still keeps listings without it out of close matches.
    top = [e for e in extra if e.get("top")][:1]
    extra = [e for e in extra if e not in top]
    keys = required + frac_k + keys[:limit] + top + floors   # a cluster jewel's size / type always come first and are never left out
    ignored += [dict(e, label=e["label"] + " (less important)") for e in extra]
    if it.get("main_only"):   # see jewel_check
        ignored += [k for k in keys if k.get("minor")]
        keys = [k for k in keys if not k.get("minor")]
    return keys, ignored, dead


GRANT = "added small passive skills grant: "


def cluster_enchants(it, mods, ignored):
    """Cluster jewels: the enchants say what KIND of jewel it is (number of passives, jewel sockets, what the small passives grant).
    They are always required, exactly as on mine: an 8-passive jewel is not comparable with a 12-passive one."""
    if not it["base"].endswith("Cluster Jewel"):
        return []
    req, grants = [], []
    for m in mods:
        if m["kind"] != "enchant":
            continue
        if m["line"].lower().startswith(GRANT):
            grants.append(m["line"])
            continue
        ids, mask, _ = stat_ids(it, m["key"], "enchant")
        vals = [x for x, real in zip(m["vals"], mask) if real] if mask and len(mask) == len(m["vals"]) else m["vals"]
        if not ids or not vals:
            ignored.append({"label": m["line"] + " (no trade stat)", "weight": 0})
            continue
        req.append({"label": m["line"], "ids": ids, "value": vals[0], "quality": None, "range": None, "weight": 10, "kind": "enchant"})
    if grants:
        # the trade site has ONE stat for this with a numbered choice per kind of jewel ("stat id|choice"); a kind with two lines
        # (axes + swords) is one choice whose text has both lines
        found = [c.split("|", 1) for c in base._choices.get(("\n".join(grants).lower(), "enchant"), [])]
        found = [(sid, int(n)) for sid, n in found if n.isdigit()]
        label = "small passives grant: " + " / ".join(g[len(GRANT):] for g in grants)
        if found:
            req.append({"label": label, "ids": [sid for sid, _ in found], "options": [n for _, n in found], "value": None, "quality": None,
                        "range": None, "weight": 10, "kind": "enchant"})
        else:
            ignored.append({"label": label + " (no trade stat)", "weight": 0})
    return req


# ------------------------------------------------------------------------------------------------------------- searches
def window(e, widen=1.0, unique=False):
    """'Like yours' range for one key stat: similar ROLL QUALITY inside its tier when the tier range is known (+-25% of the tier's
    width, at least 1 point), else +-10% (totals, DPS, defences). widen=2 doubles it."""
    v = e["value"]
    if v is None:
        return None
    dec = abs(v - round(v)) > 1e-6
    if not dec and abs(v) < 5:
        return {"min": int(v), "max": int(v)}   # +2 gem levels: exactly 2, also when widened (+1 daggers are a cheaper kind of item)
    if e.get("range"):
        lo, hi = sorted(e["range"])
        half = max((0.2 if unique else 0.25) * (hi - lo), 0.01 if dec else 1) * widen
    else:
        half = max(0.10 * abs(v), 0.01 if dec else 1) * widen
    r = lambda x: round(x, 2) if dec else int(math.floor(x + 1e-9))
    return {"min": r(v - half), "max": (round(v + half, 2) if dec else int(math.ceil(v + half - 1e-9)))}


def is_jewel(it):
    """A rare ordinary or abyss jewel (not a cluster jewel, whose size and type are searched exactly)."""
    return it["rarity"] == "Rare" and it["class"] in ("Jewels", "Abyss Jewels") and not it["base"].endswith("Cluster Jewel")


def jewel_min(e):
    """Jewels (your rule, 2026-11-12): a stat counts as 'like mine' when it is at most 2 points below mine, with no upper limit.
    Jewel rolls are small numbers, so the usual window (a share of the roll range) matched almost nothing: Bramble Spark found one
    listing, at 100 divine, where this finds 134 from 1c."""
    # your rule, 2026-12-18: each stat at least MINE (was up to 2 below)
    v = e["value"]
    if v is None or v <= 0:
        return None
    if abs(v - round(v)) < 1e-6:
        return {"min": int(round(v))}
    return {"min": round(v, 2)}


def unique_min(e):
    """Uniques (your rule, 2026-12-16): a rolled stat counts as 'like mine' when it is at most 2 points below mine, with no upper
    limit, in every search (also the ceiling). Daresso's Defiance with 89 life / 201% was priced 55c from copies with 81-86 life;
    the window (+-20% of the roll range) let much lower rolls in. Small whole numbers (+1 gem level): at least mine. Decimals
    (0.4% leech): at most 20% of the roll range (or 10%) below. Negative values keep the usual window."""
    v = e["value"]
    if v is None or v < 0:
        return None
    if abs(v - round(v)) > 1e-6:
        rng = e.get("range")
        drop = 0.2 * abs(rng[1] - rng[0]) if rng and rng[0] != rng[1] else 0.1 * v
        return {"min": round(v - drop, 2)}
    if v < 5:
        return {"min": int(round(v))}
    if re.search(r"levels?\b.*\bgems?\b|gem levels", (e.get("label") or "").lower()):
        return {"min": int(round(v))}   # gem levels: always mine or more (Crest of Desire: +8 was searched from +6)
    return {"min": max(int(round(v)) - 2, 4)}   # never looser than a roll of 4 is: +5 was searched from 3, +4 from 4 (review, 2026-12-25)


CEILING_SHARE = 0.9   # "about as good": totals / DPS / defences at least 90% of mine (Corruption Aegis: a better shield with 141 life vs
                      # my 152); a rolled stat at most 10% of its roll range below mine


def ceiling_min(e):
    """Lower limit for the ceiling search: about as good as mine on this key stat (small whole numbers like +2 gem levels: exactly)."""
    v = e["value"]
    if v is None:
        return None
    if abs(v - round(v)) < 1e-6 and abs(v) < 5:
        return {"min": int(v)}
    rng = e.get("range")
    if rng and rng[0] != rng[1]:
        # a rolled stat: at most 10% of its roll range below mine (Tavukai: near-top rolls must not be capped by low-roll copies)
        x = v - 0.10 * abs(rng[1] - rng[0])
    else:
        x = v * CEILING_SHARE   # totals, DPS, defences: at least 90% of mine
    return {"min": round(x, 2) if abs(v - round(v)) > 1e-6 else int(math.floor(x + 1e-9))}


MIN_SHARE = 0.85   # the rare search (eighth review, 2026-12-11): every stat at least ~85% of mine, no maximum


def min_only(e):
    """Lower limit for the rare search, as Awakened PoE Trade ticks stats: totals / DPS / defences at least 85% of mine, a rolled
    stat at most 15% of its roll range below mine, small whole numbers (+2 gem levels) at least mine. No maximum: better items are
    found too, and are what keeps the price from going above them."""
    v = e["value"]
    if v is None:
        return None
    # your rules, 2026-12-18: total elemental res at most 5 below mine (84 was searched from 70), and movement speed exactly mine
    # or more (30 -> 30, 35 -> 35: buyers pay more for each step)
    if e.get("kind") == "total" and e.get("name") == "eleres" and v > 0:
        return {"min": int(math.floor(max(v - 5, v * MIN_SHARE) + 1e-9))}
    if e.get("kind") == "total" and e.get("name") == "movespeed" and v > 0:
        return {"min": int(math.floor(v + 1e-9))}
    rng = e.get("range")
    if e.get("base_imp") and v > 0 and rng and rng[0] > 0:
        # any roll of the base's own implicit (Gale Flight, 2026-12-23: 25% crit was searched from 23, so a better quiver at 5c with
        # 20% was never seen and it said 40c). Never stricter than the usual limit; the comparison still counts a lower roll
        low = min(rng[0], min_only(dict(e, base_imp=False))["min"])
        return {"min": int(low) if low == int(low) else low}
    dec = abs(v - round(v)) > 1e-6
    if not dec and abs(v) < 5:
        return {"min": int(v)}
    x = v - (1 - MIN_SHARE) * abs(rng[1] - rng[0]) if rng and rng[0] != rng[1] else v * MIN_SHARE
    if e.get("kind") == "mod" and v >= 10:
        # a narrow tier (33-36%): 15% of it is half a point, so 36% evasion was searched from 35 and a 10c amulet with 33 was never seen
        # (Behemoth Idol, 2026-12-25). A roll within CLOSE_TOL counts as the same when compared, so it is searched too
        x = min(x, v * (1 - CLOSE_TOL) if dec else math.ceil(v * (1 - CLOSE_TOL) - 1e-9))
    if e.get("kind") in ("mod", "total") and v > 0:
        # your rule, 2026-12-18: a rare's stat at most 5 points below mine (89 life searched from 75 let much weaker items in).
        # Weapon DPS and armour / evasion / ES (hundreds) keep the share above: 5 of 800 would match nothing.
        x = max(x, v - 5)
    return {"min": round(x, 2) if dec else int(math.floor(x + 1e-9))}


def drop_least(keys, n):
    """The key stats without the n least important ones - a weapon's DPS and an armour piece's defences are never dropped."""
    out = list(keys)
    for _ in range(n):
        drop = [j for j in range(len(out)) if (out[j]["kind"] not in ("weapon", "defence", "enchant", "defence_floor") or out[j].get("soft"))
                and not out[j].get("fractured") and not out[j].get("must")]
        # keep at least 2 key stats - and on a cluster jewel at least one stat besides its enchants (which only say what kind it is)
        if not drop or len([e for e in out if e["kind"] != "defence_floor"]) <= 2 or (len(drop) <= 1 and any(e["kind"] == "enchant" for e in out)):
            break
        # the least important goes first, by the same score the key stats are ranked with: weight, adjusted for the roll. (By
        # weight alone a bottom-tier 11% crit chance was kept and a maximum-roll 30% poison damage was dropped: Death Bane.)
        # ...a unique's implicits before its own rolls (Circle of Regret, 2026-12-18)
        out.pop(min(drop, key=lambda j: (not out[j].get("drop_first"), score(out[j]), -j)))
    return out


SOCKET_LINE = re.compile(r"Has (\d+|#) Sockets?\b")   # also "Has # Socket (no trade stat)" / "(less important)" labels


def socketed_jewellery(it):
    """A rare ring / amulet with sockets (an Unset Ring): only ones with as many sockets compare - a socket holds a gem (Ghoul
    Band: 1c among all rings; your call, 2026-12-11). Uniques are searched by name, which already fixes their sockets."""
    return it["class"] in ("Rings", "Amulets") and it.get("sockets", 0) > 0 and it["rarity"] != "Unique"


def build(it, keys, mode, widen=1.0, need=None, near=False, also=None, free=False):
    """Trade query. mode 'like': every key stat inside its window. mode 'ceiling': every key stat at least mine, no maximum.
    need=N: of the mod / total stats, any N inside their window are enough (weapon DPS, defences, enchants still required)."""
    # "securable" = instant buyout only (merchant tabs: a price anyone can buy at, no whisper), as Awakened PoE Trade does by default
    # (your rule, 2026-12-10). Was "available" (also in-person listings of sellers online), whose low prices were more often fake.
    q = {"status": {"option": "securable"}, "stats": [{"type": "and", "filters": []}],
         "filters": {"misc_filters": {"filters": {"corrupted": {"option": "true" if it["corrupted"] else "false"}}},
                     "trade_filters": {"filters": {"price": {"option": "chaos_divine"}}}}}
    if it["rarity"] == "Unique":
        q["name"], q["type"] = it["name"], it["base"]
        # a Foulborn copy has different mods from the normal one: compare each only with its own kind
        q["filters"]["misc_filters"]["filters"]["mutated"] = {"option": "true" if it.get("foulborn") else "false"}
        q["filters"]["misc_filters"]["filters"]["vestigial"] = {"option": "true" if it.get("vestigial") else "false"}
        if it.get("synthesised"):
            # a synthesised copy carries its synthesis implicits: compare only with other synthesised copies
            q["filters"]["misc_filters"]["filters"]["synthesised_item"] = {"option": "true"}
    else:
        # compared only with items in the same state, as Awakened PoE Trade does: fractured / synthesised items sell for more to
        # crafters, so with them in the results a plain rare looked worth more than it is
        mf = q["filters"]["misc_filters"]["filters"]
        for flag, fid in (("fractured", "fractured_item"), ("synthesised", "synthesised_item"), ("mirrored", "mirrored"), ("split", "split")):
            if flag == "fractured" and it.get("frac_junk"):
                continue   # a junk fractured mod: fractured or not doesn't change the price, compare with both
            mf[fid] = {"option": "true" if it.get(flag) else "false"}
        cat = "jewel.cluster" if it["base"].endswith("Cluster Jewel") else base.CATEGORY.get(it["class"])
        if it["base"] == "Stygian Vise":
            cat = None   # its abyss socket has no trade stat: only Stygian Vises compare (Apocalypse Tether: 1c among all belts)
        if cat:
            q["filters"]["type_filters"] = {"filters": {"category": {"option": cat}}}
        else:
            q["type"] = it["base"]
    if it["class"] in base.LINK_CLASSES and it.get("links", 0) >= 5:
        q["filters"]["socket_filters"] = {"filters": {"links": {"min": it["links"], "max": it["links"]}}}
    elif socketed_jewellery(it):
        q["filters"]["socket_filters"] = {"filters": {"sockets": {"min": it["sockets"]}}}
    wf, af, must = {}, {}, []
    # "any N of": the item's most valuable stat is never the one left out (Behemoth Pendant, 2026-12-13: "any 3 of 4" returned
    # 664 amulets, the 10 cheapest all without its +23% DoT multiplier - none comparable - so the 25c from the 3 with all four
    # stood, while ones missing only the minor lightning damage went for 1c). Keys come most valuable first.
    top_key = next((e for e in keys if e["kind"] in ("mod", "total") and not e.get("fractured") and not e.get("must")), None) \
        if need is not None and need >= 2 and not free else None   # free: none of them required (see _check)
    for e in keys:
        if e["kind"] == "defence_floor":   # same kind of base: my main defence type at least half of mine, in every search
            af[e["def"]] = {"min": e["value"]}
            continue
        low = e.get("low") and e["value"] is not None
        # (low: worked out as if it were 17 instead of -17, and turned round below)
        p = dict(e, value=-e["value"], range=(-e["range"][1], -e["range"][0]) if e.get("range") else None) if low else e
        lim = ceiling_min(p) if mode == "ceiling" else min_only(p) if mode == "min" else window(p, widen, it["rarity"] == "Unique")
        if mode != "ceiling" and is_jewel(it) and e["kind"] in ("mod", "total"):
            lim = jewel_min(e) or lim
        if e.get("flip") and e["value"]:
            lim = {"max": -int(round(e["value"])) + (2 if it["rarity"] == "Unique" and e["value"] >= 5 else 0)}   # -33 or lower (a unique: at most 2 worse, as unique_min)
        # gem levels, and rolls of 5 or 6, keep the same limit in the "rolls near mine" search (it let +7 in for a +8) - review, 2026-12-25
        whole = p["value"] is not None and p["value"] >= 5 and abs(p["value"] - round(p["value"])) < 1e-6
        small = whole and (p["value"] < 7 or unique_min(p) == {"min": int(round(p["value"]))})
        if it["rarity"] == "Unique" and e["kind"] in ("mod", "total") and (not near or small) and not e.get("flip"):   # near: the usual window (see _check)
            lim = unique_min(p) or lim
            if p["value"] is not None and p["value"] < 0 and "min" in lim:   # -6% max res: -6 or better, no upper limit
                lim = {"min": p["value"] - (2 if p["value"] <= -5 else 0)}
            if e.get("bad"):   # at most 2 worse than mine
                lim = {"max": int(round(e["value"])) + 2}
        if low and lim:
            lim = {{"min": "max", "max": "min"}[k]: -v for k, v in lim.items()}
        if e["kind"] == "enchant":   # a cluster jewel's size / type: exactly mine in every search
            lim = {"min": e["value"], "max": e["value"]} if e["value"] is not None else None
        if e["kind"] == "weapon":
            if not (e.get("soft") and need is not None):   # a bow's DPS is not required in the "any N of" searches
                wf[e["weapon"]] = lim
        elif e["kind"] == "defence":
            for k, v in e["defs"].items():
                one = dict(e, value=v)
                af[k] = ceiling_min(one) if mode == "ceiling" else min_only(one) if mode == "min" else window(one, widen)
        else:
            if e["value"] is not None and e["ids"][0].startswith("explicit.pseudo_timeless_jewel"):
                lim = {"min": int(e["value"]), "max": int(e["value"])}   # a seed: a higher one isn't better, it is another jewel
            f = [trade_id(i, lim) for i in e["ids"]]
            if e.get("options"):   # a choice stat: the stat id with the number of the choice
                f = [{"id": i, "value": {"option": o}} for i, o in zip(e["ids"], e["options"])]
            if e.get("fractured") or e.get("must") or e["kind"] == "enchant" or e is top_key or (also is not None and e is also):
                # the fractured mod / an anoint / a cluster jewel's size and type: required in every search, also "any N of"
                must.append(f)
                continue
            if len(f) == 1:
                q["stats"][0]["filters"].append(f[0])
            else:  # the same mod under several trade ids: an item has one of them
                q["stats"].append({"type": "count", "value": {"min": 1}, "filters": f})
    q["stats"] = [g for g in q["stats"] if g["filters"]]
    if need is not None and q["stats"]:
        # one "count" group: an item matching any `need` of them is returned (a stat under several ids still counts once,
        # since an item carries only one of those ids)
        held = (1 if top_key is not None else 0) + (1 if also is not None and also is not top_key and any(also is e for e in keys) else 0)
        q["stats"] = [{"type": "count", "value": {"min": max(1, need - held)}, "filters": [f for g in q["stats"] for f in g["filters"]]}]
    must += [[{"id": i} for i in ids] for ids in it.get("foulborn_rest") or []]   # the same Foulborn version (see foulborn_keys)
    must += it.get("version_rest") or []   # the same version of a unique that has several
    some, want = it.get("version_some") or [], it.get("version_need")
    if want is None:
        must += some   # its lines that only some copies have
    elif want and some:
        q["stats"].append({"type": "count", "value": {"min": want}, "filters": [x for f in some for x in f]})
    if it["class"] == "Rings" and it["rarity"] == "Rare" and not any("use other Rings" in x for x in it.get("mod_lines") or []):
        # a ring that rules out a second one is another thing: cheap, with double the stats (your call, 2026-12-25)
        q["stats"].append({"type": "not", "filters": [{"id": NO_OTHER_RINGS}]})
    for f in must:
        q["stats"].append({"type": "and", "filters": f} if len(f) == 1 else {"type": "count", "value": {"min": 1}, "filters": f})
    if wf:
        q["filters"]["weapon_filters"] = {"filters": wf}
    if af:
        q["filters"]["armour_filters"] = {"filters": af}
    return q


# ------------------------------------------------------------------------------------------- how close is a listing to mine
# A search only checks the 2-4 key stats, so two listings it returns can be very different items: one a bare copy of mine, another
# with an Elder support gem and +2 gem levels on top (Death Bane: the four "comparables" at 2-125 divine were all of that kind).
# The fetch returns every listing's full mods, so each one is compared with mine on EVERY stat that carries weight:
#   worse  = share of my stats' weight the listing lacks or has clearly less of     (it is a weaker item than mine)
#   better = weight of what it has beyond mine (higher rolls, mods I don't have), as a share of my weight   (a stronger item)
# A listing low on both is a CLOSE MATCH: a real comparable. Prices come from those when there are any (your rule, 2026-11-12:
# "if my rolls are 2 or 3 points below an item listed for 1 divine, price it close to that item, not at the cheapest").
CLOSE = 0.2        # close match: at most this share worse AND at most this share better
FLOOR_CHECK_MIN = 20   # an "at least" this high (chaos)...
FLOOR_CHECK_FEW = 5    # ...from fewer listings than this missing one stat: check my top stat alone (see judged)
FEW_GOOD = 5           # fewer than this with all my stats, all clearly better: only a ceiling (see good)
LESS_LACK = 0.03      # a "missing one stat" group lacks clearly less than another: this much
SAME_LACK = 0.05      # two "missing one stat" groups this close in how much they lack: about equally important stats
BETTER_MIN = 0.05  # at least this much better overall ("a bit better" in the box): mine is priced a step under it
GOOD = 0.05        # as good as mine: at most this share worse overall (better by any amount) - the cheapest such sets the price
HALF_LOW = 0.5      # a listing with less than this share of one of my key stats is missing it
FLOOR_ROWS = 5      # a rare's box: up to this many different prices...
JUMP = 5            # ...and up to two more while one row is over this many times the row above it
ROOF_ROW = 10       # a far better item at more than this many times my price gets no row under an "at least" price
FAR_BETTER = 0.5   # ...unless even the cheapest as-good one is this share better than mine: then it's only a roof
UNDER_MAX = 1.5    # priced under a clearly better listing: its price / how much better it is, at most a third off (/ 1.5)
CAP_WORSE = 0.11    # with as-good listings there, only listings at most this much weaker on my stats may cap below them
                    # (0.10 -> 0.11, your call 2026-12-17: Rift Gyre 8c under a 10c as-good ring, while six 11% weaker were 1c)
EXTRA_CREDIT = 0.5  # a capping listing's extras (what mine lacks) count half; none if it is worse than mine on my stats
CLOSE_TOL = 0.10   # a roll within 10% of mine counts as the same
CLOSE_SPAN = 0.40  # ... and the difference counts in full once it is 50% apart
FILLER_SHORT = 0.5  # a listing short of one of my set-aside (filler) stats: that counts half against it
ATTR_FULL = 30      # an attribute total counts in full from +30 (+4 to all attributes: about a seventh)


def listing_item(item):
    """The part of a fetched listing's item needed to compare it with mine: its mod lines by kind and the site's own DPS / defences."""
    lines = []
    for field, kind in (("implicitMods", "implicit"), ("explicitMods", "explicit"), ("craftedMods", "crafted"), ("fracturedMods", "explicit")):
        for m in item.get(field) or []:
            if isinstance(m, dict):
                dom = m.get("domain") or kind
                k = "crafted" if dom == "crafted" or (m.get("flags") or {}).get("crafted") else "implicit" if dom == "implicit" else kind
                text = m.get("description") or ""
            else:
                k, text = kind, str(m)
            # the site's link markup: "[affliction_notable_hulking_corpses|Hulking Corpses]" -> "Hulking Corpses", "[Spells]" ->
            # "Spells" (Dusk Stone: every listing's notable went unrecognised, so all came out 100% worse than mine)
            text = re.sub(r"\[([^\[\]|]*)\|([^\[\]]*)\]", r"\2", text)
            text = re.sub(r"\[([^\[\]|]*)\]", r"\1", text)
            # third item: a fractured line, so it is compared with my fractured mod the same way (as its own key)
            lines += [(x.strip(), k, field == "fracturedMods") for x in re.sub(r"\bwhile\n(?=affected )", "while\v", text).split("\n") if x.strip()]
    ext = item.get("extended") or {}
    return {"lines": lines, "ext": {k: ext[k] for k in ("pdps", "edps", "ar", "ev", "es", "ward") if ext.get(k)}}


def listing_mods(li):
    """A listing's mod lines in the form parse_mods gives for my own item (no tiers / roll ranges: the site's text has none)."""
    out = []
    for n, row in enumerate(li["lines"]):
        line, kind, frac = (tuple(row) + (False,))[:3]   # older cached listings: (line, kind) only
        line = line.replace("\v", "\n")   # one sentence over two lines, as parse_mods keeps it
        vals = [float(mm.group(1)) for mm in VAL.finditer(line)]
        out.append({"key": VAL.sub("#", line).strip(), "kind": kind, "vals": vals, "ranges": [None] * len(vals), "tier": None, "group": n,
                    "line": line, "affix": None, "fractured": frac, "special": False, "value": sum(vals) / len(vals) if vals else None, "quality": None})
    return keep_numbers(out)


def listing_it(it, li):
    """My item's description with the listing's own DPS / defences in place of mine (same class and rarity: it came from my search)."""
    it2, ext = dict(it, listing=True), li["ext"]
    if it.get("weapon"):
        it2["weapon"] = dict(it["weapon"], pdps=ext.get("pdps") or 0, edps=ext.get("edps") or 0)
    if it["class"] in ARMOUR:
        it2["defences"] = {k: ext[k] for k in ("ar", "ev", "es", "ward") if ext.get(k)}
    return it2


def stat_vector(it, mods, role):
    """Every stat of an item that carries weight -> {stat: {"v": value, "w": weight}} (the key stats AND the ones set aside)."""
    keys, ignored, _ = key_stats(it, mods, role)
    vec, left = {}, {}
    for e in ignored:   # stats of no weight: listing_vector takes them off a listing's too
        i = e.get("left_id") or (e["ids"][0] if e.get("ids") and e.get("kind") == "mod" and not e.get("weight") else None)
        if i or (e.get("kind") == "total" and not e.get("weight")):   # (total life under 30)
            k = ("mod", i.split("stat_")[-1]) if i else ("total", e["name"])
            left[k] = left.get(k, 0) + abs((e["left_v"] if "left_id" in e else e["value"]) or 0)
    it["left_out"] = left
    for e in keys + [x for x in ignored if x.get("weight", 0) > 0 and x.get("kind")]:
        if e.get("dup_total"):
            continue   # a fractured roll that is also inside a total key: compared once, in the total (every search requires it anyway)
        if e["kind"] == "total":
            k, v = ("total", e["name"]), e["value"]
        elif e["kind"] == "mod":
            k, v = ("mod", e["ids"][0].split("stat_")[-1]), -e["value"] if e.get("low") else e["value"]
        elif e["kind"] == "weapon":
            k, v = ("weapon", e["weapon"]), e["value"]
        elif e["kind"] == "defence":
            k, v = ("defence",), sum(e["defs"].values())
        else:
            continue   # a cluster jewel's size / type: every search already asks for exactly mine
        old = vec.get(k)
        is_key = any(e is x for x in keys) and not e.get("minor")
        vec[k] = {"v": (old["v"] or 0) + (v or 0) if old else v, "w": max(old["w"], e["weight"]) if old else e["weight"],
                  "top": bool(e.get("top")) or bool(old and old.get("top")), "key": is_key or bool(old and old.get("key"))}
    return vec


def listing_vector(it, li, role, mine):
    """A listing's stats, to compare with mine. Its physical and elemental DPS are always the site's real numbers when mine count: key_stats
    leaves out the smaller one when the other is over twice as high, so a sceptre with 102 physical AND 220 elemental DPS was "missing"
    my 97 physical (Hypnotic Grinder, 2026-12-25)."""
    it2 = listing_it(it, li)
    vec = stat_vector(it2, listing_mods(li), role)
    # a stat my item has too, but at no weight (the second line of a socketed-support mod, two small accuracy rolls), counts on a listing
    # only for what it has MORE of it: an exact copy of Spirit Claw was "22% better", so 20c gloves were priced 15c (2026-12-25)
    for k in [k for k in vec if k not in mine and k in it.get("left_out", {})]:
        v = abs(vec[k]["v"] or 0)
        more = 1 - it["left_out"][k] / v if v else 0
        if more <= CLOSE_TOL:
            del vec[k]
        else:
            vec[k]["w"] = round(vec[k]["w"] * more, 2)
    for k, v in it2["left_out"].items():   # the other way round: 29 life next to my 31 is a little less life, not none
        if v and k in mine and k not in vec and (mine[k]["v"] or 0) > 0:
            vec[k] = {"v": v, "w": mine[k]["w"], "top": False, "key": True}
    for k in mine:
        if k[0] == "weapon" and k not in vec and li["ext"].get(k[1]):
            vec[k] = {"v": li["ext"][k[1]], "w": mine[k]["w"], "top": False, "key": True}
    every_gem = vec.get(("total", "gems:all"))
    for k in mine if every_gem else ():
        if k[0] == "total" and k[1].startswith("gems:") and k not in vec:   # +1 to all gems is +1 to my fire gems as well
            vec[k] = dict(every_gem, w=mine[k]["w"])
    return vec


def missing_top(mine, theirs):
    """The first of my stats that matters a lot which the listing lacks (its stat_vector key), or None. See lacks_top."""
    total = sum(s["w"] for s in mine.values()) or 1.0
    for k, s in mine.items():
        if not (s.get("top") or s["w"] >= VETO_SHARE * total):
            continue
        t = theirs.get(k)
        if not t:
            return k
        if s["v"] and t["v"] is not None and s["v"] > 0 and t["v"] < VETO_LOW * s["v"]:
            return k
    return None


def lacks_top(mine, theirs):
    """True when the listing lacks one of my stats that matters a lot: not a close match, and it can't cap my price.
    "Matters a lot" = a top-tier (1-2) mod (see "top" in key_stats), or a stat worth at least VETO_SHARE of my item's weight;
    "lacks" = doesn't have it, or under VETO_LOW of mine. Adding it up dilutes one missing big stat across the rest (Cataclysm Road:
    boots with no life regen at all came out only 10% worse) - eighth review, 2026-12-11."""
    return missing_top(mine, theirs) is not None


WATCH_CLOSE = 15   # `track` watches up to this many listings, only ones CLOSE to mine (your call, 2026-12-17)


def watch_list(found, watch_q, watch_seen):
    """(query, listings) for `track` to re-check. Rares: ONLY listings close to mine (at most CLOSE worse and better) - a far
    better item that sold says nothing about mine (your call, 2026-12-17) - from the search holding the most of them; none close:
    nothing watched (and no tracking search spent on it). Uniques / no comparison: the "like yours" listings, as before."""
    if not any("worse" in l for f in found for l in f[1]):
        return watch_q, list(watch_seen[:10])
    near = lambda ls: sorted((l for l in ls if "worse" in l and l["worse"] <= CLOSE and l["better"] <= CLOSE),
                             key=lambda l: l["worse"] + l["better"])[:WATCH_CLOSE]
    best = max(found, key=lambda f: len(near(f[1])))
    return best[5], near(best[1])


UNIQUE_THIN = 10  # a unique's tight search (rolls at most 2 below mine) found fewer: also search rolls near mine (see _check)
FEW_FAR = 20   # search A found at most this many, all far better than mine: also run "any K-1" (see _check)


def all_far_better(it, mods, role, listings):
    """True when every listing (with item lines) that compares is at least FAR_BETTER better than mine overall."""
    try:
        mine = stat_vector(it, mods, role)
    except Exception:
        return False
    n = 0
    for l in listings:
        li = l.get("item")
        if not li:
            continue
        try:
            w, b = closeness(mine, listing_vector(it, li, role, mine))
        except Exception:
            continue
        n += 1
        if b - w < FAR_BETTER:
            return False
    return n > 0


VETO_SHARE = 0.15   # a stat worth 15%+ of my item's weight...
VETO_LOW = 0.7      # ...under 70% of mine counts as missing


def closeness(mine, theirs):
    """(worse, better): how much weaker / stronger a listing is than my item, each as a share of my item's total stat weight."""
    total = sum(s["w"] for s in mine.values()) or 1.0
    worse = better = 0.0
    for k, s in mine.items():
        t = theirs.get(k)
        # what mine has that was set aside as filler (not a key stat) counts half when the listing has less of it: a tier-7 life
        # regen roll is not why anyone buys the ring (Maelström Spiral, 2026-12-16). Older vectors have no "key": counted in full.
        lose = s["w"] * (FILLER_SHORT if s.get("key") is False else 1.0)
        if not t:
            worse += lose
        elif s["v"] and t["v"] is not None:
            d = (t["v"] - s["v"]) / abs(s["v"])
            part = min(1.0, max(0.0, abs(d) - CLOSE_TOL) / CLOSE_SPAN)
            if d < 0:
                worse += lose * part
            else:
                better += s["w"] * part
    better += sum(t["w"] for k, t in theirs.items() if k not in mine)
    return round(worse / total, 2), round(better / total, 2)


WEAK_ITEM = 10   # all my stats together weigh less than this: nothing on the item is "important" (one good roll weighs about 8-10)
NEAREST = 5   # no close match: judge from this many of the listings most like mine


def judge(pool, cheapest=False, tops=()):
    """No close match: a price by judgement, from how each listing's stats compare with mine (your rules, 2026-11-12: "check my
    stats against the other items' stats and make a price"; "if an item with better stats is for sale at 10c, mine must be lower").
      ratio    = the listing's worth next to mine by stat weight: 1 - worse + better (1.25 = a quarter better than mine overall)
      estimate = its price / ratio: what mine would cost at the same price per unit of stats (ratio kept within 0.5 - 2: a listing
                 more different than that says little about mine)
    The price is the middle of the 3 lowest estimates among the NEAREST listings most like mine - and never above the estimate
    from any listing that is better than mine overall. -> {"price", "used": [...], "near": [...], "roof": listing or None}"""
    for l in pool:
        l["ratio"] = round(1 - l["worse"] + l["better"], 2)
    # listings missing one of my important stats (lacks_top) are WEAKER items: no price comes from them (your rule, 2026-12-10:
    # "the price checker cant really give me prices based on items worse than mine"). When nothing else comparable is listed, they
    # only say "at least": a buyer pays that for less than mine. A clearly better listing says "at most". (Live test, 2026-12-11:
    # Tempest Edge / Brimstone Wind came out 1c, judged from daggers / bows without their gem levels.)
    full = [l for l in pool if not l.get("lacks_top")]
    weak = [l for l in pool if l.get("lacks_top")]
    if weak and not [l for l in full if l["ratio"] < 1 + CLOSE and l["id"] not in tops]:   # tops: see `lone` in _check
        # each group of weaker items (the same stat of mine missing) says "at least its price": the best-priced group says the
        # most. The cheapest of all was the group missing my most-wanted stat (Corpse Urge, 2026-12-18: boots without the Shaper
        # ailment avoidance at 1c set "at least 1c", while ones with it, missing only the life regen, start at 10c). A group needs
        # 3 listings to count unless it is the only one (one odd listing is no floor).
        groups = {}
        for l in sorted(weak, key=lambda l: (l["chaos"], -l["ratio"], l["worse"])):   # (never by the site's order: see `top`)
            groups.setdefault(l.get("lacks"), []).append(l)
        # The floor is that group's CHEAPEST (was the middle of its 3 cheapest: 10c / 60c / 70c said "at least 60c" while one
        # like it sold for 10c - your rule: no skipping a cheap listing).
        cand = [g[:3] for g in groups.values() if len(g) >= 3]
        # no group of 3: the cheapest of all of them (reviewer, 2026-12-18: a single 300c listing missing another stat set
        # "at least 300c" next to 1c / 2c ones)
        # two groups starting at the same price: the one whose listings at that price are least like "better than mine", not the one the
        # site happened to send first (Soul Desire, 2026-12-26: 10c or 45c from the same jewels, by the order of two 40c ones)
        top = lambda g: max(l["ratio"] for l in g if l["chaos"] == g[0]["chaos"])
        lows = max(cand, key=lambda g: (g[0]["chaos"], -top(g), -statistics.median(l["worse"] for l in g))) if cand else sorted(weak, key=lambda l: l["chaos"])[:3]
        if cand:
            # ...the dearer group only when what it lacks matters clearly LESS than what the cheaper groups lack (Corpse Urge).
            # Lacking stats about as important as each other (within SAME_LACK of my item's worth), the gap in price comes from
            # their OTHER mods, not mine: the cheaper group is the floor (Hollow Barb, 2026-12-20: jewels without its kill-damage
            # from 10c, without its dagger cold from 100c - both ~28% of mine - said "at least 100c")
            wv = lambda g: statistics.median(l["worse"] for l in g)
            same = [g for g in cand if g[0]["chaos"] < lows[0]["chaos"] and wv(g) >= wv(lows) - SAME_LACK]
            # ...but not when mine is at least as good overall as the dearer one that would set it: then the gap is not from its other
            # mods, and mine is worth more than it (Corpse Urge, 2026-12-25: 10c from boots without its ailment avoidance, while ones
            # with it that lack only the life regen start at 70c)
            # (one of them at that price is enough: Dread Circle, 2026-12-26, went from 2c to 25c over a second 20c ring 1% under mine)
            if same and max(l["ratio"] for l in lows if l["chaos"] == lows[0]["chaos"]) > 1:
                lows = min(same, key=lambda g: g[0]["chaos"])
            # ...and never a dearer group when one lacking clearly LESS of mine is cheaper: that one is closer to mine (Behemoth Idol,
            # 2026-12-25: "at least 1.25 div" from amulets without its crit chance, while ones lacking only its evasion start at 25c)
            nearer = [g for g in cand if g[0]["chaos"] < lows[0]["chaos"] and wv(g) < wv(lows) - LESS_LACK]
            if nearer:
                # the group lacking the least; of those about as close, the cheapest (Behemoth Idol: without its armour 10c, without its
                # evasion 25c, both lack the same share; Foe Spell: without its strength 2c, not the 1c ones without its lightning)
                least = min(wv(g) for g in nearer)
                lows = min((g for g in nearer if wv(g) <= least + LESS_LACK), key=lambda g: g[0]["chaos"])
        if cheapest:   # the extra "most important stat alone" search ran (see FLOOR_CHECK): the cheapest of all of them
            lows = sorted(weak, key=lambda l: l["chaos"])[:3]
        better = sorted([l for l in full if l["worse"] <= CLOSE], key=lambda l: l["chaos"])
        floor = lows[0]["chaos"]
        if better and better[0]["chaos"] <= floor:
            # a clearly better item listed for LESS than the weaker ones: mine is worth at most that - "at least 50c" next to
            # "a better one for 20c" contradicted itself (eleventh review, 2026-12-11)
            return {"price": better[0]["chaos"], "used": [better[0]], "near": lows, "roof": better[0]}
        cheap = min(weak, key=lambda l: l["chaos"])   # (the box shows it: mine may be bought for the other stat)
        return {"price": floor, "used": lows, "near": lows, "roof": None, "floor": True, "hi": better[0] if better else None,
                "cheap": cheap if cheap["chaos"] < floor else None}
    pool = full or pool
    est = lambda l: l["chaos"] / min(2.0, max(0.5, l["ratio"]))
    ok = [l for l in pool if 0.5 <= l["ratio"] <= 2] or pool
    near = sorted(ok, key=lambda l: (l["worse"] + l["better"], l["chaos"]))[:NEAREST]
    used = sorted(near, key=est)[:3]
    price, roof = statistics.median(est(l) for l in used), None
    # "better than mine overall" = more in total AND not clearly worse anywhere: one 40% worse and 45% better is a DIFFERENT item,
    # not a better one, and must not cap my price (review, 2026-12-10: most judged prices ended at 1c that way)
    better = [l for l in pool if l["ratio"] >= 1 and l["worse"] <= CLOSE and not l.get("lacks_top")]
    if better:
        b = min(better, key=est)
        if est(b) <= price:
            price, roof, used = est(b), b, [b]
    return {"price": price, "used": used, "near": near, "roof": roof}


def fill_rows(rows, more, price, floor=False):
    """The box's rows for a rare: one per price, plus listings that were read from `more` where the prices jump - it went from 5c straight
    to 70c while 9c, 20c, 30c, 50c and 60c had been read (Glyph Branch, Armageddon Barb: your reports 2026-12-25). First the next price
    above mine, then the middle of the biggest jump, again and again. floor: also the next prices up past the last row."""
    rows, have = list(rows), {l["chaos"] for l in rows}
    if not rows:
        return rows
    free = {}
    for l in sorted(more, key=lambda l: (l["chaos"], l["worse"] - l["better"])):
        if l["chaos"] > price and l["chaos"] not in have:
            free.setdefault(l["chaos"], l)
    def add(c):
        l = free.pop(c)
        r = 1 - l["worse"] + l["better"]
        if not l.get("note"):
            l["note"] = ("worse than yours" if r < 1 else "without one of your stats") if l.get("lacks_top") else \
                "better: about %d%% better than yours" % round((r - 1) * 100) if r >= 1 + BETTER_MIN else \
                "worse than yours" if r < 1 - BETTER_MIN else "about the same as yours"
        rows.append(l)
        have.add(c)
    above = [c for c in free if c < max(have)]
    if above and len(have) < FLOOR_ROWS and not any(price < c < min(above) for c in have):
        add(min(above))
    while len(have) < FLOOR_ROWS + 2:
        at = sorted(have)
        gaps = [(b / max(a, 1), a, b) for a, b in zip(at, at[1:]) if any(a < c < b for c in free)]
        if not gaps or (len(have) >= FLOOR_ROWS and max(gaps)[0] <= JUMP):
            break
        _, a, b = max(gaps)
        mid = math.sqrt(max(a, 1) * b)
        add(min((c for c in free if a < c < b), key=lambda c: abs(math.log(c / mid))))
    while floor and len(have) < FLOOR_ROWS and free:
        add(min(free))
    return sorted(rows, key=lambda l: l["chaos"])


def step_over(c, rate):
    """The next price step above c, in the steps base.tidy uses: 1c up to 10c, 5c up to a divine, then quarter and half divines."""
    if c < 10:
        return math.floor(c + 1e-9) + 1
    if c < rate:
        return min(rate, (math.floor(c / 5 + 1e-9) + 1) * 5)
    n = 4 if c / rate < 5 - 1e-9 else 2
    return (math.floor(c / rate * n + 1e-9) + 1) / n * rate


SEARCH_TTL = 300   # an identical search within 5 minutes is answered from memory (as Awakened PoE Trade does): checking the
_searches = {}     # same item again, or the craft advisor after a price check, costs no trade searches (log: 2-4 checks in a row)


def run(q, league, me, rate, fetch=10, enough=None):
    """One search + fetch of the cheapest. -> (total, [listing], search id). Remembered for SEARCH_TTL seconds."""
    key = hashlib.sha1(json.dumps([q, league, sorted(me), fetch, enough], sort_keys=True).encode()).hexdigest()   # (the file holds no account name)
    _searches_load()
    hit = _searches.get(key)
    if hit and time.time() - hit[0] < SEARCH_TTL:
        return copy.deepcopy(tuple(hit[1]))   # a copy: pricing marks and removes things on the listings
    out = _run(q, league, me, rate, fetch, enough)
    _searches[key] = (time.time(), copy.deepcopy(out))
    for k in [k for k, v in _searches.items() if time.time() - v[0] >= SEARCH_TTL]:
        del _searches[k]
    _searches_save()
    return out


# the search memory is kept in a file too: the craft advisor (Ctrl+F) runs in its own process and priced the item again with
# fresh searches - Ctrl+D then Ctrl+F cost the price searches twice (twelfth review, 2026-12-11)
SEARCH_CACHE_PATH = os.path.join(os.path.dirname(base.RL_PATH), "engine_search_cache.json")


def _searches_load():
    try:
        with open(SEARCH_CACHE_PATH, encoding="utf-8") as f:
            for k, (t, v) in json.load(f).items():
                if time.time() - t < SEARCH_TTL and k not in _searches:
                    _searches[k] = (t, v)
    except Exception:
        pass   # no file yet / unreadable: memory only


def _searches_save():
    try:
        tmp = "%s.%d.tmp" % (SEARCH_CACHE_PATH, os.getpid())
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({k: [t, list(v)] for k, (t, v) in _searches.items() if time.time() - t < SEARCH_TTL}, f)
        base.swap_in(tmp, SEARCH_CACHE_PATH)
    except Exception:
        pass


def _run(q, league, me, rate, fetch=10, enough=None):
    res = base.call("POST", "/api/trade/search/" + urllib.parse.quote(league), {"query": q, "sort": {"price": "asc"}})
    out, now = [], datetime.now(timezone.utc)
    ids = (res.get("result") or [])[:fetch] if isinstance(res, dict) else None
    if ids is None or (ids and not res.get("id")):
        raise RuntimeError("The trade site sent no usable answer (maintenance?) - try again in a few minutes")
    paths = ["/api/trade/fetch/%s?query=%s" % (",".join(ids[i:i + 10]), res["id"]) for i in range(0, len(ids), 10)]
    pages = base.call_all(paths) if len(paths) > 1 and not enough else None   # every page is needed: ask for them together
    for i, path in enumerate(paths):
        if enough and len(out) >= enough:
            break  # the first 10 were all usable: the next 10 (dearer ones) are not needed - fetches are limited to 50 per 300 s
        for r in (pages[i] if pages else base.call("GET", path)).get("result") or []:
            if not r:
                continue   # taken down since the search
            lst = r.get("listing") or {}
            who = ((lst.get("account") or {}).get("name") or "").lower()
            if not lst.get("price") or not lst["price"].get("amount") or who in me or who.split("#")[0] in me:   # (also when "Name#1234" was typed as "Name")
                continue
            c = base.to_chaos(lst["price"], rate)
            if c is None:
                continue
            out.append({"id": r.get("id"), "text": "%g %s" % (lst["price"]["amount"], lst["price"]["currency"]), "chaos": c,
                        "age_days": (now - datetime.fromisoformat(lst["indexed"].replace("Z", "+00:00"))).days if lst.get("indexed") else 0,
                        "instant": "fee" in lst, "item": listing_item(r.get("item") or {}),
                        "seller": who})
    out.sort(key=lambda l: l["chaos"])
    return res.get("total", 0), out, res.get("id", "")


# ------------------------------------------------------------------------------------------------------------- 3. price
DISAGREE = 3   # the ceiling under a third of the typical price: the two methods disagree, so the price is Low confidence

# ---- craft advisor (Ctrl+F), rewritten 2026-12-21. The old one searched for listings carrying the BENCH version of a mod: almost
# nobody lists those (28 checks logged, 3 found enough to judge). Now my item is priced again as if the craft were on it, by the same
# pricing as Ctrl+D, so any item with those stats counts and both prices are measured the same way.
_1M = {"Claws", "Daggers", "Rune Daggers", "One Hand Swords", "Thrusting One Hand Swords", "One Hand Axes", "One Hand Maces", "Sceptres"}
_2M = {"Staves", "Warstaves", "Two Hand Swords", "Two Hand Axes", "Two Hand Maces"}
_1R, _2R = {"Wands"}, {"Bows"}
_1H, _2H = _1M | _1R, _2M | _2R
_WPN = _1H | _2H
_JEWEL = {"Rings", "Amulets"}
_ARM = {"Helmets", "Gloves", "Boots", "Body Armours", "Shields"}
# the best bench craft of each kind: (family, box label, prefix / suffix, mod text with its roll range, item types, cost, who wants it).
# Values and costs: poedb.tw/us/Crafting_Bench, read 2026-12-21; sides and rolls checked against items in the price log. One per
# family is tested: fire + cold res and cold + lightning res are the same "total elemental res" to a buyer. There is no plain chaos
# resistance craft. Who: "attack" / "spell" / "minion" = only on such an item; "dot" = only with a damage over time mod on it.
BENCH = [
    ("life", "Life", "prefix", "+({71-85}) to maximum Life", {"Body Armours"}, (4, "chaos"), None),
    ("life", "Life", "prefix", "+({56-70}) to maximum Life", _ARM - {"Body Armours"}, (4, "alch"), None),
    ("life", "Life", "prefix", "+({41-55}) to maximum Life", _JEWEL | {"Belts", "Quivers"}, (2, "alch"), None),
    ("ele res", "All ele res", "suffix", "+({9-12})% to all Elemental Resistances", _JEWEL, (1, "chaos"), None),
    ("ele res", "Fire + cold res", "suffix", "+({17-20})% to Fire and Cold Resistances", _ARM | {"Belts", "Quivers"}, (3, "chaos"), None),
    ("ele res", "Cold + lightning res", "suffix", "+({17-20})% to Cold and Lightning Resistances", _ARM | {"Belts", "Quivers"}, (3, "chaos"), None),
    ("ele res", "Fire res", "suffix", "+({21-28})% to Fire Resistance", _JEWEL, (1, "alch"), None),
    ("ele res", "Cold res", "suffix", "+({21-28})% to Cold Resistance", _JEWEL, (1, "alch"), None),
    ("chaos res", "Fire + chaos res", "suffix", "+({13-15})% to Fire and Chaos Resistances", _ARM | _JEWEL | {"Belts", "Quivers"}, (3, "chaos"), None),
    ("chaos res", "Cold + chaos res", "suffix", "+({13-15})% to Cold and Chaos Resistances", _ARM | _JEWEL | {"Belts", "Quivers"}, (3, "chaos"), None),
    ("speed", "Movement speed", "prefix", "({20-24})% increased Movement Speed", {"Boots"}, (4, "chaos"), None),
    ("suppress", "Spell suppression", "suffix", "+({5-6})% chance to Suppress Spell Damage", {"Helmets", "Gloves", "Boots"}, (4, "chaos"), None),
    ("suppress", "Spell suppression", "suffix", "+({8-10})% chance to Suppress Spell Damage", {"Body Armours", "Shields"}, (4, "chaos"), None),
    ("es", "Energy shield", "prefix", "+({56-69}) to maximum Energy Shield", {"Body Armours", "Shields"}, (2, "chaos"), "es"),
    ("es", "Energy shield", "prefix", "+({35-45}) to maximum Energy Shield", {"Helmets"}, (1, "alch"), "es"),
    ("es", "Energy shield", "prefix", "+({26-30}) to maximum Energy Shield", _JEWEL, (2, "chaos"), "es"),
    ("attack speed", "Attack speed", "suffix", "({7-12})% increased Attack Speed", {"Gloves", "Quivers", "Shields"}, (2, "chaos"), "attack"),
    ("attack speed", "Attack speed", "suffix", "({16-20})% increased Attack Speed", _1M | _2M, (4, "exalted"), "attack"),
    ("attack speed", "Attack speed", "suffix", "({11-13})% increased Attack Speed", _1R | _2R, (4, "exalted"), "attack"),
    ("cast speed", "Cast speed", "suffix", "({27-32})% increased Cast Speed", {"Staves"}, (4, "exalted"), "spell"),
    ("cast speed", "Cast speed", "suffix", "({18-21})% increased Cast Speed", {"Wands", "Sceptres", "Daggers", "Rune Daggers"}, (4, "exalted"), "spell"),
    ("cast speed", "Cast speed", "suffix", "({6-9})% increased Cast Speed", {"Shields", "Amulets"}, (6, "alt"), "spell"),
    ("phys %", "% physical damage", "prefix", "({100-129})% increased Physical Damage", _WPN, (4, "exalted"), "attack"),
    ("flat phys", "Flat physical damage", "prefix", "Adds ({13-17}) to ({26-30}) Physical Damage", _1H, (4, "chaos"), "attack"),
    ("flat phys", "Flat physical damage", "prefix", "Adds ({18-24}) to ({36-42}) Physical Damage", _2H, (4, "chaos"), "attack"),
    ("flat ele", "Flat lightning damage", "prefix", "Adds ({6-8}) to ({100-113}) Lightning Damage", _1H, (4, "chaos"), "attack"),
    ("flat ele", "Flat lightning damage", "prefix", "Adds ({10-14}) to ({162-197}) Lightning Damage", _2H, (4, "chaos"), "attack"),
    ("flat ele", "Flat fire damage", "prefix", "Adds ({35-41}) to ({63-73}) Fire Damage", _1H, (4, "chaos"), "attack"),
    ("flat ele", "Flat fire damage", "prefix", "Adds ({60-72}) to ({110-128}) Fire Damage", _2H, (4, "chaos"), "attack"),
    ("flat ele", "Flat lightning damage", "prefix", "Adds ({1-5}) to ({41-48}) Lightning Damage to Attacks", _JEWEL, (2, "alch"), "attack"),
    ("flat ele", "Flat lightning damage", "prefix", "Adds ({3-6}) to ({52-70}) Lightning Damage to Attacks", {"Quivers"}, (2, "alch"), "attack"),
    ("flat ele", "Flat fire damage", "prefix", "Adds ({12-17}) to ({26-30}) Fire Damage to Attacks", _JEWEL, (2, "alch"), "attack"),
    ("flat ele", "Flat fire damage", "prefix", "Adds ({19-23}) to ({37-42}) Fire Damage to Attacks", {"Quivers"}, (2, "alch"), "attack"),
    ("ele attack", "% ele damage with attacks", "prefix", "({24-32})% increased Elemental Damage with Attack Skills", _WPN | {"Quivers", "Belts"}, (4, "alch"), "attack"),
    ("spell damage", "Spell damage", "prefix", "({96-115})% increased Spell Damage", {"Staves"}, (4, "exalted"), "spell"),
    ("spell damage", "Spell damage", "prefix", "({55-66})% increased Spell Damage", {"Wands", "Sceptres", "Daggers", "Rune Daggers"}, (4, "exalted"), "spell"),
    ("crit", "Crit chance", "suffix", "({25-27})% increased Critical Strike Chance", _WPN, (4, "chaos"), "attack"),
    ("crit", "Crit chance", "suffix", "({22-27})% increased Global Critical Strike Chance", {"Amulets", "Quivers"}, (1, "chaos"), "attack"),
    ("crit", "Spell crit chance", "suffix", "({90-120})% increased Spell Critical Strike Chance", {"Staves"}, (3, "chaos"), "spell"),
    ("crit", "Spell crit chance", "suffix", "({60-69})% increased Spell Critical Strike Chance", {"Wands", "Sceptres", "Daggers", "Rune Daggers"}, (3, "chaos"), "spell"),
    ("crit multi", "Crit multiplier", "suffix", "+({25-28})% to Global Critical Strike Multiplier", _WPN, (4, "chaos"), None),
    ("minion", "Minion damage", "prefix", "Minions deal ({67-81})% increased Damage", _2H, (4, "chaos"), "minion"),
    ("minion", "Minion damage", "prefix", "Minions deal ({45-54})% increased Damage", _1H, (4, "chaos"), "minion"),
] + [("dot " + d, d + " DoT multiplier", "suffix", "+({%s})%% to %s Damage over Time Multiplier" % (r, d), cl, (4, "chaos"), "dot")
     for d in ("Chaos", "Physical", "Cold", "Fire") for r, cl in (("31-35", _2M), ("18-20", _1H | _2R))]
SIX_LINK = {"fusing": 1500, "jewellers": 350}   # the bench's sure 6 links; the jeweller's only when it has fewer than 6 sockets
MAX_CRAFT_SEARCHES = 5   # per Ctrl+F, on top of the price's own (your ~8 searches / 5 min)


def bench_mods(text, group):
    """A BENCH mod text as rolled mods (each roll in the middle of its range), in parse_mods' form."""
    def mid(m):
        lo, hi = (int(x) for x in m.group(1).split("-"))
        return "%d(%d-%d)" % ((lo + hi) // 2, lo, hi)
    out = parse_mods('{ Master Crafted Suffix Modifier "of Craft" }\n' + re.sub(r"\(\{(\d+-\d+)\}\)", mid, text))
    return [dict(m, group=group) for m in out]


def with_craft(it, mods, text):
    """(item, mods) as they would be with this bench craft on: the mod added, and the weapon's DPS / the piece's energy shield raised."""
    it = dict(it, weapon=dict(it["weapon"]) if it.get("weapon") else None, defences=dict(it.get("defences") or {}))
    new = bench_mods(text, max([m["group"] for m in mods] or [0]) + 1)
    own = lambda key: sum(m["value"] or 0 for m in mods if m["kind"] in ("explicit", "crafted") and m["key"].lower() == key)
    for m in new:
        k, v, w = m["key"].lower(), m["value"], it["weapon"]
        if w and it["class"] in WEAPON_CLASSES:
            if k == "adds # to # physical damage":
                w["pdps"] += v * (1 + own("#% increased physical damage") / 100) * 1.2 * w["aps"]   # x 1.2: see at_20_quality
            elif re.match(r"^adds # to # (fire|cold|lightning) damage$", k):
                w["edps"] += v * w["aps"]
            elif k == "#% increased physical damage":
                inc = own(k)
                w["pdps"] *= (100 + inc + v) / (100 + inc)
            elif k == "#% increased attack speed":
                inc = own(k)
                f = (100 + inc + v) / (100 + inc)
                w.update(pdps=w["pdps"] * f, edps=w["edps"] * f, aps=w["aps"] * f)
        elif it["class"] in ARMOUR and k == "+# to maximum energy shield":
            inc = sum(m["value"] or 0 for m in mods if m["kind"] in ("explicit", "crafted") and "increased" in m["key"] and "energy shield" in m["key"].lower()
                      and base.LOCAL_DEF.match(m["key"].lower()))
            it["defences"]["es"] = int(round(it["defences"].get("es", 0) + v * (1 + inc / 100) * 1.2))
    return it, mods + new


def same_key(a, b):
    """Is this the same key stat (whatever its value)?"""
    if a["kind"] != b["kind"]:
        return False
    return a.get("name") == b.get("name") if a["kind"] == "total" else a.get("weapon") == b.get("weapon") if a["kind"] == "weapon" else \
        a["kind"] == "defence" or a.get("ids") == b.get("ids")


def raised_keys(before, after):
    """The key stats of `after` that `before` doesn't have, or has less of: what the craft adds."""
    old = lambda k: next((o for o in before if same_key(o, k)), None)
    return [k for k in after if k["kind"] != "defence_floor" and (old(k) is None or (k["value"] or 0) > (old(k)["value"] or 0) + 1e-6)]


def craft_blocked(it, mods, family):
    """Does a rolled mod keep this bench craft off the item? The game allows one mod of a group, whatever its wording (review,
    2026-12-25, from the game's data: "Spell damage" was offered on a staff with 144% increased Lightning Damage)."""
    if it["class"] in WEAPON_CLASSES:
        rule = {"spell damage": r"#% increased (spell|elemental|fire|cold|lightning|chaos) damage$|minions deal #% increased damage$",
                "minion": r"#% increased (spell|elemental|fire|cold|lightning|chaos) damage$|minions deal #% increased damage$",
                "phys %": r"socketed gems are supported by level # melee physical damage"}.get(family)
        if family.startswith("dot "):
            rule = r"\+#% to (chaos|physical|cold|fire|lightning) damage over time multiplier$"
    else:
        rule = {"crit": r"#% increased critical strike chance with bows$" if it["class"] == "Quivers" else None,
                "es": r"\+# to (armour|evasion rating|maximum energy shield)$" if it["class"] in ARMOUR else None}.get(family)
    if not rule:
        return False
    lines = defaultdict(int)
    for m in mods:
        lines[m["group"]] += 1
    # a hybrid mod (spell damage + mana, energy shield + life) and an "increased Lightning Damage" suffix are other groups: allowed
    return any(m["kind"] == "explicit" and re.match(rule, m["key"].lower()) and (family == "phys %" or lines[m["group"]] == 1)
               and (family not in ("spell damage", "minion", "es") or m.get("affix") == "prefix") for m in mods)


def craft_options(it, mods, role):
    """The bench crafts that fit this item (a free prefix / suffix, not a mod it has, useful to its buyer), the one adding the most
    first: [(BENCH entry, how much better the item gets)]."""
    free = {"prefix": 3 - it["prefixes"], "suffix": 3 - it["suffixes"]}
    text = " ".join(m["key"].lower() for m in mods)
    groups = defaultdict(set)   # a mod blocks its own kind only: "+life" next to a "% armour, + life" hybrid is allowed
    for m in mods:
        if m["kind"] in ("explicit", "crafted"):
            groups[m["group"]].add(m["key"].lower())
    have = [frozenset(g) for g in groups.values()]
    weapon = it["class"] in WEAPON_CLASSES
    before, mine = key_stats(dict(it), mods, role)[0], stat_vector(dict(it), mods, role)
    out, seen = [], set()
    for b in BENCH:
        family, _, side, mod, classes, _, who = b
        if family in seen or it["class"] not in classes or free[side] <= 0 or craft_blocked(it, mods, family):
            continue
        if who in ("attack", "spell", "minion") and role != who and not (weapon and role is None and who != "minion"):
            continue   # jewellery / armour: only when its own mods say so; a weapon that could be either gets both
        if who == "es" and not ((it.get("defences") or {}).get("es") or "energy shield" in text):
            continue
        if who == "dot" and not (("damage over time" in text or "damaging ailments" in text) and family[4:].lower() + " damage" in text):
            continue   # the type of damage the item is already about, not all four
        if frozenset(m["key"].lower() for m in bench_mods(mod, 0)) in have:
            continue
        it2, mods2 = with_craft(it, mods, mod)
        if not raised_keys(before, key_stats(it2, mods2, role)[0]):
            continue   # not a stat the search would ask for: it can't raise the price
        gain = closeness(mine, stat_vector(it2, mods2, role))[1]
        if gain > 0:
            seen.add(family)
            out.append((b, gain))
    return sorted(out, key=lambda x: -x[1])


def craft_cost(cost, league, rate):
    """{currency: amount} in chaos, or None when a price is missing (poe.ninja down)."""
    rates = dict(currency_chaos(league), divine=rate)
    return round(sum(n * rates[c] for c, n in cost.items()), 1) if all(c in rates for c in cost) else None


def _advise(out, league, rate, me="", budget=MAX_CRAFT_SEARCHES, should_stop=None):
    """What a 6-link and each fitting bench craft would add to this item's price, after what the bench charges."""
    ctx, base_price = out.get("_ctx") or {}, out.get("suggested_chaos")
    adv = {"base": base_price, "crafts": [], "links": None, "notes": [], "searches": 0, "untested": 0}
    if not ctx or base_price is None:
        return adv
    it, mods, role = ctx["it"], ctx["mods"], ctx["role"]
    if out.get("at_least"):
        adv["notes"].append("the item's own price is only a minimum, so the real gain may be smaller")

    def price(**k):
        left = budget - adv["searches"]
        if left <= 0 or (should_stop and should_stop()):
            return None
        o = _check(out["_text"], league, rate, me, limit=min(2, left), **k)
        adv["searches"] += len(o["searches"])
        p = o.get("suggested_chaos") if o.get("_sure") else None   # only from listings as good as (or close to) the crafted item
        if p is not None and out.get("_plain"):
            # my own price was changed by a second look (jewel_check, reservation_check...) that a craft's price doesn't get: the gain is
            # measured from the price before it (review, 2026-12-25: an amulet at 6c "sold for 100c with Life", and for 100c without it)
            p = max(base_price, base_price + p - out["_plain"])
        return {"price": p, "n": o.get("_n", 0) if p is not None else 0, "total": o["total"], "link": o["link"]}

    fixed = it.get("corrupted") or it.get("mirrored")
    if it["class"] in base.LINK_CLASSES and it.get("links", 0) < 6 and not fixed:
        cost = craft_cost({c: n for c, n in SIX_LINK.items() if c == "fusing" or it.get("sockets", 0) < 6}, league, rate)
        r = price(six=True)
        if r:
            adv["links"] = dict(r, **{"from": it.get("links", 0), "cost": cost,
                                      "net": r["price"] - base_price - cost if r["price"] is not None and cost is not None else None})
    if it["rarity"] != "Rare":
        return adv
    if fixed:
        adv["notes"].append("%s item: it can't be crafted" % ("corrupted" if it.get("corrupted") else "mirrored"))
    elif not base.craft_group(it["class"]):
        pass
    elif not it.get("headers"):
        adv["notes"].append("open affixes unknown (copy with Ctrl+Alt+C)")
    elif it.get("crafted_n"):
        # one bench craft per item, unless "Can have up to 3 Crafted Modifiers" is on it (a suffix, 2 divine)
        adv["notes"].append("it already has a bench craft: a new one would replace it")
    elif it["prefixes"] >= 3 and it["suffixes"] >= 3:
        adv["notes"].append("no free prefix or suffix")
    else:
        todo = craft_options(it, mods, role)
        if not todo:
            adv["notes"].append("no bench craft that fits would raise its price")
        for i, (b, _) in enumerate(todo):
            r = price(craft=b[3])
            if r is None:
                adv["untested"] = len(todo) - i
                break
            cost = craft_cost({b[5][1]: b[5][0]}, league, rate)
            adv["crafts"].append(dict(r, label=b[1], side=b[2], cost=cost, cost_text="%d %s" % b[5],
                                      net=r["price"] - base_price - cost if r["price"] is not None and cost is not None else None))
        adv["crafts"].sort(key=lambda c: (c["net"] is None, -(c["net"] or 0)))
    return adv


JEWEL_CHECK = 5   # chaos: a jewel priced this high from every stat is checked against its main stats alone


def jewel_check(out, main, rate):
    """A jewel priced from the few with ALL its stats, small ones too (they ask what they like: Pandemonium Hope, 2026-12-24, 30c from
    10 jewels with the same strength and dexterity, while its one real stat starts at 1c). main = the same check with only the stats
    that matter searched: when that is much cheaper, a buyer takes one of those, so that is the price."""
    a, b = out.get("suggested_chaos"), main.get("suggested_chaos")
    if not a or not b or b * 1.5 > a:
        return out
    main["notes"] = "; ".join(x for x in ("%s with every one of your stats ask %s, but ones with the same main stats start at %s" % (
        "jewels" if "Jewel" in (out.get("base") or "") else "items", fmt(a, rate), fmt(b, rate)), main.get("notes")) if x)
    main["searches"] = list(out.get("searches") or []) + [("main stats only, " + s[0],) + tuple(s[1:]) for s in main.get("searches") or []]
    return main


def _check(text, league, rate, me="", craft=None, six=False, limit=None, main_only=False):
    """Price an item. For craft advice: craft = a BENCH mod text to price it with, six = as a 6-link, limit = at most this many searches."""
    # the game marks a line that is picked from a list: "+3 to Level of all Shield of Light(...) Gems". The site's text has no "(...)",
    # so the gem that decides a Replica Dragonfang's Flight was never searched (review, 2026-12-25)
    text = re.sub(r"\((?:\.\.\.|\u2026)\)", "", text)
    if re.search(r"^Rarity:\s*Gem\s*$", text, re.M):
        return dict(base.gem_check(text, league, rate), _text=text)
    if re.search(r"^Rarity:\s*(Divination Card|Currency)\s*$", text, re.M) or re.search(r"^Item Class:\s*(Divination Cards|Stackable Currency|Map Fragments)", text, re.M):
        return exchange_price(text, league, rate)
    if re.search(r"^Item Class:\s*Viscera\s*$", text, re.M):
        return viscera_check(text, league, rate, me)
    kind = re.match(r"\s*Item Class: *(Maps|Contracts|Blueprints|Expedition Logbooks?|Misc Map Items)\s*$", text.split("\n")[0])
    if kind and not re.search(r"^Rarity:\s*Unique\s*$", text, re.M):
        # what they are bought for (faction, wings, tier, a citadel) isn't searched: they were priced by their monster mods
        raise ValueError("%s are not supported: check this one on the trade site." % kind.group(1))
    if re.search(r"^Unidentified\s*$", text, re.M):
        raise ValueError("This item is unidentified. Identify it first, then check it again.")
    load_stats()
    it = base.parse_item(text)          # name, base, class, defences (at 20% quality), weapon DPS, links, corruption
    base.at_20_quality(it)
    it["main_only"] = main_only
    mods = parse_mods(text)
    role = build_type(it, mods)
    if six:
        it["links"] = it["sockets"] = 6
    it["foulborn_mods"] = {base.mod_text(m["line"]) for m in mods if m.get("foulborn")}   # for poe.ninja's price of this version
    # (every line of the text: a plain copy's lines without a number are not in `mods`)
    it["mod_lines"] = [l.strip() for l in text.replace("\u200b", "").splitlines() if l.strip() and not l.startswith(("{", "(", "--"))]
    version_rest(it, mods, league)
    keys, ignored, dead = key_stats(it, mods, role)
    crafted_key, it0, mods0 = None, it, mods
    if craft:
        before = keys
        it, mods = with_craft(it, mods, craft)
        keys, ignored, dead = key_stats(it, mods, role)
        # when a search may miss one stat, it is never the crafted one: that would price the item as it is now
        crafted_key = next((k for k in raised_keys(before, keys) if k["kind"] in ("mod", "total")), None)
    full = lambda: limit is not None and len(found) >= limit
    mine = {a.strip().lower() for a in me.split(",") if a.strip()}
    unique = it["rarity"] == "Unique"
    # ---- RARES (eighth review, 2026-12-11): searched the way Awakened PoE Trade ticks stats - every stat that matters (up to
    # RARE_KEYS) at least ~85% of mine, no maximum. What it finds is about as good as mine or better, so it is also the "ceiling".
    # Too few: ONE search for "any K-1 of the K stats" (every way of missing one stat at once - the old steps guessed which stat
    # to drop, and often dropped the one that mattered: Cataclysm Road's T1 regen, Torment Nock's two stats at once), then
    # "any K-2". Every listing fetched is then compared with mine stat by stat as before. 1-3 searches instead of 2-5.
    new_flow = it["rarity"] == "Rare"
    if new_flow:
        found, trail, partial, deep = [], [], {}, None   # deep: which search is the extra one with a second stat required
        mod_keys = [k for k in keys if k["kind"] in ("mod", "total") and not k.get("fractured") and not k.get("must")]
        n_real = len([k for k in keys if k["kind"] != "defence_floor" and not k.get("must")])
        hard = any((k["kind"] in ("weapon", "defence") and not k.get("soft")) or k.get("fractured") or k["kind"] == "enchant" for k in keys)

        def go(q, label, enough=None):
            total, listings, sid = run(q, league, mine, rate, fetch=20, enough=enough)
            trail.append("%s: %d" % (label, total))
            found.append((total, listings, sid, 1.0, keys, q))
            # my own listing is in the site's count but isn't one to compare with (Sorrow Band, 2026-12-25: 5 "like mine", one of them
            # mine and the rest 100c+, so the 146 lacking one stat from 15c were never looked at)
            return min(total, len(listings)) if total <= MIN_LIKE + 1 else total

        got = go(build(it, keys, "min"), "%d key stats, each at least ~85%% of yours" % n_real)
        ceiling = list(found[0][1])   # all about as good as mine or better: they cap the price (when not worse elsewhere)
        k_mods = len(mod_keys)
        for need in (k_mods - 1, k_mods - 2):
            # never fewer than 2 stats without DPS / defences / a fractured mod / an enchant to anchor it - except a 2-stat ring /
            # belt / jewel, which gets "either one" (review, 2026-12-11: it had no fallback at all, and no price when A found 0)
            if full() or got >= MIN_LIKE or need < (1 if (hard or k_mods == 2) else 2) or (need == k_mods - 2 and k_mods < 3):
                break
            q = build(it, keys, "min", need=need, also=crafted_key)
            partial[id(q)] = need
            got = go(q, "any %d of the %d key stats%s" % (need, k_mods, " (always with %s)" % mod_keys[0]["label"] if need >= 2 else ""), enough=10)
        # few found, and every one of them FAR better than mine (Pain Paw, 2026-12-17: gloves with both flat fire mods - 7 listed,
        # 70c-970c, each 60-90% better; priced 50c, a third under the cheapest, while gloves like it without the minor flat fire
        # sell for a few chaos): nothing near mine to compare with, so also look at "any K-1" (one extra search, only then)
        if not full() and len(found) == 1 and k_mods >= 3 and 0 < got <= FEW_FAR and all_far_better(it, mods, role, found[0][1]):
            q = build(it, keys, "min", need=k_mods - 1, also=crafted_key)
            partial[id(q)] = k_mods - 1
            go(q, "any %d of the %d key stats (all found were far better than yours)" % (k_mods - 1, k_mods), enough=10)
        # "any K-1" found plenty, but every one fetched (the cheapest) lacks the SAME important stat of mine: they are the weaker
        # group, and the ones missing something else never got fetched (Corpse Urge, 2026-12-18: 972 boots, the 10 cheapest all
        # without the Shaper ailment avoidance at 1c; with it, missing the regen, from 10c). One more search with that stat required.
        if not full() and len(found) >= 2 and partial.get(id(found[-1][5])) == k_mods - 1 and found[-1][0] > len(found[-1][1]) and k_mods >= 3:
            try:
                mv = stat_vector(it, mods, role)
                miss = []
                for l in found[-1][1]:
                    li = l.get("item")
                    if li:
                        miss.append(missing_top(mv, listing_vector(it, li, role, mv)))
                miss = [y for y in miss if y is not None]   # (one that lacks nothing, a better item, says nothing about the cheap ones)
                x, many = collections.Counter(miss).most_common(1)[0] if miss else (None, 0)
                if len(miss) - many > (2 if many >= 5 else 0):   # one or two odd ones may lack something else: a single cheap pair of
                    x = None                                     # boots took Corpse Urge from 75c to 15c (review, 2026-12-25)
                req = next((k for k in mod_keys[1:] if x and ((k["kind"] == "total" and x == ("total", k.get("name")))
                            or (k["kind"] == "mod" and x == ("mod", k["ids"][0].split("stat_")[-1])))), None)
            except Exception:
                req = None
            if req is not None:
                deep = len(found)
                q = build(it, keys, "min", need=k_mods - 1, also=req)
                partial[id(q)] = k_mods - 1
                go(q, "any %d of the %d key stats (always with %s and %s)" % (k_mods - 1, k_mods, mod_keys[0]["label"], req["label"]), enough=10)
        frac_keys = [k for k in keys if k.get("fractured")]
        if not full() and not any(f[1] for f in found) and frac_keys:
            # still nothing for a fractured item: the same fractured mod (+ DPS / defences) is what a crafter compares
            base_keys = [k for k in keys if k.get("fractured") or k["kind"] in ("weapon", "defence")]
            q = build(it, base_keys, "min")
            total, listings, sid = run(q, league, mine, rate, fetch=20)
            trail.append("only the fractured mod%s: %d" % (" + DPS / defences" if len(base_keys) > len(frac_keys) else "", total))
            found.append((total, listings, sid, 1.0, base_keys, q))
        if not full() and not any(f[1] for f in found) and not frac_keys and mod_keys and not craft and not main_only and limit is None:
            # nothing at all, so "price this one manually" (Dusk Mitts, Vortex Call, Doom Crown, 2026-12-26): first my best stat alone, then
            # all but one of my stats, whichever. What they find lacks something of mine, so it only says "at least"
            tries = [(build(it, [k for k in keys if k is mod_keys[0] or k["kind"] == "enchant" or k.get("must")], "min"), "only %s" % mod_keys[0]["label"])]
            if k_mods >= 2:
                tries.append((build(it, [k for k in keys if k["kind"] not in ("weapon", "defence")], "min", need=k_mods - 1, free=True), "any %d of the %d key stats" % (k_mods - 1, k_mods)))
            elif any(k["kind"] in ("weapon", "defence") for k in keys):   # one stat besides its DPS / defences: those alone
                tries.append((build(it, [k for k in keys if k is not mod_keys[0]], "min"), "without %s" % mod_keys[0]["label"]))
            for q, label in tries:
                if full() or any(q == f[5] for f in found):
                    continue
                if go(q, label, enough=10) and found[-1][1]:
                    break
        best = next((f for f in found if len(f[1]) >= MIN_LIKE), None) or next((f for f in found if len(f[1]) >= 3), None) or max(found, key=lambda f: len(f[1]))
        total, like, sid, widen, used_keys, like_q = best
        left_out = []
    else:
        # ---- UNIQUES: "like yours" (each roll within its window), then twice as wide, then without the least important roll(s),
        # then without random corruption / altar implicits (Saffell's Frame: only 1 copy had them). Then the "ceiling": the
        # cheapest copies at least as good on every roll.
        steps = [(1.0, keys), (2.0, keys)]
        n_real = len(keys)
        if n_real >= 3:
            steps.append((2.0, drop_least(keys, 1)))
        foul = [k for k in keys if k.get("must")]
        if foul and len(foul) < n_real:
            steps.append((2.0, foul))   # a Foulborn copy: any rolls, but always with the same Foulborn mod
        elif n_real >= 4:
            steps.append((2.0, drop_least(keys, 2)))
        plain = [k for k in keys if not k.get("special")]
        if plain and len(plain) < len(keys):
            steps.append((2.0, plain))
        seed = next((k for k in keys if k["kind"] == "mod" and k["ids"][0].startswith("explicit.pseudo_timeless_jewel")), None)
        if seed:
            steps = [(1.0, keys), (1.0, [dict(k, value=None, label="any seed") if k is seed else k for k in keys])]
        some = len(it.get("version_some") or [])
        needs = {}
        if seed and some:
            steps, needs = steps + [(1.0, steps[1][1])], {2: some - 1}
        elif some:
            # nobody lists the same lines with rolls like mine: first the same lines with ANY rolls (they are what it is bought for:
            # a Dark Monarch with my line but lower rolls says more than one without it - review, 2026-12-25), then one line fewer,
            # then two (one line: a copy without it)
            fixed = [k for k in keys if k.get("must")]
            steps = [(1.0, keys), (2.0, keys), (2.0, fixed), (2.0, fixed), (2.0, fixed)]
            needs = {2: some, 3: some - 1, 4: max(some - 2, 0)}
        found, trail, partial, mod_keys, need_of = [], [], {}, [], {}
        for idx, (widen, ks) in enumerate(steps):
            if needs.get(idx) is not None and any(f[1] for f in found):
                break   # someone lists all of its lines
            if seed and idx and found[0][0]:
                break   # someone lists this very seed
            # at most 3 searches here (+ the ceiling): a unique with 4+ rolls and a corruption implicit could cost 6 (eleventh
            # review, 2026-12-11). Tight found nothing: "wider, same rolls" rarely finds any - go straight to one roll fewer.
            if len(found) >= 3 or full():
                break
            if idx == 1 and found[0][0] == 0 and len(steps) > 2 and not seed:
                continue
            it["version_need"] = needs.get(idx) if needs.get(idx) != some else None   # (None: all of them)
            q = build(it, ks, "like", widen)
            it["version_need"] = None
            need_of[id(q)] = needs.get(idx)
            if any(f[5] == q for f in found):
                continue   # "wider" changes nothing when every roll is "at most 2 below mine" (no window): no repeat search
            total, listings, sid = run(q, league, mine, rate, fetch=20, enough=10)
            trail.append("%d key stats%s: %d" % (len(ks), ", wider" if widen > 1 else "", total))
            found.append((total, listings, sid, widen, ks, q))
            if len(listings) >= MIN_LIKE:
                break
        # nobody lists my version (the gem of a Replica Dragonfang's Flight, the ring size of a Thread of Hope) with rolls like mine:
        # the same version with ANY rolls - it said "no copy of the same version is listed" (review, 2026-12-25)
        same_version = None
        if it.get("version_rest") and not some and not seed and not full() and not any(f[1] for f in found):
            # (not when poe.ninja knows this version's price: one hopeful copy of an Atziri's Splendour at 3000c beat its 18c - review)
            known = not it.get("any_copy") and not it.get("vestigial") and base.ninja_unique(it, league)
            qv = build(it, [k for k in keys if k.get("must")], "like")
            if not known and all(f[5] != qv for f in found):
                total, listings, sid = run(qv, league, mine, rate, fetch=20, enough=10)
                trail.append("the same version, any rolls: %d" % total)
                found.append((total, listings, sid, 1.0, [k for k in keys if k.get("must")], qv))
                same_version = found[-1] if listings else False
        best = same_version or next((f for f in found if len(f[1]) >= MIN_LIKE), None) or next((f for f in found if len(f[1]) >= 3), None) or max(found, key=lambda f: len(f[1]))
        # only a few copies have every roll at most 2 below mine: those are mostly asking prices of near-perfect copies, not what
        # one sells for (Painseeker, 2026-12-17: 7 found, 10c / 33c / 243c..., priced 35c; 944 listed at 1c, copies with rolls
        # near mine 1-2c). Also look at rolls NEAR mine (the usual window, one extra search, only then): the cheaper one prices it
        near_used = False
        if not full() and best is found[0] and 0 < best[0] < UNIQUE_THIN and keys:
            qn = build(it, keys, "like", 1.0, near=True)
            if qn != found[0][5]:
                tn, ln, sn = run(qn, league, mine, rate, fetch=20, enough=10)
                trail.append("rolls near yours (only %d with yours or better): %d" % (best[0], tn))
                found.append((tn, ln, sn, 1.0, keys, qn))
                mid = lambda ls: statistics.median(sorted(l["chaos"] for l in ls)[:3])
                if len(ln) >= MIN_LIKE and mid(ln) < mid(best[1]):
                    best, near_used = found[-1], True
        total, like, sid, widen, used_keys, like_q = best
        left_out = [e["label"] for e in keys if e not in used_keys]
        # the ceiling (copies at least as good on every roll) - not needed when there are no rolls to compare (fixed-line
        # uniques: the same search again) or the price already came from the tight search with every roll
        # (tight found only 3-4: still checked against better copies - twelfth review). Not after "rolls near yours" either:
        # the tight search already was the copies as good or better, and they are dearer
        if keys and limit is None and not near_used and same_version is None and not (best is found[0] and len(best[1]) >= MIN_LIKE):
            ceiling = run(build(it, keys, "ceiling"), league, mine, rate, fetch=10)[1]
        else:
            ceiling = []
    notes, low = [], ""
    foul_note = ("Foulborn mod not searched (%s): this price is for ANY Foulborn version, check it by hand" % "; ".join(it["foulborn_missing"])
                 if it.get("foulborn_missing") else
                 "another Foulborn version may be among these: the trade site can't search \"%s\"" % "; ".join(it["foulborn_loose"])
                 if it.get("foulborn_loose") else
                 "Vestigial implicit not searched (%s): this price is for ANY Vestigial copy, check it by hand" % "; ".join(it["vestigial_missing"])
                 if it.get("vestigial_missing") else
                 "another version of this unique may be among these: the trade site can't search \"%s\"" % "; ".join(it["version_loose"])
                 if it.get("version_loose") and not it.get("version_rest") else "")
    fewer = None if new_flow else need_of.get(id(like_q))
    if fewer is not None and like:
        what = "its %d lines that vary" % some if some > 1 else "the line that varies"
        foul_note = "nobody lists one with %s: this is the price of copies %s, check it by hand" % (
            what, "with any %d of them" % fewer if fewer else "without %s" % ("them" if some > 1 else "it"))
        if fewer == some:
            foul_note = "nobody lists one with %s and rolls like yours: this is the price of copies with other rolls" % what
    if not new_flow and seed and used_keys is not keys:
        foul_note = "nobody lists your exact seed: this is the price of any seed%s, and a good one is worth far more" % (
            "" if fewer is None else " with any %d of its %d other lines" % (fewer, some) if fewer else " without its other line")
    if not new_flow and same_version:
        foul_note = "nobody lists the same version with rolls like yours: this is the price of copies with other rolls"
    if foul_note:
        notes.append(foul_note)
    if it.get("ninja_down"):
        notes.append("poe.ninja could not be read: if this unique has several versions, check that the listings are the same one")
    # ---- every listing fetched (all the steps + the ceiling) compared with mine on every stat: see "how close is a listing"
    close, seen_ids, mine_vec = [], set(), None
    if it["rarity"] == "Rare":
        try:
            mine_vec = stat_vector(it, mods, role)
        except Exception:
            mine_vec = None
    def compare(l, li):
        # one listing against mine on every stat (worse / better / higher / lacks / missing); False if it can't be compared
        try:
            their_vec = listing_vector(it, li, role, mine_vec)
            l["worse"], l["better"] = closeness(mine_vec, their_vec)
            l["higher"] = any(s.get("key") and s["v"] is not None and (their_vec.get(k) or {}).get("v") is not None
                              and their_vec[k]["v"] > s["v"] + 1e-6 for k, s in mine_vec.items())
            l["lacks"] = missing_top(mine_vec, their_vec)
            l["lacks_top"] = l["lacks"] is not None
            # (under HALF_LOW of mine counts as missing too: 23% projectile speed next to my 51% from two mods - Armageddon Barb, your
            # report 2026-12-25: 4c, under a 5c wand without its second one)
            gone = [k for k, s in mine_vec.items() if s.get("key") and (s["v"] or 0) > 0 and ((their_vec.get(k) or {}).get("v") or 0) < HALF_LOW * s["v"]]
            l["missing"] = bool(gone)
            if l["missing"] and not l["lacks_top"]:
                l["lacks"], l["lacks_top"] = gone[0], True
            return True
        except Exception:
            return False

    for si, group in [(i, f[1]) for i, f in enumerate(found)] + [(None, ceiling)]:
        for l in group:
            li = l.pop("item", None)
            if li:   # (a rare's `ceiling` is the first search's own listings: read once already)
                l["_li"] = li   # for the log
            if not (mine_vec and li):
                continue
            if not compare(l, li):
                continue
            if l["worse"] <= CLOSE and l["better"] <= CLOSE and not l["lacks_top"] and l["id"] not in seen_ids:
                seen_ids.add(l["id"])
                l["close"], l["step"] = True, si
                close.append(l)
    # only one or two as good as mine, seen in no search but the extra one (`deep`): asking prices of a few dear ones, while plenty
    # that lack one stat are far cheaper. They say what mine is worth at MOST (Pain Grasp, 2026-12-25: 145c from a single 150c ring,
    # with rings without its evasion from 4c)
    lone = {}
    if new_flow and mine_vec and deep is not None and deep < len(found):
        fair = lambda f: {l["id"]: l for l in f[1] if "worse" in l and not l["lacks_top"] and (l["worse"] <= GOOD or l.get("close"))}
        last = fair(found[deep])
        if 0 < len(last) < 3 and not any(fair(f) for i, f in enumerate(found) if i != deep):
            lone = last
            close = [l for l in close if l["id"] not in lone]
            for l in lone.values():
                l.pop("close", None)
    # the same from any search: only a few (under MIN_LIKE) as good as mine, while at least LONE_WEAK read that lack one stat cost under a LONE_LOW-th
    # of them (Hypnotic Cut, 2026-12-25: 45c from a single 46c jewel, while hundreds with two of its three stats are 1c)
    if new_flow and mine_vec and not lone:
        read = {l["id"]: l for f in found for l in f[1] if "worse" in l}
        fine = {i: l for i, l in read.items() if not l["lacks_top"] and (l["worse"] <= GOOD or l.get("close") or 1 - l["worse"] + l["better"] >= 1)}
        if 0 < len(fine) < MIN_LIKE:
            low = min(l["chaos"] for l in fine.values())
            # far cheaper: a fifth of it; or two thirds, when it lacks only a small stat and is clearly better otherwise (Rune Branch,
            # 2026-12-26: 45c from one wand, while nine 28-59% better ones without its cold damage ask 5-40c)
            far = lambda l: l["chaos"] * LONE_LOW <= low or (
                l["worse"] <= CAP_WORSE and 1 - l["worse"] + l["better"] >= 1 + CLOSE and l["chaos"] * 1.5 <= low)
            if sum(1 for l in read.values() if l["lacks_top"] and l["worse"] <= 0.5 and low - l["chaos"] >= GAP_CHAOS and far(l)) >= LONE_WEAK:
                lone = fine
                close = [l for l in close if l["id"] not in lone]
                for l in lone.values():
                    l.pop("close", None)
    by_close = bool(close)
    watch_q, watch_seen = like_q, like[:10]
    if by_close:
        # close matches exist: the price comes from them, wherever in the search steps they turned up
        like = sorted(close, key=lambda l: l["chaos"])
        total, left_out = len(like), []
        at = [l["step"] for l in like if l["step"] is not None]
        si = max(set(at), key=at.count) if at else None   # `track` re-runs one search: the step most of them came from
        watch_q, watch_seen = (found[si][5], [l for l in like if l["step"] == si]) if si is not None else (like_q, [])
    # as good as mine: a rare listing no more than GOOD worse than mine overall (better by any amount) and not missing a
    # top-tier stat of mine, from every search. The cheapest of them is the price: a buyer takes it before mine (your call,
    # 2026-12-11: Apocalypse Turn showed 3c - a median capped at the 2nd better item - while a better ring was listed at 1c)
    good, gstep = [], {}   # gstep: listing id -> the search step it was first found in
    if new_flow and mine_vec:
        gp = {}
        for si, group in [(i, f[1]) for i, f in enumerate(found)] + [(None, ceiling)]:
            for l in group:
                if "worse" in l and l["worse"] <= GOOD and not l.get("lacks_top") and l["id"] not in gp:
                    gp[l["id"]] = l
                    if si is not None:
                        gstep[l["id"]] = si
        # equally cheap: the one most like mine first, not the site's order (Dragon Nails, 2026-12-26: 10c or 20c from three at 30c)
        good = sorted((l for l in gp.values() if l["id"] not in lone), key=lambda l: (l["chaos"], l["better"]))
    if good and good[0]["better"] > FAR_BETTER:
        # ...and when every listing with all my stats is FAR better (Glyph Branch, 2026-12-19: one 2 div wand 82% better was
        # the only one, so mine came out 1.5 div), those are only a roof: the judgement below gives "at least" from the
        # listings missing one stat, with the far-better one as "at most"
        good = []
    elif (good and not by_close and len(good) < FEW_GOOD and min(l["better"] for l in good) >= CLOSE):
        # ...and so are just a FEW with all my stats, every one clearly better (by their own extra mods, mostly): they say what
        # mine is worth at most, not what it sells for (2026-12-20 log check: Luminous Star 35c under 4 jewels at 40-80c, while
        # 471 missing one of its stats were 1c; Hollow Sphere ~1 div under the only 2 with its fractured mod, similar 10-20c)
        good = []
    judged = None
    if not by_close and mine_vec and not good:
        pool = {}
        for group in [f[1] for f in found] + [ceiling]:
            for l in group:
                if "worse" in l:
                    pool.setdefault(l["id"], l)
        judged = judge(list(pool.values()), tops=lone) if pool else None
        # a high "at least" from only a few listings missing one of my stats: those few are often worth more for mods mine
        # doesn't have (Hollow Barb, 2026-12-20: a 3-mod abyss jewel came out "at least 100c" from the only 3 jewels with its
        # flat lightning and kill-damage, priced for their other mods; plain ones like it sell for a few chaos). One extra
        # search, my most important stat alone, and the floor is the cheapest of all of them. FLOOR_CHECK=0 = the old behaviour.
        weak_n = len([l for l in pool.values() if l.get("lacks_top")])
        if (not full() and judged and judged.get("floor") and judged["price"] >= FLOOR_CHECK_MIN and weak_n < FLOOR_CHECK_FEW
                and new_flow and mod_keys):
            top_keys = [k for k in keys if k is mod_keys[0] or k.get("must") or k.get("fractured")
                        or (k["kind"] in ("weapon", "defence", "enchant", "defence_floor") and not k.get("soft"))]
            try:
                tq = build(it, top_keys, "min")
                tt, tl, ts = run(tq, league, mine, rate, fetch=20)
                trail.append("only %s (the few found missing one stat were pricey): %d" % (mod_keys[0]["label"], tt))
                for l in tl:
                    li = l["_li"] = l.pop("item", None)
                    if li and l["id"] not in pool and compare(l, li):
                        if not l["lacks_top"]:
                            l["lacks"], l["lacks_top"] = ("only", "top"), True   # mine has more of my key stats: still weaker
                        pool[l["id"]] = l
                found.append((tt, tl, ts, 1.0, top_keys, tq))
                judged = judge(list(pool.values()), cheapest=True, tops=lone)
            except Exception:
                pass
    # every listing counts, also several from one seller: copies a buyer can take at that price ARE the market (tried counting each
    # seller once, as Awakened PoE Trade groups them for display: three real 8c copies then made the price 15c, above them)
    # no listing is skipped as "bait", however cheap: every search is instant buyout, so its price is a real sale anyone can make
    # (your call, 2026-12-11; the skip let a "skipped" 1c copy still cap the price, and hid real 1c items)
    use = list(like)
    # each close match's price adjusted for being a bit worse / better than mine (your rule, 2026-12-10: no price from weaker
    # items): a match 15% weaker listed at 50c counts as ~59c, one 10% better at 50c as ~45c. Close matches differ by at most
    # CLOSE (20%) either way, so the adjustment is small. Uniques / no comparison: the listed price.
    adj = lambda l: l["chaos"] / max(0.5, 1 - l["worse"] + l["better"]) if (by_close and "worse" in l) else l["chaos"]
    if by_close:
        use = sorted(use, key=adj)
    typical = statistics.median(adj(l) for l in use[:3]) if use else None
    # the same middle as LISTED (no adjustment), for the "one close match is listed at" text
    raw_typical = statistics.median(l["chaos"] for l in use[:3]) if use else None
    price, source = typical, "middle of the 3 cheapest like yours" + (" (each adjusted for being a bit better or worse than yours)" if by_close else "")
    # fewer than 3: the median of 2 is just their average, which means nothing when they are far apart (Maelstrom Branch: close
    # matches at 1c and 149c gave 75c, while 777 similar staves were listed from 1c). The cheapest one is what a buyer pays.
    few = 0 < len(use) < 3
    if few:
        price = typical = adj(use[0])
        raw_typical = use[0]["chaos"]
        source = "the cheapest of only %d like yours" % len(use)
    # (listing age plays no part: your rule, 2026-12-10 - prices from stats only)
    for l in use[:1 if few else 3]:
        l["used"] = True
    if by_close:
        source = source.replace("like yours", "close matches")
    # the ceiling search only checks the key stats: a listing that matches them but lacks my OTHER stats is a worse item and must
    # not cap my price (review, 2026-12-10: Dragon Charm 50c -> 1c, Wrath Palm ~50c -> 10c, capped by such listings). Only those
    # no more than CLOSE worse than mine overall cap it (how much better they are doesn't matter). Uniques are not compared stat
    # by stat (no "worse"): every ceiling listing still counts there.
    # a rare's listing whose comparison failed (no "worse") is NOT taken as good as mine; uniques are never compared, all count
    # ...and not one missing a top-tier mod of mine entirely: it isn't "as good" (Cataclysm Road: 1c boots without life regen)
    cl = [c for c in ceiling if c.get("worse", 0 if mine_vec is None else 1) <= CLOSE and not c.get("lacks_top")]
    if new_flow:
        # the ceiling is the search's own listings: the close matches already set the price, so only items clearly BETTER than
        # mine cap it (ninth review, 2026-12-11)
        cl = [c for c in cl if not c.get("close")] if mine_vec else []   # no comparison: no cap
        # ...and a clearly better item (a bit under mine on a stat, far better overall) from ANY of the searches, not only the
        # ceiling's: a buyer takes it first (your report, 2026-12-16: Cataclysm Knell 30c, under a 40c as-good sceptre, while the
        # wider search had one 48% better overall, a little short on one stat, for 2c)
        if mine_vec:
            have = {c["id"] for c in cl}
            for group in [f[1] for f in found]:
                for c in group:
                    if ("worse" in c and c["id"] not in have and c["worse"] <= CLOSE and not c.get("lacks_top")
                            and not c.get("close") and 1 - c["worse"] + c["better"] > 1 + CLOSE):
                        cl.append(c)
                        have.add(c["id"])
    # a capping item a bit WEAKER than mine caps at its price raised for that (18% weaker at 10c caps at ~12c); one about as good
    # caps at its own price; one CLEARLY better (over CLOSE better overall) caps BELOW its price, by how much better it is, at most
    # a third off: a buyer takes the better one at the same price (your call, 2026-12-13; reviewer's replay: 15 of 44 as-good
    # prices change, e.g. Grim Knuckle 40 -> 25c, Torment Nock 7 -> 4c)
    ratio = lambda l: 1 - l["worse"] + l["better"]   # how much better overall (the box labels and source texts)
    # ...but when a listing CAPS mine, what it has that mine doesn't (extra mods, a 3rd notable) counts half, and nothing at
    # all if it is weaker than mine on my own stats: extras a buyer of mine may not want shouldn't drag my price down, and a
    # weaker one caps ABOVE its price (reviewer, 2026-12-16: Grim Knuckle 5c from a ring 12% worse on its stats, close matches
    # 20-40c; Honour Cut / Spirit Hope capped by clusters "100-190% better" from extra notables). A one-stat-short `over`
    # listing is short by nature: its extras keep half credit.
    pratio = lambda l: 1 - l["worse"] + (EXTRA_CREDIT * l["better"] if l["worse"] <= GOOD else 0)
    below0 = lambda l: l["chaos"] / min(UNDER_MAX, pratio(l)) if ("worse" in l and pratio(l) > 1 + CLOSE) else l["chaos"]
    # any listing as good as mine and BETTER (a bit better or more: the box's "a bit better" / "better than yours") puts mine at
    # least one price step under it (your rule, 2026-12-19: Tempest Nails was 50c, equal to one 32% better at 50c).
    # UNDER_BETTER=0 = the old behaviour, for A/B tests.
    step_under = lambda c: base.tidy(c - 1e-6, rate, down=True) if c > 1 else c
    below = lambda l: (min(below0(l), step_under(l["chaos"])) if ("worse" in l and l["worse"] <= GOOD and l["better"] > 0 and ratio(l) >= 1 + BETTER_MIN) else below0(l))
    cap_at = lambda c: (below(c) if pratio(c) > 1 + CLOSE else c["chaos"] / min(1.0, max(0.5, pratio(c)))) if "worse" in c else c["chaos"]
    cl = sorted(cl, key=cap_at)
    roof_under = None   # priced under a clearly better listing: the final rounding must stay under its price

    def good_note(l):
        # the box row for a listing at least as good as mine says HOW it compares, not "as good as yours or better" for an
        # identical one and one twice as strong alike (your report, 2026-12-16)
        r = ratio(l) if "worse" in l else 1.0
        if r >= 1 + CLOSE:
            return "better than yours (about %d%% better)" % round((r - 1) * 100)
        return "a bit better than yours" if r >= 1.05 else "about the same as yours"

    def cap_source(c, ceil, pool=None):
        # pool: the listings that may cap (clg when as-good ones exist), so the count matches the rows marked (review 1.0.39)
        if cap_at(c) < c["chaos"]:
            return "capped under a clearly better item listed for %s (about %d%% better than yours)" % (fmt(c["chaos"], rate), round((ratio(c) - 1) * 100))
        return "capped: %d about as good or better are listed for %s or less" % (len([x for x in (cl if pool is None else pool) if cap_at(x) <= ceil]), fmt(ceil, rate))
    # the cheapest one caps it (was the 2nd cheapest, against fake-cheap listings): every search is instant buyout, so its price is
    # a real sale (your call, 2026-12-11)
    ceil = cap_at(cl[0]) if cl else None
    capped = ceil is not None and (price is None or ceil < price)
    if capped:
        price, source = ceil, cap_source(cl[0], ceil)
        roof_under = cl[0]["chaos"] if ceil < cl[0]["chaos"] else None
        for c in cl:
            if cap_at(c) <= ceil:
                c.update(cap=True, more_mods=True, why="about as good or better on the key stats")
    if good:
        # the price: the cheapest listing as good as mine, as listed (mine is worth at most that). Not skipped however cheap:
        # every search is instant buyout, so it is a real sale anyone can make (your call, 2026-12-11)
        for l in like + ceiling + good + cl:   # + cl: a weaker cap from the K-1 / K-2 searches is in none of the others (review 1.0.39)
            for k in ("used", "cap", "more_mods", "why"):
                l.pop(k, None)
        use, capped, ceil = list(good), False, None
        # the one that sets it: the lowest after pricing under the clearly better ones (a dearer but much better listing can
        # give a lower figure than a cheaper one about as good as mine)
        setter = min(good, key=below)
        price = typical = below(setter)
        roof_under = setter["chaos"] if price < setter["chaos"] else None
        if price < setter["chaos"]:
            source = "under a better item listed for %s (about %d%% better than yours)" % (
                fmt(setter["chaos"], rate), round((ratio(setter) - 1) * 100))
        else:
            source = "the cheapest listed as good as yours or better"
        for l in good:
            l["note"] = good_note(l)
        setter.update(used=True, match=True, note=good_note(setter))
        # ...but never above a clearly better item listed for less: one a bit under mine on a stat or two (up to CLOSE) but far
        # better overall is not "as good" by GOOD, yet a buyer takes it first (bug hunt, 2026-12-11: Ancient Leer 5c, with four
        # such listed at 1-3c)
        # ...but with as-good listings there, only one at most CAP_WORSE weaker on my stats caps below them (reviewer, 2026-12-17:
        # Armageddon Song 3c from a wand 17% weaker made up by extras, while the cheapest as good was 10c; Maelström Spiral 20c
        # from one 24% weaker). Weaker ones still cap when nothing as good is listed (the block above).
        clg = [c for c in cl if c.get("worse", 0) <= CAP_WORSE]
        caps = sorted(clg + [l for l in close if l["worse"] <= CAP_WORSE], key=cap_at)
        if caps and cap_at(caps[0]) < price:
            top, near = caps[0], bool(caps[0].get("close"))
            price = typical = ceil = cap_at(top)
            capped = True
            source = ("capped: a close match (about as good as yours, a little weaker on minor stats) is listed for %s" % fmt(top["chaos"], rate)
                      if near else cap_source(top, ceil, clg))
            roof_under = top["chaos"] if not near and ceil < top["chaos"] else None
            for l in good:
                l.pop("used", None)
            setter.pop("match", None)   # it no longer sets the price (box label and log "g")
            setter["note"] = good_note(setter)
            for c in caps:
                if cap_at(c) <= ceil and bool(c.get("close")) == near:
                    c.pop("note", None)
                    c.update({"cap": True, "note": "close match, listed for less"} if near else
                             {"cap": True, "more_mods": True, "why": "about as good or better on the key stats"})
        left_out = []   # compared on every stat, so nothing left out made the price
        like = sorted({l["id"]: l for l in like + good + [c for c in cl if c.get("cap")]}.values(), key=lambda l: l["chaos"])
        # `track` watches the as-good listings, in the search most of them came from (was the weaker ones of the price search)
        at = [gstep[l["id"]] for l in good if l["id"] in gstep]
        if at:
            si = max(set(at), key=at.count)
            watch_q, watch_seen = found[si][5], [l for l in good if gstep.get(l["id"]) == si]
    if judged:
        # the judged price replaces the one worked out above (which took the cheapest of the loosest search)
        for l in like + ceiling:
            for k in ("used", "cap", "more_mods", "why"):
                l.pop(k, None)
        use, price, typical, capped, ceil = judged["used"], judged["price"], judged["price"], False, None
        raw_typical = typical
        notes = []
        # "important" only when the item has something that matters (Eagle Wound, 2026-12: a jewel with nothing but filler on it)
        my_stats = "important stats" if sum(x["w"] for x in mine_vec.values()) >= WEAK_ITEM else "stats"
        if judged.get("floor"):
            floor, hi = price, judged["hi"]
            if use[0]["ratio"] < 1 or use[0].get("lacks_top"):
                # mine is better than the one that sets the price: a step above it (your rule, 2026-12-25: Foe Spell was 1c, the
                # same as a worse staff), but still under a better one that is listed. Also when it lacks one of my important stats
                # and has more of others (your rule, 2026-12-25: Pain Grasp was 4c, the same as a ring without its evasion)
                price = typical = max(floor, min(step_over(floor, rate), step_under(hi["chaos"]) if hi else math.inf))
            source = "at least %s: %s - weaker ones go for %s" % (
                fmt(price, rate), "only weaker ones, or a dear one like yours, are listed" if hi and hi["id"] in lone and hi["ratio"] < 1 + CLOSE else
                "only weaker or clearly better ones are listed" if hi else "nothing listed has all your " + my_stats,
                "%s to %s" % (fmt(judged["cheap"]["chaos"], rate), fmt(floor, rate)) if judged.get("cheap") else fmt(floor, rate))
            for l in use:   # (which stat it lacks isn't said: your call, 2026-12-25)
                l.update(used=True, note="worse than yours" if l["ratio"] < 1 else "without one of your stats")
            if judged.get("cheap"):
                use = use + [judged["cheap"]]
                judged["cheap"]["note"] = "worse than yours" if judged["cheap"]["ratio"] < 1 else "without one of your stats"
            top = judged["hi"]
            if top and not (top["better"] > FAR_BETTER and top["chaos"] > ROOF_ROW * price):
                # (one far better than mine at many times the price says nothing about mine: "2 div: the most yours is worth" under
                # "at least 2c" - Glyph Branch, your report 2026-12-25)
                judged["hi"].update(cap=True, more_mods=True, note="%s yours: the most yours is worth" % ("about like" if judged["hi"]["ratio"] < 1 + BETTER_MIN else "a bit better than" if judged["hi"]["ratio"] < 1 + CLOSE else "better than"))
                use = use + [judged["hi"]]
        elif judged["roof"]:
            r = judged["roof"]
            if r["ratio"] >= 1 + CLOSE and price >= step_under(r["chaos"]):
                price = typical = raw_typical = step_under(r["chaos"])   # under a clearly better one, never the same (review, 2026-12-25)
            source = "set under a better item listed for %s (about %d%% better than yours overall)" % (fmt(r["chaos"], rate), round((r["ratio"] - 1) * 100))
            r.update(cap=True, more_mods=True, **({"why": "better than yours overall"} if r["ratio"] >= 1 + BETTER_MIN else {"note": "about like yours: the most yours is worth"}))
        else:
            source = "judged from the %d listings most like yours, each price adjusted for what it has more or less than yours" % len(judged["near"])
            for l in use:
                l["used"] = True
        like = sorted({l["id"]: l for l in judged["near"] + use}.values(), key=lambda l: l["chaos"])
        if judged.get("floor"):
            # the box: one row per price, and the next prices up as well - it went from 4c straight to 2 div while four at 5c and one
            # at 10c had been read (Glyph Branch, your report 2026-12-25)
            one, step = [], set()
            for l in like:
                if l.get("cap") or l["chaos"] not in step:
                    one.append(l)
                    step.add(l["chaos"])
            like = one
            like = fill_rows(like, [l for l in pool.values() if l.get("lacks_top")], price, floor=True)
        for l in like:
            if not l.get("cap") and l["ratio"] >= 1.1:
                l.update(more_mods=True, why="about %d%% better than yours" % round((l["ratio"] - 1) * 100))
            elif l["ratio"] <= 0.9:
                l["weaker"] = round((1 - l["ratio"]) * 100)
    shown = {l["id"]: l for l in like}
    for c in ceiling + cl:   # (cl: a cap from any search since 1.0.32 - review 2026-12-16: the 5c listing that set it wasn't shown)
        if c.get("cap") and c["id"] not in shown:
            shown[c["id"]] = c
    if it["rarity"] == "Rare" and mine_vec and price is not None and not (judged and judged.get("floor")):
        read = {l["id"]: l for f in found for l in f[1] if "worse" in l and l["id"] not in shown}
        shown = {l["id"]: l for l in fill_rows(shown.values(), read.values(), price)}
    # for the log: every listing looked at, so pricing changes can be replayed on past checks without trade searches (review,
    # 2026-12-10). Kept as references: the price marks (used / close / cap / match) are read when the line is written.
    # (new rare search: the ceiling IS the first search's listings - logged once)
    fetched = [(i, l) for i, f in enumerate(found) for l in f[1]] + ([] if new_flow else [("ceiling", l) for l in ceiling])
    ring_sockets = socketed_jewellery(it)
    wq, wl = watch_list(found, watch_q, watch_seen)   # what `track` re-checks: rares only listings close to mine
    out = {"_fetched": fetched, "_keys": [e["label"] for e in keys],
           # for the box: each key stat with its tier, and whether it was searched (False = left out to find enough items)
           "stats": [(e["label"], e.get("tier"), any(e is u for u in used_keys)) for e in keys] +
                    ([("%d socket%s" % (it["sockets"], "s" if it["sockets"] > 1 else ""), None, True)] if ring_sockets else []),
           "name": ("Foulborn " if it.get("foulborn") else "") + it["name"], "base": it["base"], "total": total, "listings": sorted(shown.values(), key=lambda l: l["chaos"]),
           "summary": ", ".join(e["label"] for e in used_keys) + (" (roll quality / totals within range%s)" % (", widened" if widen > 1 else "")),
           "left_out": left_out, "dead": dead, "unmatched": [],
           # a socketed ring's "Has 1 Socket" is searched (every search asks for the sockets): not listed as "not searched"
           "ignored": [e["label"] for e in ignored if not (ring_sockets and SOCKET_LINE.match(e["label"]))],
           "link": "%s/trade/search/%s/%s" % (base.BASE, urllib.parse.quote(league), sid), "level": "engine | " + "; ".join(trail),
           "searches": [(t, 0) for t in trail], "open_affixes": base.open_affixes(it), "role": role, "_text": text,
           # for craft advice (Ctrl+F): this item as it is, and whether the price is from listings truly comparable with it
           "_ctx": {"it": it0, "mods": mods0, "role": role}, "_sure": bool(good or by_close) if new_flow else not left_out,
           "_n": len(good) or len(close) if new_flow else len(like),
           # `track` takes a listing that disappeared as sold: only true for instant buyout (an in-person one goes when its seller logs off)
           # w / b: how each compared with mine, so `eval` can score the price only against listings close to mine
           "_watch": {"query": wq, "seen": [dict({"id": l["id"], "chaos": l["chaos"]}, **({"w": l["worse"], "b": l["better"]} if "worse" in l else {}))
                                             for l in wl if l.get("instant", True)]}}
    if by_close:
        out["close"] = True
        out["summary"] = "%d listed close to yours on every stat that matters (rolls within about 10%%, nothing important extra or missing)" % len(close)
    if good:
        out["summary"] = "%d listed as good as yours or better, compared on every stat" % len(good)
    if price is None:
        out["suggested_chaos"] = None
        state = [w for w, f in (("fractured", "fractured"), ("synthesised", "synthesised"), ("mirrored", "mirrored"), ("split", "split")) if it.get(f)]
        if state:
            # only items in the same state are compared (a synthesised item with plain ones would be priced by different items)
            out["notes"] = "no %s %s like yours is listed for instant buyout: price it by hand, or list it high and lower it slowly" % (
                " ".join(state), it["class"].lower())
        elif it.get("vestigial"):
            out["notes"] = foul_note or "no Vestigial copy with the same implicit is listed for instant buyout"
        elif (it.get("version_rest") or it.get("version_some")) and not it.get("foulborn"):
            out["notes"] = "no copy of the same version with rolls like yours is listed for instant buyout"
        elif it.get("foulborn"):
            out["notes"] = foul_note or "no copy of the same Foulborn version is listed for instant buyout"
        return base.add_ninja(out, it, league, rate)
    n = len(use)
    out["suggested_chaos"] = out["fair_chaos"] = base.tidy(price, rate, down=bool(good or (ceil is not None and price == ceil) or (judged and (judged["roof"] or judged.get("floor")))))
    if roof_under is not None and not judged:
        # priced under a clearly better listing: the nearest tidy step, as long as it stays under that listing (rounding down
        # turned a third off into half: 13c under a 20c item became 10c)
        near = base.tidy(price, rate)
        # ...and under every other listing that caps it too: rounding 13.3c up to 15c put it above an identical 14c item (review,
        # 2026-12-16). Each listing's limit: a clearly better one (incl. the one that sets the price) its listed price, which the
        # rounding must stay under; one about as good, or a bit weaker (raised for that), its cap_at, which it may reach.
        lim = lambda l: (l["chaos"] - 1e-9) if ("worse" in l and pratio(l) > 1 + CLOSE) else cap_at(l)
        limits = [lim(l) for l in good + cl + [c for c in close if "worse" in c and not c.get("lacks_top")]]
        if near < roof_under and all(near <= x + 1e-9 for x in limits):
            out["suggested_chaos"] = out["fair_chaos"] = near
    if is_jewel(it) and good and not judged:
        # jewels (your rule, 2026-12-18): one with exactly my stats -> the cheapest of those, as listed; one with a higher % on any
        # of my stats -> one price step under it. Mine = the lowest of those.
        # Jewels with higher rolls that are a little short elsewhere (the caps: cl / over / close) count too, so an exact match
        # can't lift the price back above one of them (reviewer, 2026-12-18). Caps from weaker jewels may be overruled.
        step = lambda c: base.tidy(c - 1e-6, rate, down=True) if c > 1 else c
        hi = [c for c in cl + close if "worse" in c and c.get("higher") and not c.get("lacks_top")]
        pool = list({id(l): l for l in list(good) + hi}.values())
        cand = [(step(l["chaos"]) if l.get("higher") else l["chaos"], l) for l in pool]
        jp, jl = min(cand, key=lambda x: (x[0], not x[1].get("higher")))
        out["suggested_chaos"] = out["fair_chaos"] = jp
        source = ("under a jewel with higher rolls listed for %s" % fmt(jl["chaos"], rate)) if jl.get("higher") else \
            "the cheapest jewel with the same stats as yours"
        # the box rows / log flags: only the jewel that sets the price is marked (reviewer, 2026-12-18)
        for l in like + ceiling + good + cl + close:
            for k in ("used", "match", "cap", "more_mods", "why"):
                l.pop(k, None)
        for l in good:
            l["note"] = good_note(l)
        jl.update(used=True, match=True, note=(("higher rolls than yours, at 1c: yours can't go lower" if jp >= jl["chaos"] else
                                                "higher rolls than yours: yours is priced one step under it") if jl.get("higher")
                                               else "the same stats as yours"))
        use, capped, roof_under = [jl], False, None
    out["source"] = source
    out["cheapest_chaos"] = like[0]["chaos"] if like else None
    # Low confidence, each with its reason: few comparables; key stats left out (the comparables are then WORSE items, so the price
    # is a lower bound); the ceiling far under the typical price (Miracle Scratch: typical 20c, capped to 1c, was shown as High)
    reasons = []
    if new_flow and not mine_vec:
        # nothing weighted on the item (only filler) or the comparison failed: the price is just the cheapest of its kind
        # (eleventh review, 2026-12-11: such a check came out High)
        reasons.append("nothing on this item to compare stat by stat: the price is what the cheapest items of its kind are listed for")
    if foul_note:
        reasons.append(foul_note)
    if n < 3:
        # (as-good pricing: the range is the as-good listings' own, not the weaker items' around them)
        pool = [l["chaos"] for l in (good or like)]
        lo = min(pool + [out.get("suggested_chaos") or price] + ([ceil] if ceil else []))   # the shown price, not its raw figure
        hi = max(pool + [price])
        reasons.append("only %d comparable listing%s: somewhere between %s and %s" % (n, "" if n == 1 else "s", fmt(lo, rate), fmt(hi, rate)))
    if left_out:
        # the price comes from WORSE items (a floor). The ceiling search has every key stat, as good as mine or better: when it found
        # dearer listings, those are the roof, so say "between" instead of one low number
        # only the ceiling listings truly as good as mine (`cl`, the same ones allowed to cap the price), at cap_at
        top = cap_at(cl[0]) if cl else None
        top = base.tidy(top, rate) if top is not None else None
        if top is not None and top > out["suggested_chaos"]:
            out["range_chaos"] = [out["suggested_chaos"], top]
            reasons.append("no close match with every key stat: %s comes from items WITHOUT %s; %d as good or better on every key stat "
                           "%s listed from %s, so yours is worth between the two" % (
                               fmt(out["suggested_chaos"], rate), ", ".join(left_out), len(cl), "is" if len(cl) == 1 else "are",
                               fmt(top, rate)))
        else:
            reasons.append("no close match with every key stat: priced from items WITHOUT %s, so yours is probably worth more" % ", ".join(left_out))
    if capped and not good and typical is not None and typical > DISAGREE * price and typical - price >= GAP_CHAOS:
        reasons.append("%s listed at %s, but %d about as good or better are listed for %s or less" % (
            "the one close match is" if n == 1 else "items like yours are", fmt(raw_typical, rate), len([c for c in cl if cap_at(c) <= ceil]), fmt(ceil, rate)))
    if judged:
        out.pop("range_chaos", None)
        out["judged"] = True
        out["summary"] = "the %d listings most like yours, compared stat by stat" % len(judged["near"])
        reasons = ["nothing listed is a close match: this is a judgement from how the nearest listings' stats compare with yours"]
        if judged.get("floor"):
            # only weaker items are listed: a floor, not a price. With a better item listed, the range between the two
            out["at_least"] = True
            hi = judged["hi"]
            out["summary"] = "only weaker or clearly better ones are listed" if hi else "nothing listed has all your " + my_stats
            if hi and base.tidy(hi["chaos"], rate) > out["suggested_chaos"]:
                out["range_chaos"] = [out["suggested_chaos"], base.tidy(hi["chaos"], rate)]
            reasons = ["only items missing one of your %s are listed (from %s), so yours is worth at least that%s" % (
                my_stats, fmt(floor, rate),
                "; a better one is listed for %s, so at most that" % fmt(hi["chaos"], rate) if hi else "; nothing as good or better is listed")]
    elif id(like_q) in partial and not by_close and not good:   # (an as-good listing was compared on every stat)
        out["summary"] = "any %d of: %s" % (partial[id(like_q)], ", ".join(e["label"] for e in mod_keys))
        reasons.append("nothing listed has all your key stats: priced from items with %d of the %d, so yours may be worth more" % (
            partial[id(like_q)], len(mod_keys)))
    low = "; ".join(reasons)
    if reasons:
        out["confidence"] = "Low"
    elif n >= 5 and (widen == 1.0 or by_close):
        out["confidence"] = "High"
    else:
        out["confidence"] = "Medium"
    if role:
        notes.append("priced as a%s %s item" % ("n" if role == "attack" else "", role))
    if it.get("blind"):
        notes.append("a mod on this item could not be searched: it may be worth more")
    out["low_conf"] = low
    out["notes"] = "; ".join(notes)
    lone = None if judged else lone_cheapest([l for l in good + close + cl if "worse" in l and l["worse"] <= CAP_WORSE and not l.get("lacks_top")])
    priced = out["suggested_chaos"]
    out = base.add_ninja(out, it, league, rate)
    plain = out.get("suggested_chaos")   # before the checks below, which the craft advisor's own prices don't get (see _advise)
    if unique and limit is None:
        out = implicit_check(out, it, used_keys, lambda q: run(q, league, mine, rate, fetch=10), rate)
    if it["rarity"] == "Rare" and it["class"] in ("Amulets", "Helmets", "Body Armours") and limit is None and not craft:
        out = reservation_check(out, it, keys, lambda q: run(q, league, mine, rate, fetch=10), rate)
    if is_jewel(it) and limit is None and not main_only and any(k.get("minor") for k in keys) and (out.get("suggested_chaos") or 0) >= JEWEL_CHECK:
        if any(not k.get("minor") for k in keys):
            try:
                out = jewel_check(out, _check(text, league, rate, me, craft, six, main_only=True), rate)
            except Exception:
                out["confidence"] = "Low"   # the limit is close, or the site failed: the price as it was
        else:
            out["confidence"] = "Low"   # only small stats: a handful of asking prices for a jewel few people look for
    elif it["rarity"] == "Rare" and not is_jewel(it) and limit is None and not main_only and not craft and (out.get("suggested_chaos") or 0) >= JEWEL_CHECK \
            and any(k.get("minor") for k in keys) and new_flow and found[0][0] < SMALL_FEW:
        try:
            out = jewel_check(out, _check(text, league, rate, me, craft, six, main_only=True), rate)
        except Exception:
            out["confidence"] = "Low"   # the limit is close, or the site failed: the price as it was
    if plain and limit is None and not main_only and out.get("suggested_chaos") not in (None, plain):
        out["_plain"] = plain
    if lone and priced and priced < lone[1] and out.get("suggested_chaos") == priced:   # (another price = one of the checks above replaced it)
        out["confidence"] = "Low" if lone[1] >= LONE_LOW * lone[0] or out.get("confidence") == "Low" else "Medium"
        # on the box's gold line, no longer in the small grey notes (your call, 2026-12-25)
        out["tip"] = "only one as good as yours is listed for %s, the next %s %s" % (
            fmt(lone[0], rate), "is" if len(lone) == 2 else "are", " and ".join(fmt(c, rate) for c in lone[1:]))
    return ninja_check(out, rate)


LONE = 2       # the next listing as good as mine is at least this many times the cheapest: the price rests on that one alone
LONE_WEAK = 5  # (see `lone` in _check)
LONE_LOW = 5   # ...this many times: Low confidence


def lone_cheapest(ls):
    """[cheapest, next, third] prices when ONE listing as good as mine is far under the rest, else None. The price stays (the cheapest
    as good sets it: your rule), but the box says so (Blood Fingers, 2026-12-22: one at 20c, the next five at 1 div)."""
    c = sorted(l["chaos"] for l in {l["id"]: l for l in ls}.values())
    return c[:3] if len(c) > 1 and c[1] >= LONE * c[0] and c[1] - c[0] >= GAP_CHAOS else None


def far_from_ninja(out):
    """(poe.ninja's price, mine) when mine is far above it, else None."""
    n, p = out.get("ninja_chaos"), out.get("suggested_chaos")
    return (n, p) if n and p and p > NINJA_GAP * n and p - n >= GAP_CHAOS else None


def implicit_check(out, it, keys, search, rate):
    """A unique priced far above poe.ninja from copies with the same corruption / synthesis implicit AND rolls as good: few copies have
    both, and those are mostly hopeful asking prices. So price the two apart: the same rolls with any implicit, and the same implicit
    with any rolls. Both cheap = together they are worth about the two added up (Ahuana's Bite, 2026-12-24: 60c, while the same rolls
    sell from 1c and the same implicit from 1c). An implicit or rolls that ARE worth it keep the price: that search is dear too."""
    imp = [k for k in keys if k.get("extra_imp") and not k.get("must")]
    rolls = [k for k in keys if not any(k is x for x in imp)]
    if not imp or not any(not k.get("must") for k in rolls) or not far_from_ninja(out):
        return out
    return price_apart(out, it, ((rolls, "your rolls, any implicit"), (imp + [k for k in rolls if k.get("must")], "your implicit, any rolls")), "like",
                       ("your rolls, another implicit", "your implicit, other rolls"), "your rolls and your implicit priced apart, then added",
                       "copies with both ask %s, but the same rolls start at %s and the same implicit at %s", search, rate)


def reservation_check(out, it, keys, search, rate):
    """An amulet / helmet / body armour with reservation efficiency: few have it with all the other stats too, and those ask what they
    like (2026-12-24: a helmet listed at 15c came out 95c, a chest listed at 20c came out 3.75 divine). So the same two prices
    apart: the item without that mod, and the mod with the item's best other stat."""
    res = [k for k in keys if "reservation efficiency" in k["label"].lower() and k["kind"] == "mod"]
    rest = [k for k in keys if not any(k is x for x in res)]
    best = next((k for k in rest if k.get("name") == "life"), None) or next((k for k in rest if k["kind"] in ("mod", "total")), None)
    if not res or not best or any(k.get("fractured") for k in res) or (out.get("suggested_chaos") or 0) < JEWEL_CHECK:
        return out
    fixed = [k for k in rest if k is not best and (k.get("must") or k.get("fractured") or k["kind"] == "defence_floor")]
    return price_apart(out, it, ((rest, "without the reservation efficiency"), (res + [best] + fixed, "reservation efficiency + " + best["label"])), "min",
                       ("no reservation efficiency", "reservation efficiency, other stats"), "with and without the reservation efficiency priced apart, then added",
                       "items with every one of your stats ask %s, but without the reservation efficiency they start at %s, and ones with it at %s", search, rate)


def price_apart(out, it, parts, mode, tags, source, why, search, rate):
    """The price as the sum of two parts searched apart, when neither part is worth about the price on its own; else `out` as it was."""
    groups = []
    for ks, label in parts:
        try:
            total, ls, sid = search(build(it, ks, mode))
        except Exception:
            return out   # the limit is close, or the site failed: the price as it was, with the usual warning
        if len(ls) < 3:
            return out   # hardly any copy has it: nothing says it is cheap
        groups.append((statistics.median(sorted(l["chaos"] for l in ls)[:3]), ls, sid, "%s: %d" % (label, total)))
        if groups[-1][0] * 1.5 >= out["suggested_chaos"]:
            return out   # this alone is worth about the price
    both = sum(g[0] for g in groups)
    if both * 1.5 >= out["suggested_chaos"]:
        return out
    was, new = out["suggested_chaos"], base.tidy(both, rate)
    for l in out["listings"]:
        for k in ("used", "match", "cap", "more_mods", "why"):
            l.pop(k, None)
    seen, extra = {l["id"] for l in out["listings"]}, []
    for (mid, ls, sid, label), note in zip(groups, tags):
        for l in ls[:3]:
            if l["id"] not in seen:
                seen.add(l["id"])
                extra.append(dict({k: v for k, v in l.items() if k != "item"}, used=True, note=note))
    out["listings"] = sorted(extra + out["listings"], key=lambda l: l["chaos"])
    out["suggested_chaos"] = out["fair_chaos"] = new
    out.pop("range_chaos", None)
    out.pop("at_least", None)
    out["confidence"], out["low_conf"] = "Medium", ""
    out["source"] = source
    out["link"] = out["link"].rsplit("/", 1)[0] + "/" + groups[0][2]
    out["level"] += "; " + "; ".join(g[3] for g in groups)
    out["searches"] = out["searches"] + [(g[3], 0) for g in groups]
    out["notes"] = "; ".join(x for x in (why % (
        fmt(was, rate), fmt(groups[0][0], rate), fmt(groups[1][0], rate)), out.get("notes")) if x)
    return out


def ninja_check(out, rate):
    """Uniques: poe.ninja's price (any rolls, already read - no extra search) as a second opinion. More than NINJA_GAP times apart
    (Obscurantis: 4c here, 1c there) lowers the confidence one step and says so. The price is not changed: a top roll, a corruption
    implicit or a 6-link can make a copy worth far more than poe.ninja's figure."""
    n, p = out.get("ninja_chaos"), out.get("suggested_chaos")
    if not n or not p or str(out.get("source", "")).startswith("poe.ninja"):
        return out
    it = (out.get("_ctx") or {}).get("it") or {}
    if it.get("version_some") or (it.get("name") in VARIES and it.get("version_rest")):
        return out   # poe.ninja's number is for ANY version of it: far apart is normal (Impossible Escape: 10c, Mind Over Matter 23 divine)
    hi, lo = max(n, p), min(n, p)
    if hi > NINJA_GAP * lo and hi - lo >= GAP_CHAOS:
        msg = "poe.ninja has this unique at %s (any rolls), this price is %s: check before listing" % (fmt(n, rate), fmt(p, rate))
        if out.get("confidence") == "High":
            out["confidence"] = "Medium"
            # the box has poe.ninja's price already (see add_ninja): the warning joins that note, first, instead of giving it twice
            notes = (out.get("notes") or "").split("; ")
            own = next((x for x in notes if x.startswith("poe.ninja: ")), None)
            out["notes"] = "; ".join(x for x in [own + " - far from this price, so check before listing" if own else msg] + [x for x in notes if x != own] if x)
        else:
            out["confidence"] = "Low"
            out["low_conf"] = "; ".join(x for x in (out.get("low_conf"), msg) if x)
    return out


def fmt(c, rate):
    return "%g div" % round(c / rate, 2) if c >= rate else "%gc" % round(c)


_exchange_cache = {}   # (league, type) -> (time, poe.ninja exchange overview)
EXCHANGE_TYPES = ("Currency", "Fragment", "DivinationCard", "Essence", "Fossil", "Resonator", "Scarab", "Oil", "DeliriumOrb", "Omen", "Tattoo", "Artifact",
                  "Runegraft", "AllflameEmber", "Astrolabe")


def exchange_price(text, league, rate):
    """Divination cards and currency: poe.ninja's exchange price x stack size."""
    lines = [l.strip() for l in text.splitlines() if l.strip()]
    i = next(n for n, l in enumerate(lines) if l.startswith("Rarity:"))
    name = lines[i + 1]
    st = next((re.search(r"Stack Size:\s*([\d,]+)", l) for l in lines if l.startswith("Stack Size:")), None)
    stack = int(st.group(1).replace(",", "")) if st else 1
    out = {"name": name, "base": "stack of %d" % stack, "listings": [], "total": 0, "summary": "poe.ninja exchange price", "level": "poe.ninja",
           "ignored": [], "unmatched": [], "dead": [], "left_out": [], "_text": text}
    for typ in EXCHANGE_TYPES:
        # kept 30 minutes per league and type, as ninja_lines does: a currency check made up to 12 requests every time
        # (eleventh review, 2026-12-11)
        hit = _exchange_cache.get((league, typ))
        if hit and time.time() - hit[0] < 1800:
            d = hit[1]
        else:
            try:
                req = urllib.request.Request("https://poe.ninja/poe1/api/economy/exchange/current/overview?league=%s&type=%s" % (urllib.parse.quote(league), typ),
                                             headers={"User-Agent": base.UA, "Accept": "application/json"})
                with urllib.request.urlopen(req, timeout=15) as r:
                    d = json.load(r)
            except Exception:
                # poe.ninja down: remember the failure for 2 minutes, so the next checks don't wait 12 x 15 s again (twelfth review)
                _exchange_cache[(league, typ)] = (time.time() - 1800 + 120, {})
                continue
            _exchange_cache[(league, typ)] = (time.time(), d)
        item = next((x for x in d.get("items", []) if x.get("name") == name), None)
        if not item:
            continue
        line = next((x for x in d.get("lines", []) if x.get("id") == item.get("id")), None)
        if not line or line.get("primaryValue") is None:
            continue
        each = line["primaryValue"]
        worth = round(each * stack, 1) if each * stack >= 0.1 else each * stack
        out.update(suggested_chaos=worth, fair_chaos=worth, source="poe.ninja exchange price",
                   notes="%s each x %d" % (fmt(each, rate) if each >= 10 else "%gc" % round(each, 1 if each >= 1 else 3), stack),
                   confidence="Medium", low_conf="", link="https://poe.ninja/poe1/economy/%s" % base.ninja_slug(league))
        return out
    out["suggested_chaos"] = None
    return out


# ------------------------------------------------------------------------------------------------------------- Viscera (3.30)
# Wickerman body parts ("Item Class: Viscera"): no rarity, a slot line (Torso / Head / Arm / Leg) and fixed implicit mods. The trade site
# lists them by base type ("Elemental Essence"); the tier word in the name ("Lesser ...") is not a type there, so listings are kept only
# when their name is exactly mine. Each roll is searched from mine up to mine +1 (your request, 2026-12-10; was -1 / +1 on 2026-12-09)
# and the listings are shown per roll.
VISCERA_STEP = 1
_viscera_types, _cur_rates = [], {}


def viscera_types():
    if not _viscera_types:
        g = next((g for g in base.call("GET", "/api/trade/data/items")["result"] if g.get("id") == "viscera"), {"entries": []})
        _viscera_types.extend(sorted({e["type"] for e in g["entries"] if e.get("type")}, key=len, reverse=True))
    return _viscera_types


def currency_chaos(league):
    """{trade currency id: chaos each} from poe.ninja (cheap items are often listed in alch / alt / ...); read again after 30 minutes."""
    hit = _cur_rates.get(league)
    if hit and time.time() - hit[0] < 1800:
        return hit[1]
    rates = {"chaos": 1.0}
    try:
        req = urllib.request.Request("https://poe.ninja/poe1/api/economy/exchange/current/overview?league=%s&type=Currency" % urllib.parse.quote(league),
                                     headers={"User-Agent": base.UA, "Accept": "application/json"})
        with urllib.request.urlopen(req, timeout=15) as r:
            d = json.load(r)
        for line in d.get("lines", []):
            if line.get("id") and line.get("primaryValue"):
                rates[line["id"]] = float(line["primaryValue"])
    except Exception:
        _cur_rates[league] = (time.time() - 1680, rates)   # tried again in 2 minutes
        return rates
    _cur_rates[league] = (time.time(), rates)
    return rates


def any_to_chaos(price, rate, league):
    if price.get("currency") == "divine":
        return price["amount"] * rate
    each = currency_chaos(league).get(price.get("currency"))
    return price["amount"] * each if each else None


_vstats = {}
NUM = r"\d+(?:\.\d+)?"


def viscera_stats():
    """(stat text, type) -> (id, mask): every implicit / explicit stat, two-line ones too (load_stats skips those: Greater Golemic Stone),
    plus a version with every number as '#' whose mask marks which numbers are real values ("for 4 seconds" is fixed text)."""
    if not _vstats:
        for g in base.call("GET", "/api/trade/data/stats")["result"]:
            for e in g["entries"]:
                if e["type"] not in ("implicit", "explicit") or "|" in e["id"]:
                    continue
                t = " ".join(e["text"].split()).lower()
                toks = re.findall("#|" + NUM, t)
                _vstats.setdefault((t, e["type"]), (e["id"], [x == "#" for x in toks]))
                if any(x != "#" for x in toks):
                    _vstats.setdefault((re.sub(NUM, "#", t), e["type"]), (e["id"], [x == "#" for x in toks]))
    return _vstats


def viscera_mod_groups(text):
    """The item's mods as lists of lines: a whole { ... } block in an advanced copy (a mod can span two lines), each '(implicit)' line
    in a plain copy (joined with the next ones when no single line is a stat)."""
    groups, cur, adv = [], None, "{ " in text
    for raw in text.splitlines():
        l = raw.strip()
        if adv:
            if l.startswith("{") or l.startswith("--"):
                if cur:
                    groups.append(cur)
                cur = [] if l.startswith("{") else None
            elif cur is not None and l and not l.startswith("("):
                cur.append(l)
        else:
            m = re.match(r"^(.*) \((implicit|fractured|crafted)\)$", l)
            if m:
                groups.append([m.group(1)])
    if cur:
        groups.append(cur)
    if not adv:   # plain copy: a two-line mod comes as two '(implicit)' lines
        out, i = [], 0
        while i < len(groups):
            for n in (1, 2, 3):
                if viscera_match(sum(groups[i:i + n], [])) or i + n >= len(groups):
                    out.append(sum(groups[i:i + n], []))
                    i += n
                    break
        groups = out
    return groups


def viscera_match(lines):
    """One mod's lines -> (stat id, its rolled values, mask over all numbers in the text) or None."""
    s = viscera_stats()
    t = re.sub(r"\s+— Unscalable Value$", "", " ".join(lines)).strip()
    rolled = [float(m.group(1)) for m in re.finditer(r"(%s)\(-?%s--?%s\)" % (NUM, NUM, NUM), t)]
    if rolled:   # advanced copy: "17(15-20)%" is a roll, a bare "4" is fixed text
        tmpl = re.sub(r"%s\(-?%s--?%s\)" % (NUM, NUM, NUM), "#", t).lower()
        for ty in ("implicit", "explicit"):
            hit = s.get((tmpl, ty))
            if hit:
                return hit[0], rolled, hit[1]
    plain = re.sub(r"\(-?%s--?%s\)" % (NUM, NUM), "", t)
    nums = [float(x) for x in re.findall(NUM, plain)]
    for ty in ("implicit", "explicit"):
        hit = s.get((re.sub(NUM, "#", plain).lower(), ty))
        if hit:
            mask = hit[1] if len(hit[1]) == len(nums) else [True] * len(nums)
            return hit[0], [x for x, keep in zip(nums, mask) if keep], mask
    return None


def viscera_check(text, league, rate, me=""):
    lines = [l.strip() for l in text.splitlines() if l.strip()]
    i = next(n for n, l in enumerate(lines) if l.startswith("Item Class:"))
    name = next(l for l in lines[i + 1:] if not l.startswith("Rarity:"))
    after = lines[lines.index(name) + 1:]
    slot = after[1] if len(after) > 1 and after[0].startswith("--") and not after[1].startswith("--") else ""
    ilvl = next((l.split(":", 1)[1].strip() for l in lines if l.startswith("Item Level:")), "?")
    btype = next((t for t in viscera_types() if name == t or name.endswith(" " + t)), name)
    rolls, stats, unmatched = [], [], []
    for group in viscera_mod_groups(text):
        found = viscera_match(group)
        if not found:
            unmatched.append(" ".join(group))
            continue
        sid, vals, mask = found
        if not vals:   # a fixed mod (Greater Captain's Leg: "Ignore all Movement Penalties from Armour"): it must be there
            stats.append({"id": sid})
            continue
        v = sum(vals) / len(vals)
        stats.append({"id": sid, "value": {"min": v, "max": v + VISCERA_STEP}})
        rolls.append((mask, v))
    q = {"status": {"option": "securable"}, "type": btype, "stats": [{"type": "and", "filters": stats}],
         "filters": {"type_filters": {"filters": {"category": {"option": "viscera"}}}}}
    res = base.call("POST", "/api/trade/search/" + urllib.parse.quote(league), {"query": q, "sort": {"price": "asc"}})
    mine = {a.strip().lower() for a in me.split(",") if a.strip()}
    now, listings = datetime.now(timezone.utc), []
    ids = res.get("result", [])[:20]
    for k in range(0, len(ids), 10):
        for r in base.call("GET", "/api/trade/fetch/%s?query=%s" % (",".join(ids[k:k + 10]), res["id"]))["result"]:
            lst, item = r.get("listing") or {}, r.get("item") or {}
            if not lst.get("price") or (lst.get("account") or {}).get("name", "").lower() in mine or item.get("typeLine") != name:
                continue
            c = any_to_chaos(lst["price"], rate, league)
            if c is None:
                continue
            first = next(iter((item.get("implicitMods") or []) + (item.get("explicitMods") or [])), None)
            desc = first.get("description", "") if isinstance(first, dict) else str(first or "")
            nums = [float(x) for x in re.findall(r"\d+(?:\.\d+)?", desc)]
            if not rolls:   # only fixed mods: no roll to compare ("in the past 2 seconds" is not one)
                nums = []
            elif len(rolls[0][0]) == len(nums):   # only the rolled numbers ("17% ... for 4 seconds": the 17)
                nums = [x for x, keep in zip(nums, rolls[0][0]) if keep]
            cur = lst["price"]["currency"]
            shown = None if cur in ("chaos", "divine") else "%g %s (%.2gc)" % (lst["price"]["amount"], cur, c)
            listings.append({"text": "%g %s" % (lst["price"]["amount"], cur), "chaos": c, "shown": shown,
                             "roll": sum(nums) / len(nums) if nums else None, "instant": "fee" in lst,
                             "age_days": (now - datetime.fromisoformat(lst["indexed"].replace("Z", "+00:00"))).days})
    listings.sort(key=lambda l: l["chaos"])
    my = rolls[0][1] if rolls else None
    # no numbered mod (only fixed ones): every listing of the same name is the same item
    same = listings if my is None else [l for l in listings if l["roll"] is not None and abs(l["roll"] - my) < 0.5]
    pick = same if len(same) >= 2 else listings
    for l in pick[:3]:
        l["used"] = True
    for l in listings:
        d = None if my is None or l["roll"] is None else l["roll"] - my
        l["note"] = "%g%% roll (%s)" % (l["roll"], "same as yours" if d is not None and abs(d) < 0.5 else "%+g" % d) if l["roll"] is not None else ""
    out = {"name": name, "base": "%s Viscera, item level %s" % (slot or "?", ilvl), "listings": listings, "total": res.get("total", 0),
           "summary": "%s, roll %s" % (name, ", ".join("%g-%g" % (v, v + VISCERA_STEP) for _, v in rolls) or "fixed, same mods"),
           "level": "viscera", "ignored": [], "unmatched": unmatched, "dead": [], "left_out": [], "_text": text,
           "link": "https://www.pathofexile.com/trade/search/%s/%s" % (urllib.parse.quote(league), res.get("id", ""))}
    if not pick:
        out["suggested_chaos"] = None
        return out
    # the cheapest with my roll (the search only finds my roll or up to VISCERA_STEP better): every listing is instant buyout, so a
    # buyer takes it before mine (your report, 2026-12-17: 90c - the middle of 80 / 90 / 90 - while one at 14% was 80c)
    for l in pick[1:3]:
        l.pop("used", None)
    out["suggested_chaos"] = round(pick[0]["chaos"], 2)
    # a BETTER roll listed for less caps mine (Calcified Leg 47%: 1c, while 48% sold for 0.11c)
    better = [l for l in listings if my is not None and l["roll"] is not None and l["roll"] > my + 0.5]
    capped = bool(better) and better[0]["chaos"] < out["suggested_chaos"]
    if capped:
        out["suggested_chaos"] = round(better[0]["chaos"], 2)
        for l in listings:
            l.pop("used", None)
        better[0]["used"] = True
    by_roll = {}
    for l in listings:
        if l["roll"] is not None:
            by_roll.setdefault(l["roll"], []).append(l["chaos"])
    out["notes"] = "cheapest per roll: " + ", ".join("%g%%: %s (%d)" % (r, fmt(min(cs), rate) if min(cs) >= 1 else "%.2gc" % min(cs), len(cs))
                                                    for r, cs in sorted(by_roll.items())) if by_roll else ""
    out["source"] = ("a better roll is listed for this" if capped else "the cheapest with your roll" if pick is same
                     else "the cheapest with your roll or up to +%d above (fewer than 2 at yours)" % VISCERA_STEP)
    out["confidence"] = "High" if len(same) >= 5 else "Medium" if len(same) >= 2 else "Low"
    out["low_conf"] = "" if len(same) >= 2 else "fewer than 2 listed with exactly your roll"
    return out


# ------------------------------------------------------------------------------------------------------------- overlay hooks
def check(text, league, *args, **kwargs):
    """Price check for the overlay: check(text, league, rate, accounts); logged, and put on the watch list for `track`."""
    t0 = time.time()
    try:
        out = _check(text, league, *args, **kwargs)
    except Exception as e:
        _log({"kind": "error", "error": str(e), "league": league, "item": text[:4000]})
        raise
    _log({"kind": "price", "name": out.get("name"), "base": out.get("base"), "price": out.get("suggested_chaos"), "confidence": out.get("confidence"),
          "summary": out.get("summary"), "level": out.get("level"), "notes": out.get("notes"), "tip": out.get("tip"), "low_conf": out.get("low_conf"),
          "seconds": round(time.time() - t0, 1), "item": text[:4000],
          "keys": out.pop("_keys", None), "role": out.get("role"), "fetched": _compact(out.pop("_fetched", None))})
    w = out.pop("_watch", None)
    if w and out.get("suggested_chaos") is not None:
        _watch_add({"time": _now(), "league": league, "name": out["name"], "price": out["suggested_chaos"], "query": w["query"], "seen": w["seen"]})
    return out


def craftable(out):
    """Is there anything for `advise` to check? (the box's Craft button): a free prefix / suffix, or fewer than 6 links."""
    it = (out.get("_ctx") or {}).get("it")
    if not it or out.get("suggested_chaos") is None or it.get("corrupted") or it.get("mirrored"):
        return False
    if it["class"] in base.LINK_CLASSES and it.get("links", 0) < 6 and (it["rarity"] == "Rare" or it.get("sockets")):
        return True   # (Kaom's Heart has no sockets)
    return bool(it["rarity"] == "Rare" and base.craft_group(it["class"]) and it.get("headers") and not it.get("crafted_n")
                and (it["prefixes"] < 3 or it["suffixes"] < 3))


def advise(out, league, *args, **kwargs):
    """Craft advice (Ctrl+F), logged: see _advise."""
    t0 = time.time()
    try:
        adv = _advise(out, league, *args, **kwargs)
    except Exception as e:
        _log({"kind": "craft_error", "error": str(e), "name": out.get("name")})
        raise
    _log({"kind": "craft", "name": out.get("name"), "base_price": adv.get("base"), "searches": adv.get("searches"),
          "links": {k: v for k, v in (adv.get("links") or {}).items() if k != "link"},
          "crafts": [{k: c.get(k) for k in ("label", "price", "cost", "net", "n", "total")} for c in adv.get("crafts", [])], "untested": adv.get("untested"),
          "notes": adv.get("notes"), "seconds": round(time.time() - t0, 1)})
    return adv


def _now():
    return datetime.now().isoformat(timespec="seconds")


def _compact(fetched):
    """The listings a check looked at, small: step (search number, or "ceiling"), price in chaos, how much worse / better than
    mine, age in days, the marks pricing gave it, and its stats ("m" / "x", once per listing), so a change to the weights or the
    comparison can be replayed on real listings (reviewer, 2026-12-25). No seller names. About 10 KB per check."""
    if not fetched:
        return None
    rows, seen, have = [], set(), set()
    for step, l in fetched:
        if (step, l.get("id")) in seen:
            continue
        seen.add((step, l.get("id")))
        # "i": a short piece of the listing id (an opaque hash, no seller name), so a replay counts a listing found in several
        # searches once
        r = {"i": str(l.get("id", ""))[:10], "s": step, "c": round(l["chaos"], 2), "a": l.get("age_days")}
        if "worse" in l:
            r["w"], r["b"] = round(l["worse"], 2), round(l["better"], 2)
        # u used, m close match, x capped it, g as good as mine (sets the price), v lacks a top-tier stat of mine (old lines: t bait)
        f = "".join(c for k, c in (("used", "u"), ("close", "m"), ("cap", "x"), ("match", "g"), ("lacks_top", "v")) if l.get(k))
        if f:
            r["f"] = f
        li = l.get("_li")
        if li and l.get("id") not in have:
            have.add(l.get("id"))
            r["m"] = [list(x) for x in li["lines"]]
            if li["ext"]:
                r["x"] = li["ext"]
        rows.append(r)
    return rows


def _log(ev):
    """One line of JSON per check (rotated at 30 MB). Never breaks a check. Nothing is written when KEEP_LOG is off (the public file)."""
    if not KEEP_LOG:
        return
    try:
        if os.path.exists(LOG_PATH) and os.path.getsize(LOG_PATH) > 30000000:
            os.replace(LOG_PATH, LOG_PATH + ".old")
        ev["time"] = _now()
        with open(LOG_PATH, "a", encoding="utf-8") as f:
            f.write(json.dumps(ev, ensure_ascii=False) + "\n")
    except Exception:
        pass


@contextlib.contextmanager
def _locked(path):
    """One writer at a time for a file shared by the two overlays (two processes): a lock file next to it. Waits up to 3 s, removes
    a lock left behind by a crash (older than 15 s), and then goes ahead anyway rather than lose the write."""
    lock, got = path + ".lock", False
    for _ in range(30):
        try:
            os.close(os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY))
            got = True
            break
        except FileExistsError:
            try:
                if time.time() - os.path.getmtime(lock) > 15:
                    os.remove(lock)
                    continue
            except OSError:
                pass
            time.sleep(0.1)
        except OSError:
            break
    try:
        yield
    finally:
        if got:
            try:
                os.remove(lock)
            except OSError:
                pass


def _write_json(path, data):
    """Write to a temporary file, then swap it in: a crash or a second writer never leaves a half-written file."""
    tmp = "%s.%d.tmp" % (path, os.getpid())
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f)
    base.swap_in(tmp, path)


def _watch_add(entry):
    if not KEEP_LOG:
        return
    try:
        with _locked(WATCH_PATH):
            w = json.load(open(WATCH_PATH, encoding="utf-8")) if os.path.exists(WATCH_PATH) else []
            # the same search twice says nothing new and costs a search a day: a repeat within a day is skipped (the first one's 14
            # days go on), a later one replaces it
            same = [e for e in w if e["query"] == entry["query"] and e["league"] == entry["league"]]
            if any((datetime.fromisoformat(entry["time"]) - datetime.fromisoformat(e["time"])).days < 1 for e in same):
                return
            _write_json(WATCH_PATH, ([e for e in w if not any(e is s for s in same)] + [entry])[-300:])
    except Exception as e:
        print("Watch list not updated (%s) - the price itself is fine" % e)


# ------------------------------------------------------------------------------------------------------------- 5. testing
def searches_recently(seconds):
    """Trade searches made in the last `seconds` by any of the programs (the shared rate record)."""
    try:
        base._rl_load()
        st = base._rl.get("search") or {}
        now = time.time()
        return len([t for t in st.get("times", []) if now - t < seconds])
    except Exception:
        return 99   # unknown: count it as busy


def warm_prices(league):
    """Read poe.ninja's unique prices again before they are 30 minutes old (the overlay does it in the background)."""
    base.ninja_warm(league, max_age=1200)


def track_due():
    """How many watched searches are waiting to be re-run (see track)."""
    try:
        w = json.load(open(WATCH_PATH, encoding="utf-8"))
    except Exception:
        return 0
    now = datetime.now()
    return len([e for e in w if 1 <= (now - datetime.fromisoformat(e["time"])).days <= 14
                and (not e.get("tracked") or (now - datetime.fromisoformat(e["tracked"])).days >= 1) and e.get("seen")])


def still_gone(listings, rate=None):
    """Those of the listings the trade site no longer has (fetched by id, 10 per request; no search). The others get today's price."""
    out = []
    for i in range(0, len(listings), 10):
        part = listings[i:i + 10]
        res = base.call("GET", "/api/trade/fetch/" + ",".join(s["id"] for s in part))["result"]
        if len(res) != len(part):
            raise RuntimeError("the trade site answered for %d of %d listings" % (len(res), len(part)))
        for s, r in zip(part, res):
            if r is None or r.get("gone"):
                out.append(s)
            elif rate and (r.get("listing") or {}).get("price"):
                s["chaos"] = base.to_chaos(r["listing"]["price"], rate) or s["chaos"]
    return out


def bad_entry(ex):
    """The site refuses this one search (its league ended...), not a limit, a block or a lost connection: go on with the next one."""
    return bool(re.search(r"returned HTTP 4(?!03|29)|the trade site answered for", str(ex)))


def track(max_searches=8, pause=40, quiet=False):   # 40 s: 8 searches over ~5 min, not 2.5 (your ~8 / 5 min limit)
    """Re-run watched searches (oldest first, checked 1-14 days ago, each at most once a day). Listings seen before that are gone now
    were most likely bought: recorded with their price in engine_sales.jsonl. Paced; stops on any rate-limit message.
    Returns how many searches it ran. The overlay runs it one search at a time in the background (see sales_loop)."""
    if not os.path.exists(WATCH_PATH):
        if not quiet:
            print("nothing watched yet - price some items with the engine first")
        return 0
    w = json.load(open(WATCH_PATH, encoding="utf-8"))
    now = datetime.now()
    todo = [e for e in w if 1 <= (now - datetime.fromisoformat(e["time"])).days <= 14
            and (not e.get("tracked") or (now - datetime.fromisoformat(e["tracked"])).days >= 1) and e.get("seen")]
    todo.sort(key=lambda e: e.get("tracked") or e["time"])
    done, changed = 0, {}
    for e in todo[:max_searches]:
        try:
            res = base.call("POST", "/api/trade/search/" + urllib.parse.quote(e["league"]), {"query": e["query"], "sort": {"price": "asc"}})
        except Exception as ex:
            if not quiet:
                print("stopped:", ex)
            if bad_entry(ex):
                e["tracked"] = _now()   # not again today: it stayed first in line and blocked all the others (reviewer, 2026-12-25)
                changed[(e["time"], e["name"])] = e
                done += 1
                continue
            break
        live = set(res.get("result", []))
        # not in the search any more = sold, taken down, or only repriced off the end of its 100 results: 9 in 10 "sales" came from
        # such searches (reviewer, 2026-12-25). So the site is asked about each: it says "gone" (or nothing) for one that is
        missing = [s for s in e["seen"] if s["id"] not in live]
        try:
            gone = still_gone(missing, saved_rate(e["league"]))
        except Exception as ex:
            if not quiet:
                print("stopped:", ex)
            if bad_entry(ex):
                e["tracked"] = _now()
                changed[(e["time"], e["name"])] = e
                done += 1
                continue
            break   # nothing recorded: this search is looked at again later
        for s in gone:
            with open(SALES_PATH, "a", encoding="utf-8") as f:
                f.write(json.dumps(dict({"time": _now(), "name": e["name"], "checked": e["time"], "predicted": e["price"], "gone_chaos": s["chaos"],
                                         "id": s["id"][:10], "asked": True}, **({"w": s["w"], "b": s["b"]} if "w" in s else {}))) + "\n")
        e["seen"] = [s for s in e["seen"] if not any(s is g for g in gone)]
        e["tracked"] = _now()
        changed[(e["time"], e["name"])] = e
        done += 1
        if not quiet:
            print("%s: %d of the listings seen are gone" % (e["name"], len(gone)))
        if pause and done < min(max_searches, len(todo)):
            time.sleep(pause)
    # tracking takes minutes: read the list again and update only the entries tracked, so checks priced meanwhile are not lost
    with _locked(WATCH_PATH):
        w = json.load(open(WATCH_PATH, encoding="utf-8"))
        _write_json(WATCH_PATH, [changed.get((e["time"], e["name"]), e) for e in w])
    if not quiet:
        print("tracked %d searches" % done)
    return done


def evaluate():
    """Score past engine prices against what disappeared from the market afterwards (a sold-price stand-in)."""
    if not os.path.exists(SALES_PATH):
        print("no disappeared listings recorded yet - run `track` on later days")
        return
    by, old = defaultdict(list), 0
    for l in open(SALES_PATH, encoding="utf-8"):
        r = json.loads(l)
        if r.get("asked"):
            by[(r["name"], r["checked"])].append(r)
        else:
            old += 1   # recorded before 2026-12-25: may only have been repriced (see track)
    if old:
        print("%d older records left out: those listings may not have been gone\n" % old)
    # how each gone listing compared with mine: recorded with it since 1.0.40, else looked up in the price log (same check time,
    # listing id prefix). Rows from before ids were recorded can't be matched: they count only in the "all" line.
    cmp = {}
    if os.path.exists(LOG_PATH):
        for l in open(LOG_PATH, encoding="utf-8"):
            try:
                r = json.loads(l)
            except ValueError:
                continue
            if r.get("fetched"):
                cmp[(r.get("name"), r.get("time"))] = {f["i"]: (f.get("w"), f.get("b")) for f in r["fetched"] if "i" in f}

    def close_value(r):
        """The gone listing's price as a price for MY item, or None when it isn't close to mine. Uniques / no comparison
        (no w): the search itself was "like yours", so the price as listed."""
        if "id" not in r:
            return None
        if "w" in r:
            w, b = r["w"], r["b"]
        else:
            m = cmp.get((r["name"], r["checked"]))
            if m is None or r["id"] not in m:
                return None   # not in the log: can't tell how it compared
            w, b = m[r["id"]]
        if w is None:
            return r["gone_chaos"]
        if w > CLOSE or b > CLOSE:
            return None
        return r["gone_chaos"] / max(0.5, 1 - w + b)   # 10% weaker at 9c: ~10c for mine

    def score(rows_by, label, show):
        good = high = lowc = 0
        ratios = []
        for (name, checked), rs in rows_by.items():
            vals = [v for v in rs if v is not None]
            if not vals:
                continue
            sold = statistics.median(vals)
            pred = by[(name, checked)][0]["predicted"]
            x = pred / sold if sold and pred is not None else None
            if x is None:
                continue
            ratios.append(x)
            good += 0.7 <= x <= 1.3
            high += x > 1.3
            lowc += x < 0.7
            if show:
                print("%-28s engine %-8s gone at %-8s ratio %.2f  (%d gone)" % (name[:28], pred, round(sold, 1), x, len(vals)))
        if ratios:
            print("%s - items %d: within +-30%% %d, too high %d, too low %d, median ratio %.2f"
                  % (label, len(ratios), good, high, lowc, statistics.median(ratios)))
        else:
            print("%s - none yet" % label)

    score({k: [r["gone_chaos"] for r in rs] for k, rs in by.items()}, "ALL gone listings (also far better / worse ones)", False)
    print("\nonly gone listings CLOSE to yours (at most %d%% weaker / better), priced for your item:" % round(CLOSE * 100))
    score({k: [close_value(r) for r in rs] for k, rs in by.items()}, "CLOSE gone listings", True)


def pseudo_check(league):
    """One search to see how the trade site counts total life (with or without Strength / 2) - sets LIFE_FROM_STR by hand."""
    load_stats()
    q = {"status": {"option": "securable"}, "stats": [{"type": "and", "filters": [{"id": "pseudo.pseudo_total_life", "value": {"min": 60}},
                                                                                   {"id": "explicit.stat_4080418644", "value": {"min": 30}}]}],
         "filters": {"type_filters": {"filters": {"category": {"option": "accessory.ring"}}}}}
    res = base.call("POST", "/api/trade/search/" + urllib.parse.quote(league), {"query": q, "sort": {"price": "asc"}})
    for r in base.call("GET", "/api/trade/fetch/%s?query=%s" % (",".join(res["result"][:3]), res["id"]))["result"]:
        it = r["item"]
        print([d.get("description") if isinstance(d, dict) else d for d in (it.get("implicitMods") or []) + (it.get("explicitMods") or [])])
    print("If a ring above has less than 60 life but 60+ counting Strength / 2, LIFE_FROM_STR must be True.")


def cli():
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    try:
        ACCOUNTS = json.load(open(os.path.join(HERE, "poe_overlay_config.json"), encoding="utf-8")).get("accounts", "")
    except Exception:
        ACCOUNTS = ""
    if cmd == "price" and len(sys.argv) > 2:
        lg = detect_league(ACCOUNTS)[0]
        r = get_chaos_per_divine(lg) or saved_rate(lg)
        if not r:
            sys.exit("Could not read today's chaos-per-divine rate for %s and none is saved from before - try again in a minute" % lg)
        o = check(open(sys.argv[2], encoding="utf-8").read(), lg, r, ACCOUNTS)
        print(json.dumps({k: v for k, v in o.items() if not k.startswith("_")}, indent=1, ensure_ascii=False, default=str)[:6000])
        if "--craft" in sys.argv:
            print(json.dumps(advise(o, lg, r, ACCOUNTS), indent=1, ensure_ascii=False))
    elif cmd == "track":
        track(int(sys.argv[2]) if len(sys.argv) > 2 else 8)
    elif cmd == "eval":
        evaluate()
    elif cmd == "pseudo-check":
        pseudo_check(detect_league(ACCOUNTS)[0])
    else:
        print(__doc__)
'''


# ========================================================================================================================
# PART: poe_overlay  (was poe_overlay.py)
# ========================================================================================================================
_PARTS['poe_overlay'] = r'''#!/usr/bin/env python3
"""PoE price overlay for Windows. Hover over an item in game, press Ctrl+D, and a price box appears next to the mouse.

Needs: Python 3.8+ for Windows (the normal python.org installer, which includes tkinter). The price search is the engine part above.
Run:   py poe_prices.py             (keep the window open while you play; Ctrl+C in it to quit)
Game:  Path of Exile must run in "Windowed" or "Windowed Fullscreen" - an overlay can't draw over exclusive fullscreen.
Test the look without the game:  python poe_overlay.py --demo

Settings are in poe_overlay_config.json (created next to this file on first run).
"""
import ctypes, importlib.util, json, math, os, queue, re, sys, threading, time, webbrowser

HERE = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(HERE, "poe_overlay_config.json")
DEFAULTS = {
    "league": "auto",                 # "auto" = detect from your characters (or a fixed name like "Standard")
    "chaos_per_divine": 130,          # only used when auto_rate is off, or when no rate could ever be read (then the box says so)
    "accounts": "",                    # your account name(s), comma separated: your own listings are ignored
    "hotkey": "D",                    # pressed together with Ctrl
    "only_in_game": True,             # the hotkey works only while Path of Exile is the active window (False = everywhere)
    "auto_close_seconds": 60,
    "auto_rate": True,                # look up today's chaos-per-divine rate from the trade site; the last rate read is saved and used if a lookup fails
    "rate_refresh_minutes": 30,
    "craft_advisor": False,           # after the price, check which bench crafts / 6-link upgrade are worth doing (10-20 s, extra searches)
}

# the look (your picks from the mockups, 2026-12-25; the drawings are in mockups/)
BG, FG, DIM, GOLD, WARN = "#222a33", "#f3f3f5", "#a9b6c4", "#e9bd4f", "#f0b84a"
CELL, CELL_OVER, DARK, DASH, TIP = "#2f3a46", "#3d4c5c", "#151b22", "#7d8a99", "#f4c542"
EDGE = "#151b22"   # what the box's smooth outer edge fades to (it can't fade into the game: tkinter windows have no soft edges)
KEY = "#010203"    # this exact colour is see-through
KIND_COLOURS = {"Rare": "#f3d45c", "Unique": "#f0914c", "Gem": "#45d0c3", "Magic": "#93a5ff", "Currency": "#d3bd8c", "Divination Card": "#8fcdea"}
# the first one the PC has is used (they come with Windows, but a player may have removed one)
FONTS = {"price": ("Impact", "Segoe UI Black", "Arial Black"), "text": ("Franklin Gothic Medium", "Segoe UI Semibold", "Segoe UI"),
         "tab": ("Segoe UI Black", "Arial Black", "Segoe UI")}


# ---------------------------------------------------------------- formatting (no GUI, easy to test)
def fmt_price(c, rate):
    return "%.2f div (%dc)" % (c / rate, round(c)) if c >= rate else "%dc" % round(c) if c >= 1 else "%.2gc" % c


def ago(days):
    if days < 1:
        return "today"
    if days < 60:
        return "%d d ago" % days
    return "%d mo ago" % (days // 30)


def short_price(c, rate):
    """For the listings: "1.05 div", "40c"."""
    d = c / rate
    return ("%.2f" % d if d < 10 else "%.1f" % d).rstrip("0").rstrip(".") + " div" if d >= 1 else "%dc" % round(c) if c >= 1 else "%.2gc" % c


def item_kind(text):
    """"Rare", "Unique", "Gem"... for the tab: the item's rarity line, or its class for the items without one (Viscera)."""
    m = re.search(r"^Rarity:\s*(.+?)\s*$", text or "", re.M) or re.search(r"^Item Class:\s*(.+?)\s*$", text or "", re.M)
    return m.group(1) if m else ""


# ---- the wording of the stats: "102% increased Spell Critical Strike Chance" -> "Increased Spell Critical Strike Chance: 102%"
SMALL = {"to", "of", "with", "and", "or", "while", "you", "your", "per", "as", "on", "in", "the", "a", "an", "for", "are", "is", "when", "if", "from", "have", "at", "by", "during", "against"}
NUM = r"[+-]?\d+(?:\.\d+)?%?\+?(?: to \d+(?:\.\d+)?%?)?"


def title_case(s):
    w = s.split()
    return " ".join(x if i and x.lower() in SMALL else x[:1].upper() + x[1:] for i, x in enumerate(w))


def read_stat(s):
    """A stat as the box shows it: the wording first, then the value (display only, never for searching)."""
    r = _read(s)
    m = re.match(r"^(.*): ([^:]*?)((?: \([^()]*\))+)$", r, re.S)
    return m.group(1) + m.group(3) + ": " + m.group(2) if m else r


def _read(s):
    """'102% increased Spell Critical Strike Chance' -> 'Increased Spell Critical Strike Chance: 102%': always the wording, a colon, the value."""
    m = re.match(r"^(.*?)((?: \([^()]*\))*)$", s, re.S)
    core, tail = re.sub(r"\bcrit\b", "critical strike", m.group(1), flags=re.I).strip(), m.group(2)
    if re.fullmatch(r"\D+ \d+\+?(?: / \D+ \d+\+?)+", core):   # armour 263 / evasion 263
        q = [x.rsplit(" ", 1) for x in core.split(" / ")]; return " / ".join(title_case(a) for a, _ in q) + tail + ": " + " / ".join(b for _, b in q)
    who = ""
    for pat, name in ((r"^small passives grant: ", "Small Passives "), (r"^Added Small Passive Skills (?:have|grant:?) ", "Small Passives "), (r"^Minions (?:deal|have) ", "Minions "), (r"^(?=Minions )Minions ", "Minions ")):
        n = re.match(pat, core, re.I)
        if n:
            who, core = who + name, core[n.end():]
    if " / " in core:
        return " / ".join(who + _read(x) for x in core.split(" / ")) + tail
    m = re.match(r"^(.*?)(?:supported by |Grants )Level (\d+) (.+)$", core, re.I)
    if m: return who + ("Supported by " if "upported" in core else "Grants ") + title_case(m.group(3)) + ": Level " + m.group(2) + tail
    m = re.match(r"^(.*?) within (\d+) metres (.+)$", core, re.I)
    if m: return who + title_case(m.group(1) + " " + m.group(3)) + " within: " + m.group(2) + " metres" + tail
    m = re.match(r"^1 Added Passive Skill is (.+)$", core)
    if m: return who + "Added Passive Skill: " + m.group(1) + tail
    m = re.match(r"^2 Added Passive Skills are (.+)$", core)
    if m: return who + "Added " + title_case(m.group(1)) + ": 2" + tail
    m = re.match(r"^Regenerate (%s) (?:of )?(.+?) per second(.*)$" % NUM, core, re.I)
    if m: return who + title_case(m.group(2) + " regenerated per second" + m.group(3)) + ": " + m.group(1) + tail
    m = re.match(r"^Gain (%s) (?:of )?(.+?) (as|per|when|on|for|if|while) (.+)$" % NUM, core)
    if m: return who + title_case("%s gained %s %s" % (m.group(2), m.group(3), m.group(4))) + ": " + m.group(1) + tail
    skip = re.match(r"^With at least \d+ [^,]*, ", core, re.I)
    m = re.compile(r"(?<![\w.])%s(?![\w.])" % NUM).search(core, skip.end() if skip else 0)
    if not m: return who + title_case(core) + tail
    v, before, after = m.group(0), core[:m.start()].strip(), core[m.end():].strip()
    before = re.sub(r"^(Adds|Has)$", "", before)
    after = re.sub(r"^(to|of) ", "", after) if not before or v[0] == "+" else re.sub(r"^of ", "", after)
    if v[0] == "+" and not re.search(r"level", core, re.I): v = v[1:]
    return who + title_case((before + " " + after).strip()) + ": " + v + tail


def stat_text(s):
    try:
        return read_stat(s)
    except Exception:
        return s


def upper_first(s):
    return s if s.startswith("poe.ninja") else s[:1].upper() + s[1:]


WIDE_RANGE = 10   # a price range whose top is more than this many times its bottom shows only the bottom
NONE_CHEAPER = ("-", "none as good listed cheaper", "", True)   # (your call, 2026-12-25)


def build_content(out, rate, text=""):
    """Turn the price checker's result into what the overlay shows. text = the copied item (for the tab)."""
    c = {"title": out.get("name", ""), "base": upper_first(re.sub(r"^Gem: ", "", out.get("base", ""))), "main": "", "main_color": FG, "label": "",
         "notes": "", "rows": [], "link": out.get("link"), "tips": [], "kind": item_kind(out.get("_text") or text)}
    if c["base"] == c["title"]:
        c["base"] = ""
    if out.get("dead"):
        c["tips"].append(("Useless on this item type (not searched): " + "; ".join(out["dead"]), WARN))
    if out.get("tip"):
        c["tip"] = upper_first(out["tip"])
    summary = (out.get("summary") or "").replace("+-", "±")
    # the key stats in boxes, with their tier; one left out to find enough items says so. They replace the "Matched:" / "Left out"
    # lines; a summary that says something else (e.g. "any 4 of ...") stays
    if out.get("stats"):
        c["stats"] = [(stat_text(s + ("" if on else " (left out)")), ("T%d" % t) if t else "", on) for s, t, on in out["stats"]]
        if summary.startswith(", ".join(s for s, _, on in out["stats"] if on)):
            summary = ""
        summary = re.sub(r"^(any \d+) of: .*", r"\1 of these stats", summary, flags=re.S)
    if summary.strip().startswith("(roll quality"):   # no stat was searched: nothing in front of it
        summary = ""
    if summary.startswith("poe.ninja"):   # said next to the price
        summary = ""
    skip = [stat_text(x) for x in out.get("ignored", [])] + ["%s (no trade stat)" % x for x in out.get("unmatched", [])]
    if skip:
        c["not_searched"] = "Not searched: " + ", ".join(skip)
    # notes, without the everyday "priced as an attack / spell / minion item" and the gem's "poe.ninja variant", said next to the
    # price. The log keeps them for testing (your call, 2026-12-11)
    notes = [n for n in (out.get("notes") or "").split("; ") if n and not n.startswith(("priced as a", "poe.ninja variant"))]
    loud = [n for n in notes if n.startswith(("your league could not", "today's divine rate", "a mod on this item could not"))]   # the price itself may be wrong
    if loud:
        c["warn"] = "; ".join(upper_first(n) for n in loud)
    c["notes"] = upper_first("; ".join(n for n in notes if n not in loud))
    if out.get("suggested_chaos") is None:
        c["main"], c["main_color"], c["label"] = "No close matches", WARN, "Price this one manually"
        steps = [label.replace("+-", "±") for label, _ in out.get("searches", [])]
        c["tips"] += [("Searched: " + "; ".join(steps), DIM)] if steps else []
        c["summary"] = "Searched: " + summary if summary and not c.get("stats") else ""
        return c
    c["main"], mine = fmt_price(out["suggested_chaos"], rate), out["suggested_chaos"]
    if out.get("range_chaos"):   # a key stat was left out: floor (items without it) - roof (items as good or better on everything)
        mine, top = out["range_chaos"]
        if top > WIDE_RANGE * mine:   # "2c - 1 div" says nothing (Carrion Noose, your call 2026-12-25): the dear one is still in the rows
            c["main"] = "at least " + fmt_price(mine, rate)
        else:
            c["main"] = "%s - %s" % (short_price(mine, rate), short_price(top, rate))
    elif out.get("at_least"):   # only weaker items listed: a floor, nothing as good or better to set the top
        c["main"] = "at least " + c["main"]
    total = out.get("total", 0)
    c["side"] = "%d similar listed" % total
    # the line under the price: only when something is unusual (a better item caps it, only weaker ones are listed, poe.ninja).
    # The everyday "middle of the 3 cheapest ..." is not shown - you know how it works (your call, 2026-12-11)
    c["label"] = ""
    if out.get("at_least"):
        c["label"] = "only weaker items are listed"
    elif any(l.get("cap") for l in out.get("listings", [])):
        c["label"] = "under a better item's price"
    src = out.get("source") or ""
    if src and not src.startswith(("middle of the 3 cheapest", "the cheapest of only", "judged from", "the cheapest listed as good")):
        c["label"] = src   # the engine's own wording for the unusual cases (capped / at least / poe.ninja / viscera rolls)
    if src.startswith("poe.ninja"):
        c["side"] = "%d listed on poe.ninja" % total if total else ""   # (currency: poe.ninja gives no number)
    if c["label"] == "poe.ninja price":   # said next to the price
        c["label"] = ""
    if summary.startswith("nothing listed has all your"):   # said once: the price is a range or "at least", the rows show the weaker ones
        c["label"], summary = summary, ""
    if summary.startswith("only weaker or clearly better ones") and "only weaker" in c["label"]:   # the line under the price says it
        summary = ""
    # not said, the rows and the "yours" line show it (your call, 2026-12-25: this area was too busy): the better item that mine is
    # priced under, and "20 listed as good as yours ...", a second count next to "6 similar listed". The log keeps the count
    if re.match(r"(capped |set )?under a (clearly better item|better item|jewel with higher rolls)", c["label"]):
        c["label"] = ""
    if re.match(r"\d+ listed (as good as|close to) yours", summary):
        summary = ""
    c["label"] = upper_first(c["label"])
    c["summary"] = upper_first(summary)
    # no High / Medium / Low badge or "LOW CONFIDENCE" line (your rule, 2026-12-10): the listings below already show which are
    # better, close or weaker than yours. The confidence is still worked out and logged (engine_price_log.jsonl) for testing.
    # the 10 cheapest, plus always the ones the price comes from or is capped by (10 cheaper weaker items pushed the as-good
    # listing that set the price out of the box: bug hunt, 2026-12-11)
    priced = [l for l in out.get("listings", []) if l.get("chaos") is not None]
    rows = sorted(priced, key=lambda l: l["chaos"])[:10]
    keep = lambda l: bool(l.get("used") or l.get("match") or l.get("cap"))
    rows += [l for l in priced if keep(l) and not any(l is r for r in rows)]
    # no "sets the price" / "yours is priced under it" wording in the box (your call, 2026-12-18): the row says what the listing
    # is, not what it did to the price (the log keeps the full note)
    unset = lambda s: re.sub(r"(:\s*)?(it )?sets the price|:\s*yours (is priced one step under it|can't go lower|goes under it)", "", s).strip(" :,")
    tag = lambda l: unset(l["note"] if l.get("note") else "better: %s" % l.get("why", "more mods") if l.get("cap")
                     else "better: %s" % (l.get("why") or "more mods") if l.get("more_mods")
                     else "close match" if l.get("close")
                     # (your call, 2026-12-18) a listing worse than mine says so, the same way a better one does ("better: ...")
                     else "worse: about %d%% weaker than yours" % l["weaker"] if l.get("weaker")
                     else ("worse than yours" if 1 - l["worse"] + l["better"] < 1 else "without one of your stats") if l.get("lacks_top")
                     else "worse: about %d%% weaker than yours" % round(l["worse"] * 100) if (l.get("worse") or 0) > 0.05
                     else "")   # (every search is instant buyout: no "in person" listings any more)
    def said(l):   # shorter: "worse: about 25% weaker than yours" -> "about 25% weaker than yours"
        s = re.sub(r"^worse: ", "", tag(l))
        s = re.sub(r"^better than yours \((about \d+% better)\)$", r"\1 than yours", s)
        return re.sub(r"^better than yours: the most", "better: the most", s)
    worse = lambda l: not l.get("cap") and tag(l).startswith(("worse", "without one"))
    rows.sort(key=lambda l: (l["chaos"], not worse(l)))
    c["rows"] = [(l["shown"] if l.get("shown") else short_price(l["chaos"], rate), said(l), ago(l.get("age_days", 0)), keep(l)) for l in rows]
    # where the gold "yours" line goes: under the cheaper listings, and under the worse ones asking the same
    if rows:
        c["yours"] = sum(1 for l in rows if l["chaos"] < mine - 0.01 or (abs(l["chaos"] - mine) <= 0.01 and worse(l)))
        if not c["yours"]:   # nothing above the line: a grey row says so, with a dash and no price, so it can't pass for a listing
            c["rows"].insert(0, NONE_CHEAPER)
            c["yours"] = 1
    return c


SURE_CRAFT = 5   # a craft priced from fewer listings than this is only a "maybe" (2026-12-21: 3 sellers asking 232c+ for a chest like a
                 # 2c one with fire + chaos res; what a few ask isn't what it sells for). 5 = what a High confidence price needs


def build_advice(adv, rate):
    """The craft results: {"rows": what each craft or a 6-link adds after its cost, best first, "notes": the ones that add nothing...}."""
    rows, notes, base = [], [], adv.get("base")
    worth = lambda net: net >= max(3, 0.1 * (base or 0))   # a chaos or two isn't worth the trip to the bench

    def row(label, sub, r, costs):
        sure = r["n"] >= SURE_CRAFT
        rows.append({"gain": "+" + short_price(r["net"], rate), "label": label, "sub": sub if sure else "maybe: only %d listed" % r["n"],
                     "sells": "sells for " + short_price(r["price"], rate), "costs": "costs " + costs, "sure": sure, "net": r["net"]})
    lk, small = adv.get("links"), []
    if lk:
        if lk["price"] is None:
            notes.append("6-link: nothing comparable listed, can't judge")
        elif lk["net"] is None:
            notes.append("6-link: sells for %s, minus about 1500 fusings" % short_price(lk["price"], rate))
        elif worth(lk["net"]):
            row("6-link", "bench, about 1500 fusings", lk, short_price(lk["cost"], rate))
        else:
            notes.append("6-link: not worth it (sells for %s, costs %s)" % (short_price(lk["price"], rate), short_price(lk["cost"], rate)))
    crafts = adv.get("crafts", [])
    for c in crafts:
        if c.get("price") is not None:
            if c["net"] is None:
                notes.append("%s: sells for %s, costs %s (its price could not be read)" % (c["label"], short_price(c["price"], rate), c["cost_text"]))
            elif worth(c["net"]):
                row(c["label"], c["side"], c, c["cost_text"] if c["cost"] is None or c["cost"] >= 1 else "under 1c")
            else:
                small.append(c["label"])
    rows.sort(key=lambda r: (not r["sure"], -r["net"]))
    if small and not rows:
        notes.append("Not worth crafting: %s add%s little or nothing" % (", ".join(small), "s" if len(small) == 1 else ""))
    elif small:
        notes.append("Little or no gain: " + ", ".join(small))
    blind = [c["label"] for c in crafts if c.get("price") is None]
    if blind:
        notes.append("Nothing comparable listed with: " + ", ".join(blind))
    if adv.get("untested"):
        notes.append("%d weaker option%s not tested (search limit)" % (adv["untested"], "s" if adv["untested"] > 1 else ""))
    notes += [upper_first(n) for n in adv.get("notes", [])]
    if not rows and not notes:
        notes = ["No craft or link upgrade to check for this item"]
    return {"rows": rows, "notes": notes}


CHECKING = {"rows": [], "notes": [], "wait": "Checking crafts and links... (10 to 20 seconds)"}


def craft_content(out, craft, rate, text=""):
    """The craft box: the item with its price as it is now, then `craft` (CHECKING, build_advice's result, or just notes)."""
    price = out.get("suggested_chaos")
    return {"title": out.get("name", "") or "Craft advisor", "base": out.get("base", ""), "kind": item_kind(out.get("_text") or text),
            "main": fmt_price(price, rate) if price is not None else "", "side": "as it is now", "label": "", "notes": "", "rows": [], "link": None,
            "craft": craft, "hold": bool(craft.get("wait")), "patient": True}


# ---------------------------------------------------------------- Windows helpers
def win_api():
    from ctypes import wintypes
    return ctypes.windll.user32, wintypes


def cursor_pos():
    user32, wintypes = win_api()
    p = wintypes.POINT()
    user32.GetCursorPos(ctypes.byref(p))
    return p.x, p.y


def key_down(vk):
    return bool(ctypes.windll.user32.GetAsyncKeyState(vk) & 0x8000)


def press(vk, up=False):
    user32 = ctypes.windll.user32
    user32.keybd_event(vk, user32.MapVirtualKeyW(vk, 0), 2 if up else 0, 0)


def send_copy_advanced():
    """Ctrl+Alt+C: the game copies the item under the mouse with all its mod details.
    Keys are held long enough for the game to see them (it reads input once per frame) and every key is released again afterwards,
    so the game can't be left thinking Alt or Ctrl is still held (that keeps the item tooltip stuck on screen)."""
    VK_CONTROL, VK_MENU, VK_C = 0x11, 0x12, 0x43
    ctrl_held = key_down(VK_CONTROL)
    if not ctrl_held:
        press(VK_CONTROL)
        time.sleep(0.03)
    press(VK_MENU)
    time.sleep(0.03)
    press(VK_C)
    time.sleep(0.06)
    press(VK_C, True)
    time.sleep(0.03)
    press(VK_MENU, True)
    time.sleep(0.03)
    if not ctrl_held:
        press(VK_CONTROL, True)


def release_modifiers():
    """Safety net, sent a moment after the copy: release Alt, and Ctrl unless you are really holding it."""
    press(0x43, True)
    press(0x12, True)
    if not key_down(0x11):
        press(0x11, True)


def nudge_mouse():
    """Move the mouse 1 pixel and back so the game refreshes what is under the cursor (clears a stale item tooltip). No click, no key."""
    user32 = ctypes.windll.user32
    user32.mouse_event(0x0001, 1, 0, 0, 0)  # MOUSEEVENTF_MOVE, relative
    time.sleep(0.02)
    user32.mouse_event(0x0001, ctypes.c_ulong(-1 & 0xFFFFFFFF).value, 0, 0, 0)


def is_game(exe, title):
    """Is this the Path of Exile 1 window? By program name (PathOfExile.exe, PathOfExileSteam.exe, ..._x64.exe); by title when
    Windows won't tell the program (the game runs as administrator)."""
    if title.strip().lower().startswith("path of exile 2"):
        return False
    return exe.lower().startswith("pathofexile") if exe else title.strip().lower() == "path of exile"


def game_active():
    """True while Path of Exile is the window in front."""
    try:
        user32, wintypes = win_api()
        k32 = ctypes.windll.kernel32
        user32.GetForegroundWindow.restype = wintypes.HWND
        user32.GetWindowTextW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
        user32.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)]
        k32.OpenProcess.restype = wintypes.HANDLE
        k32.QueryFullProcessImageNameW.argtypes = [wintypes.HANDLE, wintypes.DWORD, wintypes.LPWSTR, ctypes.POINTER(wintypes.DWORD)]
        k32.CloseHandle.argtypes = [wintypes.HANDLE]
        hwnd = user32.GetForegroundWindow()
        if not hwnd:
            return False
        title, pid, exe = ctypes.create_unicode_buffer(256), wintypes.DWORD(), ""
        user32.GetWindowTextW(hwnd, title, 256)
        user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
        h = k32.OpenProcess(0x1000, False, pid.value)   # PROCESS_QUERY_LIMITED_INFORMATION
        if h:
            path, size = ctypes.create_unicode_buffer(1024), wintypes.DWORD(1024)
            if k32.QueryFullProcessImageNameW(h, 0, path, ctypes.byref(size)):
                exe = os.path.basename(path.value)
            k32.CloseHandle(h)
        return is_game(exe, title.value)
    except Exception:
        return False


def key_code(key):
    """Windows' code for the hotkey in the settings: a letter, a number or F1-F12; None for anything else."""
    k = str(key).strip().upper()
    f = re.match(r"F([1-9]|1[0-2])$", k)
    return 0x6F + int(f.group(1)) if f else ord(k) if re.match(r"[A-Z0-9]$", k) else None


def hotkey_thread(q, key, only_in_game=True):
    """Ctrl+key -> ("hotkey",) on the queue. A registered hotkey is taken from EVERY program (Ctrl+F in the browser), so it is
    registered only while the game is in front and given back when it isn't: looked at 5 times a second (2026-12-21)."""
    user32, wintypes = win_api()
    vk = key_code(key)
    if vk is None:
        q.put(("fatal", "The hotkey \"%s\" can't be used: set \"hotkey\" to one letter, a number or F1-F12 in %s" % (key, CONFIG_PATH)))
        return
    MOD_CONTROL, MOD_NOREPEAT, WM_HOTKEY = 0x2, 0x4000, 0x312
    held = told = False
    user32.SetTimer(None, 0, 200, None)   # wakes the loop below
    msg = wintypes.MSG()
    while True:
        want = not only_in_game or game_active()
        if want and not held:
            held = bool(user32.RegisterHotKey(None, 1, MOD_CONTROL | MOD_NOREPEAT, vk))
            if not held and not told:   # said once; tried again on every look, so closing the other program is enough
                told = True
                q.put(("fatal", "Could not register Ctrl+%s - another program (maybe Awakened PoE Trade) already uses it. "
                                "Close it or change \"hotkey\" in %s" % (key.upper(), CONFIG_PATH)))
        elif held and not want:
            user32.UnregisterHotKey(None, 1)
            held = False
        if user32.GetMessageW(ctypes.byref(msg), None, 0, 0) <= 0:
            return
        if msg.message == WM_HOTKEY and (not only_in_game or game_active()):
            q.put(("hotkey",))


def sharp_text():
    """Draw in real screen pixels: otherwise Windows stretches the box (blurred) on a screen with display scaling. Before the first window."""
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass


def screen_area(pos, window):
    """(left, top, right, bottom) of the screen the mouse is on, without the taskbar."""
    try:
        user32, wintypes = win_api()

        class Info(ctypes.Structure):
            _fields_ = [("size", wintypes.DWORD), ("screen", wintypes.RECT), ("work", wintypes.RECT), ("flags", wintypes.DWORD)]
        info = Info(size=ctypes.sizeof(Info))
        find = user32.MonitorFromPoint
        find.argtypes, find.restype = [wintypes.POINT, wintypes.DWORD], wintypes.HANDLE
        user32.GetMonitorInfoW.argtypes = [wintypes.HANDLE, ctypes.c_void_p]
        if user32.GetMonitorInfoW(find(wintypes.POINT(int(pos[0]), int(pos[1])), 2), ctypes.byref(info)):   # 2 = the nearest screen
            r = info.work
            return r.left, r.top, r.right, r.bottom
    except Exception:
        pass
    return 0, 0, window.winfo_screenwidth(), window.winfo_screenheight()


def no_activate(window):
    """Stop the overlay from stealing keyboard focus from the game."""
    try:
        user32 = ctypes.windll.user32
        hwnd = user32.GetParent(window.winfo_id()) or window.winfo_id()
        GWL_EXSTYLE, WS_EX_NOACTIVATE, WS_EX_TOOLWINDOW = -20, 0x08000000, 0x80
        style = user32.GetWindowLongW(hwnd, GWL_EXSTYLE)
        user32.SetWindowLongW(hwnd, GWL_EXSTYLE, style | WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW)
    except Exception:
        pass


# ---------------------------------------------------------------- the app
def load_config():
    cfg = dict(DEFAULTS)
    try:
        with open(CONFIG_PATH, "rb") as f:
            raw = f.read()
        try:
            raw = raw.decode("utf-8-sig")
        except UnicodeDecodeError:   # saved as "ANSI"
            raw = raw.decode("cp1252", "replace")
        d = json.loads(raw)
        if not isinstance(d, dict):
            raise ValueError("it should start with { and end with }")
        for k in ("chaos_per_divine", "auto_close_seconds", "rate_refresh_minutes"):
            if k in d and k in DEFAULTS:
                float(d[k])   # a word there would stop the program: a mistake like any other
        if "chaos_per_divine" in d and not 0 < float(d["chaos_per_divine"]) < math.inf:
            raise ValueError("chaos_per_divine must be more than 0")
        for k in ("hotkey", "accounts", "league"):
            if k in d:
                d[k] = str(d[k] if d[k] is not None else "").strip()
        if not d.get("league", "auto"):
            d["league"] = "auto"
        cfg.update(d)
    except FileNotFoundError:
        try:
            with open(CONFIG_PATH, "w", encoding="utf-8") as f:
                json.dump(DEFAULTS, f, indent=2)
        except OSError as e:
            print("Could not write %s (%s)" % (CONFIG_PATH, e))
    except Exception as e:
        cfg["_problem"] = "The settings file %s has a mistake, so the standard settings are used: %s. Often it is a missing quote or comma." % (
            os.path.basename(CONFIG_PATH), e)
    return cfg


def load_checker(cfg):
    return sys.modules["poe_price_engine"]   # the engine, bundled in poe_prices.py (there is no separate checker file any more)


class BoxFont:
    """The little of tkinter.font that the box needs: the .exe people already have doesn't contain that module (2026-12-25)."""
    made = 0

    def __init__(self, root, family, size, weight):
        BoxFont.made += 1
        self.tk, self.name = root.tk, "boxfont%d" % BoxFont.made
        self.tk.call("font", "create", self.name, "-family", family, "-size", size, "-weight", weight)

    def __str__(self):
        return self.name

    def measure(self, text):
        return int(self.tk.call("font", "measure", self.name, text))

    def metrics(self, what):
        return int(self.tk.call("font", "metrics", self.name, "-" + what))

    def actual(self, what):
        return self.tk.call("font", "actual", self.name, "-" + what)


class App:
    def __init__(self, cfg, checker, demo=False):
        import tkinter as tk
        self.tk = tk
        self.cfg, self.checker, self.demo = cfg, checker, demo
        self.rate = float(cfg["chaos_per_divine"])
        # today's rate is read in the background (rate_loop). Until then: the last rate that was read (saved by the engine), which is
        # close - the number in the settings can be far off (130 vs 516 in Allflame) and is only the last resort
        self.rate_known = not cfg.get("auto_rate")
        self.rate_saved = False
        if checker and cfg.get("auto_rate"):
            saved = checker.saved_rate(None if str(cfg.get("league", "auto")).strip().lower() == "auto" else cfg["league"])
            if saved:
                self.rate, self.rate_saved = saved, True
        self.auto_league = str(cfg.get("league", "auto")).strip().lower() == "auto"
        self.league = None if self.auto_league else cfg["league"]  # "auto": found from your characters (see update_league)
        self.league_known = not self.auto_league   # False = not found yet, or only the last one found in an earlier run
        self.league_guess, self.league_told, self.rate_time, self.rate_old = "", False, time.time(), False
        if os.name == "nt":
            sharp_text()
        self.root = tk.Tk()
        self.root.withdraw()
        self.scale = self.root.winfo_fpixels("1i") / 96.0   # Windows' display scaling: 1.25 = 125%
        self.fonts, self.families, self.pictures = {}, set(), {}
        self.q = queue.Queue()
        self.win, self.pos, self.token, self.busy = None, (0, 0), 0, False
        self.cur, self.text = {}, ""
        self.out, self.craft_id, self.craft_box = {}, 0, None   # the last result, the craft check that may still report, its box

    # ---- start-up
    def run(self):
        if self.demo:
            self.root.after(200, self.demo_show)
        else:
            threading.Thread(target=hotkey_thread, args=(self.q, self.cfg["hotkey"], self.cfg.get("only_in_game", True)), daemon=True).start()
            threading.Thread(target=self.preload, daemon=True).start()
            if self.cfg.get("auto_rate") or self.auto_league:
                threading.Thread(target=self.rate_loop, daemon=True).start()
            if self.cfg.get("track_sales") and getattr(self.checker, "KEEP_LOG", False):   # never in the public file, also with an old settings file
                threading.Thread(target=self.sales_loop, daemon=True).start()
            if self.KEEP_PRICES and hasattr(self.checker, "warm_prices"):
                threading.Thread(target=self.prices_loop, daemon=True).start()
            if key_code(self.cfg["hotkey"]):
                print("Ready. Hover over an item in game and press Ctrl+%s.  (Ctrl+C here to quit)" % self.cfg["hotkey"].upper())
        if self.cfg.get("_problem"):
            self.q.put(("fatal", self.cfg["_problem"]))
        self.root.after(50, self.pump)
        try:
            self.root.mainloop()
        except KeyboardInterrupt:
            pass

    def update_league(self):
        """League "auto": the league of the character you last played, else the newest trade league you have a character in,
        else the current main trade league. Returns True when it changed."""
        if not self.auto_league:
            return False
        try:
            lg, why = self.checker.detect_league(self.cfg.get("accounts", ""))
        except Exception as e:
            # never a guess (it was "Standard": every price came from the wrong league for half an hour - reviewer, 2026-12-25)
            if self.league is None:
                self.league, main = self.checker.saved_league(), getattr(e, "main", None)
                if main and self.league not in e.leagues:
                    self.league = main   # nothing saved, or that league has ended
                print("Could not find your league (%s) - %s, trying again every minute" % (
                    e, "using %s for now" % self.league if self.league else "no prices until it is found"))
            return False
        self.league_known = True
        self.league_guess = why[9:] if why.startswith("a guess: ") else ""
        if lg != self.league:
            print("League: %s (%s)" % (lg, why))
            if self.league and self.rate_known and self.cfg.get("auto_rate"):
                self.rate_known, self.rate_saved, self.rate_old = False, False, True   # it is the other league's (review, 2026-12-25)
            saved = self.checker.saved_rate(lg) if self.league and self.cfg.get("auto_rate") else None
            if saved:
                self.rate, self.rate_saved = saved, True
            self.league = lg
            return True
        return False

    def rate_loop(self):
        """Keep the league (when "auto") and the chaos-per-divine rate up to date (the number in the config is only the fallback)."""
        while True:
            changed = self.update_league()
            if self.cfg.get("auto_rate") and self.rate_known and time.time() - self.rate_time > 3 * 3600:
                self.rate_known, self.rate_saved = False, True   # not read for 3 hours: the box says so
            if self.cfg.get("auto_rate") and self.league and (self.league_known or changed or not self.rate_known):
                self.update_rate()
            time.sleep(max(5, float(self.cfg.get("rate_refresh_minutes", 30))) * 60 if self.league_known else 60)

    KEEP_PRICES = True   # (not the craft overlay: it reads them when it needs them)

    def prices_loop(self):
        """Keep poe.ninja's unique prices ready, so no price check has to wait for them."""
        while True:
            try:
                if self.league:
                    self.checker.warm_prices(self.league)
            except Exception:
                pass
            time.sleep(1500 if self.league else 5)

    SALES_GAP = 150    # one tracking search every 2.5 min at most: 2 per 5 min, leaving 6 of the ~8 for your own checks
    SALES_QUIET = 120  # ...and only when no search (yours, the craft overlay's) ran in the last 2 minutes

    def sales_loop(self):
        """Find out which listings sold: past checks' searches re-run one at a time, only while you're not checking (see track).
        Was a command nobody ran - no sales recorded from 2026-11-10 to 12-16 (reviewer)."""
        time.sleep(180)   # let the start-up (stat list, rate, first checks) go first
        told = False
        while True:
            try:
                if self.busy or self.checker.searches_recently(self.SALES_QUIET):
                    time.sleep(30)
                    continue
                if self.checker.track(max_searches=1, pause=0, quiet=True):
                    if not told:
                        print("Recording sales in the background (%d past checks to look at again)" % self.checker.track_due())
                        told = True
                    time.sleep(self.SALES_GAP)
                else:
                    time.sleep(1800)   # nothing due (or the search failed): look again in half an hour
            except Exception:
                time.sleep(1800)

    def update_rate(self):
        """Read today's chaos-per-divine rate. On failure the rate in use stays (the last one read, this run or an earlier one)."""
        try:
            r = self.checker.get_chaos_per_divine(self.league)
            if r and 20 <= r <= 5000:
                if abs(r - self.rate) >= 0.05:
                    print("Chaos per divine: %s" % r)
                self.rate, self.rate_known, self.rate_time, self.rate_old = float(r), True, time.time(), False
            else:
                print("Could not read today's divine rate - using %s" % self.rate)
        except Exception as e:
            print("Rate update failed (%s) - using %s" % (e, self.rate))

    def preload(self):
        try:
            self.checker.load_stats()  # downloads the trade site's stat list once so the first check is faster
        except Exception as e:
            print("Stat list not loaded yet (%s) - will retry on the first check" % e)

    def demo_show(self):
        x, y = self.root.winfo_screenwidth() // 2 - 200, self.root.winfo_screenheight() // 3
        self.pos = (x, y)
        out = {"name": "Grim Grasp", "base": "Coral Ring", "suggested_chaos": 40, "fair_chaos": 40, "total": 7, "confidence": "Medium",
               "summary": "3 of 3 mods, implicit within +-20%",
               "stats": [("+97 to maximum Life", 1, True), ("Regenerate 22.4 Life per second", 2, True), ("Adds 4 to 7 Physical Damage to Attacks", 4, True),
                         ("+12% increased Mana Regeneration Rate", 5, False)],
               "matched": [{"text": "+97 to maximum life", "range": "78-116"}, {"text": "Regenerate 22.4 life per second", "range": "18-26"},
                           {"text": "Adds 4 to 7 physical damage to attacks", "range": "5-6"}, {"text": "+24 to maximum life (implicit)", "range": "20-28"}],
               "ignored": ["+# to strength", "+# to accuracy rating", "+# to maximum mana"], "notes": "priced as an attack item",
               "listings": [{"text": "5 chaos", "chaos": 5, "age_days": 1, "weaker": 25}, {"text": "30 chaos", "chaos": 30, "age_days": 2, "used": True},
                            {"text": "40 chaos", "chaos": 40, "age_days": 0, "used": True}, {"text": "250 chaos", "chaos": 250, "age_days": 8, "used": True},
                            {"text": "1 divine", "chaos": 130, "age_days": 0, "more_mods": True}], "link": "https://www.pathofexile.com/trade"}
        self.show(build_content(out, self.rate))

    # ---- event loop
    def pump(self):
        try:
            while True:
                ev = self.q.get_nowait()
                if ev[0] == "hotkey":
                    self.on_hotkey()
                elif ev[0] == "fatal":
                    print(ev[1])
                    self.show_text("Overlay error", ev[1])
                elif ev[0] == "result" and ev[1] == self.token:
                    self.on_result(ev[2], ev[1])
                elif ev[0] == "advice" and ev[1] == self.craft_id:
                    self.on_advice(build_advice(ev[2], self.rate))
                elif ev[0] == "advice_error" and ev[1] == self.craft_id:
                    self.on_advice({"rows": [], "notes": ["The craft check failed: " + ev[2]], "failed": True})
                elif ev[0] == "error" and ev[1] == self.token:
                    self.show_text("Could not price this item", ev[2], item_kind(self.text))
        except queue.Empty:
            pass
        except Exception as e:
            self.busy = False
            print("The box could not be drawn: %r" % (e,))
        self.root.after(50, self.pump)

    # ---- Ctrl+D pressed: copy the item, read it, price it
    def on_hotkey(self):
        if self.busy:
            return
        self.busy = True
        self.craft_id += 1   # a craft check still running stops: it would make this one wait, or draw over it
        self.pos = cursor_pos()
        try:
            self.clip = self.root.clipboard_get()   # what you had copied: put back after the item is read
        except Exception:
            self.clip = ""
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append("")
        except Exception:
            pass
        self.wait_keys_up(0)

    def wait_keys_up(self, tries):  # let go of D before sending the copy command
        if key_down(key_code(self.cfg["hotkey"]) or 0) and tries < 15:
            self.root.after(30, self.wait_keys_up, tries + 1)
            return
        send_copy_advanced()
        self.root.after(150, release_modifiers)
        self.poll_clipboard(time.time() + 1.5)

    def poll_clipboard(self, deadline):
        try:
            text = self.root.clipboard_get()
        except Exception:
            text = ""
        if "Rarity:" in text or "Item Class:" in text:   # Viscera (3.30) have no Rarity line
            self.clip_back()
            self.price(text)
        elif time.time() < deadline:
            self.root.after(40, self.poll_clipboard, deadline)
        else:
            self.busy = False
            if "--------" in text:   # an item, but not in English
                self.clip_back()
                self.show_text("English game only", "This item is not in English. The price checker only reads the English version of the game.")
                return
            if not text:   # (something newly copied meanwhile stays)
                self.clip_back()
            self.show_text("Nothing copied", "Hover the mouse over an item first. If this keeps happening, check that the game is the active window - and if the game runs as administrator, start the price checker as administrator too.")

    def clip_back(self):
        """Put back the text you had copied before the check, unless it was an item too (then this item stays, as always)."""
        if self.clip and "Rarity:" not in self.clip and "Item Class:" not in self.clip:
            try:
                self.root.clipboard_clear()
                self.root.clipboard_append(self.clip)
            except Exception:
                pass

    def price(self, text):
        self.token += 1
        token = self.token
        self.text = text
        first = [l.strip() for l in text.splitlines() if l.strip()]
        self.show_text("Checking prices%s..." % (" (%s)" % self.league if self.league else ""), "  ".join(x for x in first[2:4] if x.strip("-")) if len(first) > 3 else "", item_kind(text))

        def work():
            try:
                if self.league is None:  # first check before the start-up detection finished
                    self.update_league()
                if self.league is None:
                    raise RuntimeError("Your league could not be found: the trade site is not answering. Try again in a minute, "
                                       "or set \"league\" in poe_overlay_config.json.")
                if not self.rate_known:  # first check before the background rate lookup succeeded: try once now
                    self.update_rate()
                out = self.checker.check(text, self.league, self.rate, self.cfg["accounts"])
                if not self.rate_known:  # divine-priced listings are converted with this rate: say when it is not today's
                    warn = "today's divine rate could not be read: using %g chaos per divine (%s)" % (
                        self.rate, "the last rate read" if self.rate_saved else "the last league's - may be far off" if self.rate_old else "from the settings - may be far off")
                    out["notes"] = "; ".join(x for x in (out.get("notes"), warn) if x)
                say = None
                if not self.league_known:
                    say = "your league could not be checked: these are %s prices" % self.league
                elif self.league_guess:
                    say = "these are %s prices: %s" % (self.league, self.league_guess)
                elif self.auto_league and not str(self.cfg.get("accounts") or "").strip(" ,") and not self.league_told:
                    self.league_told = True   # (once per start)
                    say = "these are %s prices: for another league, set it in %s" % (self.league, os.path.basename(CONFIG_PATH))
                if say:
                    out["notes"] = "; ".join(x for x in (say, out.get("notes")) if x)
                self.q.put(("result", token, out))
            except Exception as e:
                self.q.put(("error", token, str(e)))
            finally:
                self.busy = False
        threading.Thread(target=work, daemon=True).start()

    def on_result(self, out, token):
        self.out, self.craft_box, self.in_craft = out, None, False
        self.cur = build_content(out, self.rate, self.text)
        if self.checker and self.checker.craftable(out):
            self.cur["go_craft"] = self.open_craft
            if self.cfg.get("craft_advisor"):   # (a setting, off by default) checked right away, shown under the listings
                self.cur["craft"] = CHECKING
                self.start_advice(out)
        self.show(self.cur)

    # ---- the Craft button: the same check as Ctrl+F, on the item that was just priced
    def open_craft(self):
        self.in_craft = True
        if self.craft_box is None:   # (pressed again later: the result is kept, no new searches)
            self.craft_box = self.craft_view(CHECKING)
            self.start_advice(self.out)
        self.show(self.craft_box)

    def craft_view(self, craft):
        return dict(craft_content(self.out, craft, self.rate, self.text), back=self.back_to_price)

    def back_to_price(self):
        self.in_craft = False   # a check still running goes on: its result is ready when Craft is pressed again
        self.show(dict(self.cur, patient=True))

    in_craft = False

    def on_advice(self, craft):
        if self.cur.get("craft"):   # the automatic one
            self.cur["craft"] = craft
            self.show(dict(self.cur, patient=True))
            return
        box = self.craft_view(craft)
        self.craft_box = None if craft.get("failed") else box   # failed: Craft tries again
        if self.in_craft:
            self.show(box)

    def start_advice(self, out):
        self.craft_id += 1
        me = self.craft_id

        def work():
            try:
                adv = self.checker.advise(out, self.league, self.rate, self.cfg["accounts"], should_stop=lambda: self.craft_id != me)
                self.q.put(("advice", me, adv))
            except Exception as e:
                self.q.put(("advice_error", me, str(e)))
        threading.Thread(target=work, daemon=True).start()

    # ---- drawing: the whole box is one canvas (your design from the mockups, 2026-12-25). Round shapes are small smooth-edged pictures
    #      (a tkinter shape has jagged edges); everything outside the box's outline is the see-through colour KEY.
    def close(self, redraw=False):
        if self.win is not None:
            try:
                self.win.destroy()
            except Exception:
                pass
            self.win = None
            if not redraw:
                self.craft_id += 1   # a craft check still running stops, and can't open the box again
                if os.name == "nt":
                    self.root.after(60, self.nudge)

    def dismiss(self):
        """The Close button: a price still being looked up doesn't open the box again."""
        self.token += 1
        self.close()

    def nudge(self):
        try:
            nudge_mouse()
        except Exception:
            pass

    def show_text(self, title, text, kind=""):
        self.show({"title": title, "base": "", "main": "", "label": "", "notes": text, "rows": [], "link": None, "kind": kind})

    def font(self, role, size):
        """A font of the box, size in pixels at 100%. A PC without one of them gets the next best that it has."""
        if (role, size) not in self.fonts:
            if not self.families:
                self.families = {f.lower() for f in self.root.tk.splitlist(self.root.tk.call("font", "families"))}
            name = next((n for n in FONTS[role] if n.lower() in self.families), "Segoe UI")
            self.fonts[role, size] = BoxFont(self.root, name, -self.px(size), "bold" if name == "Segoe UI" else "normal")
        return self.fonts[role, size]

    def px(self, n):
        return max(1, int(round(n * self.scale)))

    def picture(self, key, w, h, cover, fill, under, see_through=False):
        """A small smooth-edged picture: cover(x, y) = how much of that pixel is the shape (0..1). Kept, so it is made only once."""
        if key not in self.pictures:
            a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (fill, under))
            mix = {}
            img = self.tk.PhotoImage(master=self.root, width=w, height=h)
            holes, rows = [], []
            for y in range(h):
                row = []
                for x in range(w):
                    t = int(round(min(1.0, max(0.0, cover(x, y))) * 16))
                    if t not in mix:
                        mix[t] = "#%02x%02x%02x" % tuple((a[i] * t + b[i] * (16 - t)) // 16 for i in range(3))
                    if see_through and t < 5:
                        holes.append((x, y))
                    row.append(mix[t])
                rows.append("{" + " ".join(row) + "}")
            img.put(" ".join(rows), to=(0, 0))
            for x, y in holes:
                img.tk.call(img.name, "transparency", "set", x, y, True)
            self.pictures[key] = img
        return self.pictures[key]

    def rounded(self, cv, x, y, w, h, r, fill, under, corners="nw ne sw se", see_through=False, tags=()):
        """A filled rectangle with smooth round corners; the corners not named stay square. under: the colour around it (or left, right)."""
        left, right = under if isinstance(under, tuple) else (under, under)
        r = min(r, h // 2, w // 2)
        corners = corners.split()
        cv.create_rectangle(x + r, y, x + w - r, y + h, fill=fill, width=0, tags=tags)
        cv.create_rectangle(x, y + r, x + w, y + h - r, fill=fill, width=0, tags=tags)
        for c in ("nw", "ne", "sw", "se"):
            cx, cy = x if c[1] == "w" else x + w - r, y if c[0] == "n" else y + h - r
            if c not in corners:
                cv.create_rectangle(cx, cy, cx + r, cy + r, fill=fill, width=0, tags=tags)
                continue
            mx, my = r if c[1] == "w" else 0, r if c[0] == "n" else 0   # the middle of the corner's circle, inside the picture
            cover = lambda i, j: r - math.hypot(i + 0.5 - mx, j + 0.5 - my) + 0.5
            around = left if c[1] == "w" else right
            cv.create_image(cx, cy, anchor="nw", image=self.picture((c, r, fill, around, see_through), r, r, cover, fill, around, see_through), tags=tags)

    def words(self, cv, x, y, s, font, fill, anchor="nw", width=0, tags=()):
        """Draws a text, returns the y under it."""
        i = cv.create_text(x, y, text=s, font=font, fill=fill, anchor=anchor, width=width, justify="right" if anchor[-1] == "e" else "left", tags=tags)
        return cv.bbox(i)[3]

    def button(self, cv, x, y, s, go, right=False):
        """A round button; returns its width. (Drawn, not a tk.Button: those can't be round.)"""
        px, f = self.px, self.font("text", 13)
        w, h = f.measure(s) + 2 * px(15), px(26)
        x = x - w if right else x
        n = "b%d" % len(cv.find_all())
        for state, fill in (("over", CELL_OVER), ("up", DARK)):
            self.rounded(cv, x, y, w, h, h // 2, fill, BG, tags=(n, n + state))
        cv.create_text(x + w // 2, y + h // 2, text=s, font=f, fill=FG, tags=(n, n + "text"))
        top = lambda state: (cv.tag_raise(n + state), cv.tag_raise(n + "text"))
        cv.tag_bind(n, "<Enter>", lambda e: (cv.config(cursor="hand2"), top("over")))
        cv.tag_bind(n, "<Leave>", lambda e: (cv.config(cursor=""), top("up")))
        cv.tag_bind(n, "<ButtonRelease-1>", lambda e: self.root.after_idle(go))
        return w

    def show(self, c):
        """Draw a box (what build_content / craft_content made) next to the place where the key was pressed."""
        old = self.win   # closed at the end, so switching between price and craft doesn't flicker
        tk, px = self.tk, self.px
        w = tk.Toplevel(self.root, bg=KEY)
        self.win = w
        w.overrideredirect(True)
        w.attributes("-topmost", True)
        try:
            w.attributes("-transparentcolor", KEY)
        except Exception:
            pass
        W, L, T = px(400), px(14), px(20)   # the box's width; where its cells and its text start
        R, inner = W - L, W - 2 * L
        text = self.font("text", 13)
        cv = tk.Canvas(w, width=W, height=10, bg=KEY, highlightthickness=0, bd=0)
        cv.pack()
        kind = c.get("kind") or ""
        tab_h = px(30) if kind else 0
        y = tab_h + px(12)
        line = lambda s, fill=DIM, size=13, gap=4: self.words(cv, T, y + px(gap), s, self.font("text", size), fill, width=W - 2 * T)
        # ---- the name, its base after it when both fit on one line
        name, small = self.font("text", 17), self.font("text", 16)
        title, base = c["title"], c["base"]
        beside = base and name.measure(title) + px(5) + small.measure("- " + base) <= W - 2 * T
        end = self.words(cv, T, y, title, name, "#ffffff", width=W - 2 * T)
        if beside:
            cv.create_text(T + name.measure(title) + px(5), y + name.metrics("ascent") - small.metrics("ascent"), text="- " + base, font=small, fill=DIM, anchor="nw")
        elif base:
            end = self.words(cv, T, end, base, small, DIM, width=W - 2 * T)
        y = end
        # ---- the price: as big as fits, next to how many are listed
        if c["main"]:
            side, room = c.get("side"), W - 2 * T
            side_w = self.font("text", 12).measure(side) + px(12) if side else 0
            sizes = (54, 48, 42, 37, 32)
            size = next((n for n in sizes if self.font("price", n).measure(c["main"]) + side_w <= room), None)
            under = size is None and side   # too wide for both: how many are listed goes on a line of its own
            size = size or next((n for n in sizes if self.font("price", n).measure(c["main"]) <= room), 26)
            big = self.font("price", size)
            # Impact has empty space above and below its figures: the line is as high as the figures plus a little
            top, tall = y + px(14), int(round(px(size) * 0.79))
            foot = top + tall
            cv.create_text(T - px(1), foot - big.metrics("ascent"), text=c["main"], font=big, fill=c.get("main_color") or FG, anchor="nw")
            if side and not under:
                f = self.font("text", 12)
                cv.create_text(W - T, foot - f.metrics("ascent"), text=side, font=f, fill=DIM, anchor="ne")
            y = foot + px(5)
            if under:
                y = line(side, size=12, gap=0)
            if c["label"]:
                y = line(c["label"], FG)
        for s in (c.get("warn"), c.get("tip")):   # something that makes the price less sure, or one line worth acting on
            if s:
                y += px(9)
                d = px(20)
                self.rounded(cv, T, y, d, d, d // 2, TIP, BG)
                cv.create_text(T + d // 2, y + d // 2, text="!", font=self.font("tab", 14), fill="#1c1708")
                y = max(y + d, self.words(cv, T + d + px(10), y + px(1), s, text, FG, width=W - 2 * T - d - px(10)))
        if c.get("stats"):
            y = self.draw_stats(cv, c["stats"], L, y + px(9), inner)
        for s, col in [(c.get("summary"), DIM)] + c.get("tips", []) + [(c.get("not_searched"), DIM)]:
            if s:
                y = line(s, col, 12, 6)
        if c.get("notes"):
            y = line(c["notes"], DIM, 12 if c["main"] else 13, 6)
        if c.get("rows"):
            y = self.draw_rows(cv, c["rows"], c.get("yours"), L, y + px(9), inner)
        if c.get("craft"):
            y = self.draw_craft(cv, c["craft"], L, y, inner)
        # ---- the buttons
        y += px(12)
        used = L
        if c.get("back"):
            used += self.button(cv, L, y, "Back to price", c["back"])
        elif c.get("link"):
            used += self.button(cv, L, y, "Open trade site", lambda: webbrowser.open(c["link"]))
        right = R - self.button(cv, R, y, "Close", self.dismiss, right=True)
        if c.get("go_craft"):
            cw = text.measure("Craft") + 2 * px(15)
            self.button(cv, (used + right - cw) // 2 if used > L else L, y, "Craft", c["go_craft"])
        H = y + px(26) + px(13)
        # ---- the box itself, drawn last (its height is known now) and put behind everything
        r = px(20)
        self.rounded(cv, 0, tab_h, W, H - tab_h, r, BG, EDGE, "ne sw se" if kind else "nw ne sw se", True, tags="box")
        if kind:
            f, x = self.font("tab", 13), px(21)
            for ch in kind.upper():   # letter by letter: tkinter has no letter spacing
                cv.create_text(x, tab_h // 2 + px(1), text=ch, font=f, fill=KIND_COLOURS.get(kind, FG), anchor="w")
                x += f.measure(ch) + px(1)
            sw, x = px(44), x + px(5)
            self.rounded(cv, 0, 0, x, tab_h + 1, r, BG, EDGE, "nw", True, tags="box")

            def slope(i, j, n=8):   # the curve from the tab's top down to the box: x = 44 * (3u(1-u)^2 * .4545 + ...), y = u^2 (3 - 2u)
                t = 0.0
                for q in range(n):
                    p, lo, hi = (i + (q + 0.5) / n) / sw, 0.0, 1.0
                    for _ in range(14):
                        u = (lo + hi) / 2
                        bx = 3 * u * (1 - u) ** 2 * 0.4545 + 3 * u * u * (1 - u) * 0.4545 + u ** 3
                        lo, hi = (u, hi) if bx < p else (lo, u)
                    t += min(1.0, max(0.0, j + 1 - tab_h * lo * lo * (3 - 2 * lo))) / n
                return t
            cv.create_image(x, 0, anchor="nw", image=self.picture(("slope", sw, tab_h), sw, tab_h, slope, BG, EDGE, True), tags="box")
        for i in cv.find_withtag("box")[::-1]:
            cv.tag_lower(i)
        left, top, right, bottom = screen_area(self.pos, w)
        spare = [n for n, row in enumerate(c.get("rows") or []) if not row[3]]
        if H > bottom - top and len(spare) > 1:   # taller than the screen: without the cheapest listing that doesn't set the price
            n, yours = spare[0], c.get("yours")
            w.destroy()
            self.win = old
            return self.show(dict(c, rows=c["rows"][:n] + c["rows"][n + 1:], yours=yours - 1 if yours is not None and n < yours else yours))
        cv.config(height=H)
        x = max(left, min(self.pos[0] + px(24), right - W - 8))
        y = max(top, min(self.pos[1] + px(16), bottom - H - 8))
        w.geometry("%dx%d+%d+%d" % (W, H, x, y))
        w.update_idletasks()
        if os.name == "nt":
            no_activate(w)
        if old is not None:
            try:
                old.destroy()
            except Exception:
                pass
        self.rect = (x, y, x + W, y + H)
        # patient: a box that took the place of another one (Craft, Back to price). It can be much shorter, so the mouse may be far
        # from it: the old box's place counts as near too, and a mouse that is far already doesn't close it until it has been near.
        # hold: a craft check is running, only Close closes it
        self.places = [self.rect] + (self.places[:3] if c.get("patient") else [])
        self.born, self.near, self.hold = time.time(), self.mouse_near(), bool(c.get("hold"))
        self.unseen = None if self.near or c.get("patient") else time.time() + 15   # the mouse is elsewhere: 15 s to look at it
        self.root.after(250, self.watch, w)

    def draw_stats(self, cv, stats, x, y, inner):
        """The key stats in round boxes: wording, value, tier. Two short ones share a line; a left-out one is only an outline."""
        px, f = self.px, self.font("text", 13)
        gap, pad = px(4), px(11)
        half = (inner - gap) // 2
        tier_w = lambda t: f.measure(t) + px(8) if t else 0
        cells = [(s, t, on, f.measure(s) + tier_w(t) + 2 * pad <= half) for s, t, on in stats]
        while cells:
            mate = next((n for n in range(1, len(cells)) if cells[n][3]), None) if cells[0][3] else None   # the next short one
            now = [cells.pop(0)] + ([cells.pop(mate - 1)] if mate else [])
            w, low = half if mate else inner, y
            for i, (s, tier, on, _) in enumerate(now):
                cx = x + i * (inner - half)
                t = cv.create_text(cx + pad, y + px(3), text=s, font=f, fill=FG if on else DIM, anchor="nw", width=w - 2 * pad - tier_w(tier))
                h = cv.bbox(t)[3] - y + px(3)
                if on:
                    self.rounded(cv, cx, y, w, h, px(9), CELL, BG)
                else:
                    self.outline(cv, cx, y, w, h, px(9))
                cv.tag_raise(t)
                if tier:
                    cv.create_text(cx + w - pad, y + h // 2, text=tier, font=f, fill=DIM, anchor="e")
                low = max(low, y + h)
            y = low + gap
        return y - gap

    def outline(self, cv, x, y, w, h, r):
        pts = []
        for cx, cy, a in ((x + w - 1 - r, y + r, -90), (x + w - 1 - r, y + h - 1 - r, 0), (x + r, y + h - 1 - r, 90), (x + r, y + r, 180)):
            pts += [v for d in range(0, 91, 15) for v in (cx + r * math.cos(math.radians(a + d)), cy + r * math.sin(math.radians(a + d)))]
        cv.create_line(*pts, *pts[:2], fill=DASH, dash=(3, 3), width=1)

    def draw_rows(self, cv, rows, yours, x, y, inner):
        """The listings, cheapest first: price | how it compares | when it was listed. `yours`: the gold line goes above that row."""
        px, f, p = self.px, self.font("text", 13), self.font("price", 14)
        cell = max([px(64)] + [p.measure(r[0]) + px(20) for r in rows])
        for n in range(len(rows) + 1):
            if n == yours:
                g, gw, gh = self.font("text", 12), self.font("text", 12).measure("yours") + 2 * px(12), px(19)
                y += px(2)
                self.rounded(cv, x, y + gh // 2 - px(1), inner - gw + px(6), px(3), px(1), GOLD, BG)
                self.rounded(cv, x + inner - gw, y, gw, gh, gh // 2, GOLD, BG)
                cv.create_text(x + inner - gw // 2, y + gh // 2, text="yours", font=g, fill="#1c1708")
                y += gh + px(2)
            if n == len(rows):
                break
            price, s, age = rows[n][:3]
            age_w = f.measure(age) + px(10) if age else 0
            t = cv.create_text(x + cell + px(10), y + px(4), text=s, font=f, fill=DIM if price == "-" else FG, anchor="nw", width=inner - cell - px(22) - age_w)
            h = max(px(24), cv.bbox(t)[3] - y + px(3))
            cv.move(t, 0, (h - (cv.bbox(t)[3] - cv.bbox(t)[1])) // 2 - px(4))
            self.rounded(cv, x, y, inner, h, px(12), CELL, BG, "ne se")
            self.rounded(cv, x, y, cell, h, px(12), DARK, (BG, CELL))
            cv.create_text(x + cell // 2, y + h // 2, text=price, font=p, fill=DIM if price == "-" else FG)
            cv.create_text(x + inner - px(12), y + h // 2, text=age, font=f, fill=DIM, anchor="e")
            cv.tag_raise(t)
            y += h + px(2)
        return y - px(2)

    def draw_craft(self, cv, craft, x, y, inner):
        """What each craft adds, best first (in gold): the gain | which craft | what it then sells for and what it costs."""
        px, f, g, small = self.px, self.font("text", 13), self.font("price", 18), self.font("text", 12)
        T, rows = x + px(6), craft["rows"]
        if craft.get("wait"):
            y = self.words(cv, T, y + px(9), craft["wait"], f, FG, width=inner - px(12))
        if rows:
            y = self.words(cv, T, y + px(8), "What each craft would add, after its cost", f, FG, width=inner - px(12)) + px(2)
        cell = max([px(66)] + [g.measure(r["gain"]) + px(16) for r in rows])
        for n, r in enumerate(rows):
            y += px(3)
            right = "%s\n%s" % (r["sells"], r["costs"])
            rw = max(small.measure(s) for s in right.split("\n")) + px(24)
            width = inner - cell - px(11) - rw
            a = cv.create_text(x + cell + px(11), y + px(5), text=r["label"], font=f, fill=FG, anchor="nw", width=width)
            b = cv.create_text(x + cell + px(11), cv.bbox(a)[3], text=r["sub"], font=small, fill=DIM, anchor="nw", width=width)
            h = max(px(43), cv.bbox(b)[3] - y + px(5))
            gold = n == 0 and r["sure"]
            self.rounded(cv, x, y, inner, h, px(14), CELL, BG, "ne se")
            self.rounded(cv, x, y, cell, h, px(14), GOLD if gold else DARK, (BG, CELL))
            cv.create_text(x + cell // 2, y + h // 2, text=r["gain"], font=g, fill="#1c1708" if gold else FG)
            cv.create_text(x + inner - px(12), y + h // 2, text=right, font=small, fill=DIM, anchor="e", justify="right")
            cv.tag_raise(a)
            cv.tag_raise(b)
            y += h
        for s in craft["notes"]:
            y = self.words(cv, T, y + px(7), s, f, DIM, width=inner - px(12))
        return y

    places = []

    def mouse_near(self):
        if os.name != "nt":
            return True
        (x, y), far = cursor_pos(), self.px(220)
        return any(l - far <= x <= r + far and t - far <= y <= b + far for l, t, r, b in self.places)

    def watch(self, w):
        """Close the box after a while, or when the mouse moves well away from it."""
        if self.win is not w:
            return
        if not self.hold:
            if time.time() - self.born > float(self.cfg["auto_close_seconds"]):
                self.close()
                return
            if os.name == "nt":
                near = self.mouse_near()
                if self.near and not near:
                    self.close()
                    return
                self.near = near
                if near:
                    self.unseen = None
                elif self.unseen and time.time() > self.unseen:
                    self.close()
                    return
        self.root.after(250, self.watch, w)


def main():
    demo = "--demo" in sys.argv
    if os.name != "nt" and not demo:
        sys.exit("This overlay needs Windows (it uses the Windows hotkey and keyboard functions). Use --demo to only preview the box.")
    cfg = load_config()
    checker = None if demo else load_checker(cfg)
    App(cfg, checker, demo).run()


if __name__ == "__main__":
    main()
'''


# ========================================================================================================================
# PART: poe_craft_overlay  (was poe_craft_overlay.py)
# ========================================================================================================================
_PARTS['poe_craft_overlay'] = r'''#!/usr/bin/env python3
"""PoE CRAFT overlay for Windows. Hover over an item and press Ctrl+F: the box shows which bench craft, or a 6-link, would add
the most to the price of THAT item after its cost: the item is priced again as if the craft were on it.
It takes 10-20 seconds (up to 5 searches), which is why it is separate from the quick price overlay (poe_overlay.py, Ctrl+D).
You can run both at the same time: Ctrl+D = price, Ctrl+F = craft advice.

Put it in the SAME folder as poe_overlay.py, poe_price_engine.py and poe_price_engine_base.py.   Run:  python poe_craft_overlay.py
Settings: poe_craft_config.json (created on first run): hotkey, league, accounts, auto_close_seconds ...
"""
import os, sys, threading

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import poe_overlay as ov


class CraftApp(ov.App):
    """Same window and hotkey handling as the price overlay, but it only shows craft advice (no price, no listings)."""
    KEEP_PRICES = False

    def on_result(self, out, token):
        self.out, self.in_craft = out, True
        if not out.get("_ctx"):
            self.show(self.craft_view({"rows": [], "notes": ["Nothing to check for this item"]}))
            return
        self.show(self.craft_view(ov.CHECKING))
        self.start_advice(out)

    def craft_view(self, craft):
        box = dict(ov.craft_content(self.out, craft, self.rate, self.text), link=self.out.get("link"))
        if not box["main"] and not craft.get("wait"):
            box["notes"] = "This item has no price as it is now, so crafts can't be compared"
        return box


def main():
    demo = "--demo" in sys.argv
    if os.name != "nt" and not demo:
        sys.exit("This overlay needs Windows (it uses the Windows hotkey and keyboard functions).")
    ov.CONFIG_PATH = os.path.join(HERE, "poe_craft_config.json")
    ov.DEFAULTS = dict(ov.DEFAULTS, hotkey="F", craft_advisor=True, auto_close_seconds=90, track_sales=False)
    cfg = ov.load_config()
    cfg["craft_advisor"] = True
    cfg["track_sales"] = False   # the price overlay records sales; two would search twice as often
    checker = None if demo else ov.load_checker(cfg)
    CraftApp(cfg, checker, demo).run()


if __name__ == "__main__":
    main()
'''


def _load(name):
    """Run one part as a module of its own (so the parts keep their own names, as when they were separate files)."""
    m = types.ModuleType(name)
    m.__file__ = os.path.join(HERE, name + ".py")   # the parts find their settings / logs next to this file
    sys.modules[name] = m
    exec(compile(_PARTS[name], "%s [%s]" % (os.path.basename(__file__), name), "exec"), m.__dict__)
    return m


def main():
    args = sys.argv[1:]
    for name in ("poe_price_engine_base", "poe_price_engine", "poe_overlay", "poe_craft_overlay"):
        _load(name)
    engine, overlay = sys.modules["poe_price_engine"], sys.modules["poe_overlay"]
    overlay.load_checker = lambda cfg: engine   # both overlays price with the engine (no separate checker file any more)
    if args[:1] == ["engine"]:
        sys.argv = [sys.argv[0]] + args[1:]
        engine.cli()
        return
    if "--craft" in args:
        sys.modules["poe_craft_overlay"].main()
        return
    craft = None
    if "--price" not in args and "--demo" not in args:   # the Ctrl+F overlay runs as a second process (its own window / hotkey)
        craft = subprocess.Popen([sys.executable, os.path.abspath(__file__), "--craft"])
    try:
        overlay.main()
    finally:
        if craft and craft.poll() is None:
            craft.terminate()


if __name__ == "__main__":
    main()
