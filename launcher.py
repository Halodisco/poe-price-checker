"""PoE Price Checker - the .exe's launcher.

The .exe holds Python and this launcher. The price checker itself is the plain file poe_prices.py next to the .exe, so an
update only needs a new poe_prices.py (a "patch"), not a new .exe:

  * Patch by hand:   drag the patch file (poe_prices.py, any name ending in .py) onto "PoE Price Checker.exe",
                     or put it in the folder named "patch" next to the .exe and start the .exe.
  * Patch by itself: if UPDATE_URL below (or "update_url" in launcher.json) points to a manifest
                     {"version": "1.0.1", "url": "https://.../poe_prices.py", "sha256": "..."}, the .exe checks it at start.

The old poe_prices.py is kept as poe_prices.py.bak, so a bad patch can be undone by renaming it back. The newest version ever
installed is remembered (launcher_state.json), so the undone one is not downloaded again; the next newer version is.
"""
import hashlib, json, os, re, runpy, shutil, sys, urllib.request

# Every standard module the checker uses (or a patch might use): the .exe only contains what is imported here.
import base64, collections, contextlib, csv, ctypes, ctypes.wintypes, datetime, gzip, importlib.util, math, queue, random   # noqa
import statistics, subprocess, threading, time, tkinter, tkinter.messagebox, tkinter.simpledialog, types, urllib.error     # noqa
import urllib.parse, webbrowser, zipfile, zlib, ssl, string, textwrap, itertools, functools, html, uuid, glob, tempfile   # noqa

UPDATE_URL = "https://raw.githubusercontent.com/Halodisco/poe-price-checker/main/manifest.json"   # "" = no auto-update
APP = "PoE Price Checker"
HERE = os.path.dirname(os.path.abspath(sys.executable if getattr(sys, "frozen", False) else __file__))
SCRIPT = os.path.join(HERE, "poe_prices.py")
STATE = os.path.join(HERE, "launcher_state.json")
BUNDLED = os.path.join(getattr(sys, "_MEIPASS", HERE), "bundled", "poe_prices.py")


def version_of(path):
    try:
        with open(path, encoding="utf-8") as f:
            m = re.search(r'^VERSION\s*=\s*"([\d.]+)"', f.read(), re.M)
        return tuple(int(x) for x in m.group(1).split(".")) if m else (0,)
    except Exception:
        return (0,)


def vstr(v):
    return ".".join(map(str, v))


def newest_installed():
    """The newest version ever installed here, (0,) when not known. Newer than poe_prices.py = that one was undone by hand."""
    try:
        with open(STATE, encoding="utf-8") as f:
            return tuple(int(x) for x in json.load(f)["newest"].split("."))
    except Exception:
        return (0,)


def remember(v):
    try:
        with open(STATE, "w", encoding="utf-8") as f:
            json.dump({"newest": vstr(v)}, f)
    except Exception as e:
        print("Could not write %s (%s)" % (STATE, e))


def looks_valid(path):
    try:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        compile(text, path, "exec")
        return "_PARTS[" in text and version_of(path) > (0,)
    except Exception:
        return False


def install(src, why):
    """Put a new poe_prices.py in place (old one kept as .bak). Returns True if installed."""
    if not looks_valid(src):
        print("Not a valid price checker patch, ignored: %s" % src)
        return False
    new, cur = version_of(src), version_of(SCRIPT)
    if os.path.exists(SCRIPT):
        if new < cur:
            print("Patch %s is older than the installed %s - ignored" % (vstr(new), vstr(cur)))
            return False
        shutil.copy2(SCRIPT, SCRIPT + ".bak")
    shutil.copyfile(src, SCRIPT + ".new")
    os.replace(SCRIPT + ".new", SCRIPT)
    remember(max(new, newest_installed()))
    print("Updated to version %s (%s)" % (vstr(new), why))
    return True


def apply_local_patches(args):
    # 1. a file dragged onto the .exe
    for a in list(args):
        if a.lower().endswith(".py") and os.path.isfile(a) and os.path.abspath(a) != os.path.abspath(SCRIPT):
            install(a, "patch file " + os.path.basename(a))
            args.remove(a)
    # 2. files in the "patch" folder (used once, then moved to patch\applied)
    pdir = os.path.join(HERE, "patch")
    if os.path.isdir(pdir):
        for name in sorted(os.listdir(pdir)):
            p = os.path.join(pdir, name)
            if name.lower().endswith(".py") and os.path.isfile(p):
                install(p, "patch folder")
                os.makedirs(os.path.join(pdir, "applied"), exist_ok=True)
                os.replace(p, os.path.join(pdir, "applied", name))
    # 3. a newer .exe brings a newer checker inside it
    if os.path.exists(BUNDLED) and (not os.path.exists(SCRIPT) or version_of(BUNDLED) > max(version_of(SCRIPT), newest_installed())):
        if os.path.exists(SCRIPT):
            install(BUNDLED, "included in the new .exe")
        else:
            shutil.copyfile(BUNDLED, SCRIPT)
            remember(version_of(SCRIPT))   # poe_prices.py was deleted, not undone: updates start again


def online_update():
    url, cfg = UPDATE_URL, os.path.join(HERE, "launcher.json")
    if os.path.exists(cfg):
        try:
            with open(cfg, encoding="utf-8-sig") as f:   # (-sig: Notepad can put an invisible mark in front)
                url = json.load(f).get("update_url", url)
        except Exception as e:   # most likely meant to turn updates off: don't install one against the user's wish
            print("launcher.json could not be read (%s) - no update check. It should hold exactly: {\"update_url\": \"off\"}" % e)
            return
    if not str(url).strip().lower().startswith("http"):   # "off", "", false, null...
        print("Updates are turned off (launcher.json)")
        return
    try:
        req = lambda u: urllib.request.urlopen(urllib.request.Request(u, headers={"User-Agent": "poe-price-checker-updater"}), timeout=10)
        with req(url) as r:
            man = json.load(r)
        new = tuple(int(x) for x in str(man["version"]).split("."))
        if new <= version_of(SCRIPT):
            return
        if new <= newest_installed():
            print("Version %s was undone here - keeping %s until a newer one is out" % (vstr(new), vstr(version_of(SCRIPT))))
            return
        print("Downloading update %s ..." % vstr(new))
        with req(man["url"]) as r:
            data = r.read()
        if hashlib.sha256(data).hexdigest() != str(man.get("sha256") or "").lower():   # (no checksum: not installed either)
            print("Update download was damaged (checksum mismatch) - skipped")
            return
        tmp = SCRIPT + ".download"
        with open(tmp, "wb") as f:
            f.write(data)
        install(tmp, "online update")
        os.remove(tmp)
    except Exception as e:
        print("Update check failed (%s) - starting the current version" % e)


def first_run_setup():
    """Ask once for the PoE account name: it is used to find your league and to skip your own listings."""
    cfgs = [os.path.join(HERE, "poe_overlay_config.json"), os.path.join(HERE, "poe_craft_config.json")]
    if any(os.path.exists(c) for c in cfgs):
        return
    acc = ""
    try:
        root = tkinter.Tk()
        root.withdraw()
        acc = tkinter.simpledialog.askstring(APP, "Your Path of Exile account name, e.g.  Name#1234\n"
                                             "(used to find your league and to ignore your own listings - you can leave it empty)",
                                             parent=root) or ""
        root.destroy()
    except Exception:
        pass
    for c, hotkey, close in ((cfgs[0], "D", 60), (cfgs[1], "F", 90)):
        with open(c, "w", encoding="utf-8") as f:
            json.dump({"league": "auto", "chaos_per_divine": 130, "accounts": acc.strip(), "hotkey": hotkey,
                       "auto_close_seconds": close, "auto_rate": True, "rate_refresh_minutes": 30,
                       "craft_advisor": hotkey == "F"}, f, indent=2)


def main():
    args = sys.argv[1:]
    child = bool(args) and os.path.abspath(args[0]) == os.path.abspath(SCRIPT)   # the checker starting its own Ctrl+F process
    if child:
        args = args[1:]
    else:
        try:
            apply_local_patches(args)
        except OSError as e:
            print("Could not write in this folder (%s).\nUnzip the price checker somewhere you can write, e.g. the Desktop or Documents, and start it there." % e)
            input("Press Enter to close")
            return
        online_update()
        if not os.path.exists(SCRIPT):
            input("poe_prices.py is missing next to the .exe - press Enter to close")
            return
        if not args:
            try:
                first_run_setup()
            except OSError as e:
                print("Could not write in this folder (%s).\nUnzip the price checker somewhere you can write, e.g. the Desktop or Documents, and start it there." % e)
                input("Press Enter to close")
                return
            print("%s %s   (Ctrl+D = price, Ctrl+F = craft advice; close this window to stop)" % (APP, vstr(version_of(SCRIPT))))
    sys.argv = [SCRIPT] + args
    sys.path.insert(0, HERE)
    try:
        runpy.run_path(SCRIPT, run_name="__main__")
    except KeyboardInterrupt:
        pass
    except SystemExit:
        raise
    except BaseException:
        import traceback
        traceback.print_exc()
        if not child:
            input("\nThe price checker stopped with an error (above). Press Enter to close.")


if __name__ == "__main__":
    main()
