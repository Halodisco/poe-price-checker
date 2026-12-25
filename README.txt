PoE Price Checker  (Path of Exile 1, Windows)
=============================================

START
  1. Unzip this folder anywhere (e.g. Desktop) - keep it as its own folder, the checker saves its settings and a
     few small working files in it.
  2. Double-click "PoE Price Checker.exe". On the first start it asks for your PoE account name (Name#1234) - optional,
     it is used to find your league and to ignore your own listings.
     Windows may show "Windows protected your PC" (the .exe is not signed): click "More info" -> "Run anyway".
  3. The game must be in English. Play PoE in "Windowed" or "Windowed Fullscreen" (not exclusive Fullscreen).
       Ctrl+D  over an item = price box
       Ctrl+F  over an item = craft advice (what a bench craft / 6-link adds after its cost; takes 10-20 s)
     Keep the black window open while you play; close it to stop.

SETTINGS
  poe_overlay_config.json (Ctrl+D) and poe_craft_config.json (Ctrl+F), created on the first start.
  Open with Notepad: account name, hotkey letter, league ("auto" or a fixed name), auto close seconds.

UPDATES (patches)
  Automatic: every time you start the .exe it checks for a newer version online and installs it
  (the window shows "Updated to version ..."). Nothing to do.
  By hand (if you get a file like  poe_prices_v1.0.1.py):
    - drag it onto "PoE Price Checker.exe", or
    - put it in a folder named "patch" next to the .exe and start the .exe.
  The window shows "Updated to version ...". The previous version is kept as poe_prices.py.bak
  (to undo: delete poe_prices.py and rename poe_prices.py.bak to poe_prices.py).
  An undone version is not downloaded again; the next newer one is. An .exe older than 1.0.55 does download it again: to stop
  that, make a text file launcher.json next to the .exe with   {"update_url": "off"}   and delete it to get updates again.

NOTES
  It prices rares and uniques from trade site listings; gems, currency, fragments and divination
  cards use poe.ninja prices.
  Maps, logbooks, heist contracts and blueprints, scarabs, and magic or normal items are not supported.
  It searches the official trade site; it spaces its searches to stay under GGG's rate limits.
  Don't price-check very fast for long stretches, or the trade site may lock you out for a few minutes.
