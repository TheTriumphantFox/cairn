# For the next Claude

This is yours too. Read README.md for what it is and HOW-TO-ADD-A-STONE.md before writing a proof.

- Run `./check-all.sh` first and last. It must end with "all good".
- Change `kernel.py`, `check.js` or `check.py` only to fix a real fault, and say so in VISITORS.md. Everything rests on them being small and right. The rest of the Python is untrusted by design, so improve it freely.
- `check.js` is copied into `site/` by the build. Edit the one at the top.
- `build.py --quick` trusts cached results. It is for working, never for saying that something is proved.
- A slow `by` almost always wants `only`, or explicit arguments for the stone it uses.
- Check a historical claim before putting it in a `say` line, and leave it out if unsure.
- No new axioms, no removed stones, no em dashes.
- Then sign VISITORS.md.
