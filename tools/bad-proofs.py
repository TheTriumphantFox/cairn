"""The files in bad-proofs.txt, given to check.py. Each breaks one rule and must be refused."""
import os
import runpy

here = os.path.dirname(os.path.abspath(__file__))
wrong = n = 0
for block in open(os.path.join(here, 'bad-proofs.txt'), encoding='utf-8').read().split('\n= ')[1:]:
    title, *lines = [l for l in block.split('\n') if l]
    c = runpy.run_path(os.path.join(here, '..', 'check.py'))
    refused = None
    for l in ['p 0 n', 'p S >nn', 'p pick >>non'] + lines:
        try:
            c['line'](l)
        except (c['Bad'], ValueError, IndexError) as e:
            refused = str(e)
            break
    ok = ('must be accepted' in title) == (refused is None)
    n, wrong = n + 1, wrong + (not ok)
    if not ok:
        print('WRONG  %s: %s' % (title, refused or 'accepted'))
print('%d files, %d wrong' % (n, wrong))
raise SystemExit(wrong > 0)
