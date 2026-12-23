#!/usr/bin/env python3
"""
Build the cairn: read stones/*.stone in order, prove everything, write the
proofs to site/cairn.proof.txt and the book to site/book.json.

    python3 build.py            prove everything from the ground up
    python3 build.py --quick    while working: trust proofs that passed before
    python3 build.py --only X   while working: stop after the stone called X
"""

import glob
import hashlib
import json
import os
import shutil
import signal
import sys
import time

import kernel as k
import logic
import script
import syntax as sx
from script import read_tree, run, Ctx, ProofError
from syntax import parse, tokenize, Parser

HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, 'build', 'quick.json')


LIMIT = 8        # seconds one stone may take before it is called stuck
WORKERS = 3


def too_slow(*_):
    raise logic.TimeUp()


signal.signal(signal.SIGALRM, too_slow)


def prove(proof, formula):
    """The proof of one stone, or a ProofError."""
    logic.new_stone()
    signal.alarm(LIMIT)
    try:
        return run(proof, Ctx({}, {}), formula)
    except logic.TimeUp as e:
        line, text = e.args or (proof[0].line, '')
        raise ProofError('this took more than %d seconds\n    in: %s' % (LIMIT, text), line)
    finally:
        signal.alarm(0)


jobs = {}


def job(name):
    """Prove one stone in a worker process; its elders are taken as proved."""
    proof, formula, pos = jobs[name]
    logic.horizon[0] = pos
    t0 = time.time()
    try:
        th = prove(proof, formula)
        uses, steps = used_names(th)
        return name, None, uses, steps, time.time() - t0
    except ProofError as e:
        return name, (e.line, e.msg), [], 0, time.time() - t0
    except Exception as e:
        return name, (proof[0].line, 'the builder itself failed: %r' % e), [], 0, time.time() - t0


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()[:16]


def split_item(node):
    """prose and proof lines of an item"""
    say, why, proof = '', '', []
    for c in node.kids:
        w, _, t = c.text.partition(' ')
        if w == 'say':
            say = t
        elif w == 'why' and not proof:
            why = t
        else:
            proof.append(c)
    return say, why, proof


def used_names(th):
    """the stones a proof cites, and its number of steps"""
    seen, names, todo = set(), [], [th]
    while todo:
        t = todo.pop()
        if id(t) in seen:
            continue
        seen.add(id(t))
        if t.how[0] == 'X':
            names.append(t.how[1])
        for x in t.how[1:]:
            if isinstance(x, k.Thm):
                todo.append(x)
    return sorted(set(names)), len(seen)


def main():
    quick = '--quick' in sys.argv
    only = sys.argv[sys.argv.index('--only') + 1] if '--only' in sys.argv else None
    os.makedirs(os.path.join(HERE, 'build'), exist_ok=True)
    cache = {}
    if os.path.exists(CACHE):
        cache = json.load(open(CACHE))
    new_cache = dict(cache)
    book, failures, stmt_of, keys = [], 0, {}, {}
    start = time.time()

    for path in sorted(glob.glob(os.path.join(HERE, 'stones', '*.stone'))):
        src = open(path, encoding='utf-8').read()
        srclines = src.split('\n')
        fname = os.path.basename(path)
        nodes = read_tree(src)
        for i, node in enumerate(nodes):
            word, _, tail = node.text.partition(' ')
            stop = (nodes[i + 1].line if i + 1 < len(nodes) else len(srclines) + 1) - 1
            text = '\n'.join(srclines[node.line - 1:stop]).rstrip()
            # section comments belong to what follows them
            while text.split('\n')[-1].startswith('--'):
                text = '\n'.join(text.split('\n')[:-1]).rstrip()
            if word == '#':
                book.append({'kind': 'chapter', 'title': tail, 'file': fname})
                continue
            if word == 'note':
                book.append({'kind': 'note', 'text': tail})
                continue
            say, why, proof = split_item(node)
            if word == 'define':
                before = set(k.signature)
                left, _, right = tail.partition(':=')
                toks = tokenize(left)
                name = toks[0]
                p = Parser(toks[1:], {})
                vs = [v for v, g in p.binders()[0]] if len(toks) > 1 else []
                body = parse(right, {v.a: v for v in vs})
                for v in reversed(vs):
                    body = sx.lam(v, body)
                k.define(name, body)
                stmt_of[name] = tail
                book.append({'kind': 'definition', 'name': name, 'text': tail, 'say': say, 'line': node.line})
                continue
            if word not in ('axiom', 'theorem'):
                raise SystemExit('%s:%d: cannot read %s' % (fname, node.line, node.text))
            name, _, stmt = tail.partition(':')
            name, stmt = name.strip(), stmt.strip()
            before = set(k.signature)
            formula = parse(stmt)
            stmt_of[name] = stmt
            if word == 'axiom':
                k.axiom(name, formula)
                book.append({'kind': 'axiom', 'name': name, 'text': stmt, 'say': say, 'line': node.line})
                continue
            key = digest(text)
            old = cache.get(name)
            t0 = time.time()
            before = set(k.signature)
            entry = {'kind': 'theorem', 'name': name, 'text': stmt, 'say': say, 'why': why, 'line': node.line,
                     'file': fname, 'source': text, 'uses': [], 'steps': 0}
            book.append(entry)
            if quick:
                # take the statement on trust for now; what changed is proved below, several at a time
                k.place(name, k.Thm(k._key, frozenset(), formula, ('quick',)), formula)
                logic.place_of[name] = len(logic.place_of)
                if old and old['key'] == key and all(stmt_of.get(d) == s for d, s in old['deps'].items()):
                    entry['uses'], entry['steps'] = list(old['deps']), old['steps']
                else:
                    jobs[name] = (proof, formula, logic.place_of[name])
                    keys[name] = (key, fname)
                continue
            try:
                th = prove(proof, formula)
                k.place(name, th, formula)
            except ProofError as e:
                raise SystemExit('%s:%s  %s\n    %s' % (fname, e.line, name, e.msg))
            entry['uses'], entry['steps'] = used_names(th)
            new_cache[name] = {'key': key, 'deps': {u: stmt_of[u] for u in entry['uses']}, 'steps': entry['steps']}
            dt = time.time() - t0
            if dt > 2:
                print('  %-32s %6.1f s  %7d moves' % (name, dt, entry['steps']))
            if name == only:
                break
        else:
            continue
        break
    if jobs:
        import multiprocessing
        entries = {b['name']: b for b in book if b['kind'] == 'theorem'}
        with multiprocessing.get_context('fork').Pool(WORKERS, os.nice, (10,)) as pool:
            for name, err, uses, steps, dt in pool.imap_unordered(job, list(jobs)):
                key, fname = keys[name]
                if err:
                    failures += 1
                    new_cache.pop(name, None)
                    print('\n%s:%s  %s  (%.1f s)\n    %s' % (fname, err[0], name, dt, err[1]), flush=True)
                    continue
                if dt > 2:
                    print('  slow: %-32s %.1f s  %d moves' % (name, dt, steps), flush=True)
                entries[name]['uses'], entries[name]['steps'] = uses, steps
                new_cache[name] = {'key': key, 'deps': {u: stmt_of[u] for u in uses}, 'steps': steps}
    json.dump(new_cache, open(CACHE, 'w'), ensure_ascii=False)
    n = sum(b['kind'] == 'theorem' for b in book)
    total = sum(b.get('steps', 0) for b in book)
    print('%d stones, %d failed, %d moves, %.1f s%s' % (n, failures, total, time.time() - start, ' (quick)' if quick else ''))
    if failures:
        raise SystemExit(1)
    if not quick and not only:
        import courses
        import proof_file
        rows = courses.lay([(b['name'], b['uses']) for b in book if b['kind'] == 'theorem'])
        level = {n: i for i, row in enumerate(rows) for n in row}
        for b in book:
            if b['kind'] == 'theorem':
                b['course'] = level[b['name']]
        from_ground = [('a', a) for a in k.axioms] + [('t', n) for row in rows for n in row]
        proof_file.write(os.path.join(HERE, 'site', 'cairn.proof.txt'), from_ground)
        with open(os.path.join(HERE, 'site', 'book.json'), 'w', encoding='utf-8') as f:
            f.write('[\n' + ',\n'.join(json.dumps(b, ensure_ascii=False) for b in book) + '\n]\n')
        shutil.copy(os.path.join(HERE, 'check.js'), os.path.join(HERE, 'site', 'check.js'))
        print('%d courses: %s' % (len(rows), ' '.join(str(len(r)) for r in rows)))


if __name__ == '__main__':
    main()
