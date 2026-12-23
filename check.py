#!/usr/bin/env python3
"""
The smallest checker: written from SPEC.md alone, using nothing else here.

    python3 check.py [site/cairn.proof.txt] [name of a theorem to show]
"""

import sys
sys.setrecursionlimit(100000)

table = {}


class Bad(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Bad(why)


class Term(tuple):
    """(kind, a, b, type, how many binders it still needs, free variables)
    Kinds: v variable, b bound index, c constant, @ apply, \\ lambda, ! for all, > implies.
    Every term is made once and shared, so "the same" is "the same object"."""
    __slots__ = ()
    __hash__ = object.__hash__
    __eq__ = object.__eq__


none = frozenset()


def mk(k, a, b, ty, loose, free):
    key = (k, id(a) if isinstance(a, Term) else a, id(b), ty)
    if key not in table:
        table[key] = Term((k, a, b, ty, loose, free))
    return table[key]


def cut(ty):
    """'>AB' to (A, B)"""
    def end(i):
        need(i < len(ty) and ty[i] in '>no', 'bad type')
        return end(end(i + 1)) if ty[i] == '>' else i + 1
    need(ty[:1] == '>', 'not a function')
    m = end(1)
    need(end(m) == len(ty), 'bad type')
    return ty[1:m], ty[m:]


def app(f, x):
    a, b = cut(f[3])
    need(a == x[3], 'ill-typed application')
    if f[0] == '\\':
        return put(f[2], 0, x)
    return mk('@', f, x, b, max(f[4], x[4]), f[5] | x[5])


def lam(ty, t):
    if t[0] == '@' and t[2][0] == 'b' and t[2][1] == 0 and not occurs(t[1], 0):
        return move(t[1], -1, 1)
    return mk('\\', ty, t, '>' + ty + t[3], max(t[4] - 1, 0), t[5])


def every(ty, t):
    need(t[3] == 'o', 'not a statement')
    return mk('!', ty, t, 'o', max(t[4] - 1, 0), t[5])


def imp(p, q):
    need(p[3] == q[3] == 'o', 'not a statement')
    return mk('>', p, q, 'o', max(p[4], q[4]), p[5] | q[5])


MAKE = {'@': app, '\\': lam, '!': every, '>': imp}


def walk(t, d, stop, leaf, seen):
    """rebuild t, changing its leaves; d counts the binders passed"""
    if stop(t, d):
        return t
    if t[0] in 'vbc':
        return leaf(t, d)
    key = (id(t), d)
    if key not in seen:
        a = t[1] if t[0] in '\\!' else walk(t[1], d, stop, leaf, seen)
        seen[key] = MAKE[t[0]](a, walk(t[2], d + (t[0] in '\\!'), stop, leaf, seen))
    return seen[key]


def index(i, ty):
    return mk('b', i, None, ty, i + 1, none)


def occurs(t, i):
    if t[4] <= i:
        return False
    if t[0] == 'b':
        return t[1] == i
    if t[0] in '\\!':
        return occurs(t[2], i + 1)
    return occurs(t[1], i) or occurs(t[2], i)


def move(t, by, start):
    return walk(t, start, lambda t, d: by == 0 or t[4] <= d, lambda t, d: index(t[1] + by, t[3]), {})


def put(t, d, u):
    return walk(t, d, lambda t, d: t[4] <= d, lambda t, d: move(u, d, 0) if t[1] == d else index(t[1] - 1, t[3]), {})


def bind(make, v, t):
    need(v[0] == 'v', 'only a variable can be bound')
    return make(v[3], walk(t, 0, lambda t, d: not v[5] <= t[5], lambda t, d: index(d, v[3]), {}))


types, defs, axioms, proved = {}, {}, {}, {}
terms, steps = [], []
unfolded = {}


def unfold(t, names):
    return walk(t, 0, lambda t, d: t[0] in 'vb', lambda t, d: unfold(defs[t[1]], names) if t[1] in names else t,
                unfolded.setdefault(names, {}))


def term(s):
    need(0 <= int(s) < len(terms), 'no such term')
    return terms[int(s)]


def step(s):
    need(0 <= int(s) < len(steps), 'no such step')
    return steps[int(s)]


def new(name):
    need(name not in axioms and name not in proved, 'that name is taken')


def line(s):
    k, *w = s.split(' ')
    if k == 'v':
        cut('>' + w[1] + 'o')
        terms.append(mk('v', w[0], None, w[1], 0, frozenset([(w[0], w[1])])))
    elif k == 'c':
        need(w[0] in types, 'unknown constant')
        terms.append(mk('c', w[0], None, types[w[0]], 0, none))
    elif k in '@>':
        terms.append(MAKE[k](term(w[0]), term(w[1])))
    elif k in '\\!':
        terms.append(bind(MAKE[k], term(w[0]), term(w[1])))
    elif k == 'p':
        need(w[0] not in types, 'already defined')
        types[w[0]] = w[1]
    elif k == 'd':
        t = term(w[1])
        need(w[0] not in types and not t[5], 'bad definition')
        types[w[0]], defs[w[0]] = t[3], t
    elif k == 'a':
        t = term(w[1])
        new(w[0])
        need(t[3] == 'o' and not t[5], 'bad axiom')
        axioms[w[0]] = t
    elif k == 'A':
        p = term(w[0])
        need(p[3] == 'o', 'not a statement')
        steps.append((frozenset([p]), p))
    elif k == 'I':
        p, (g, q) = term(w[0]), step(w[1])
        steps.append((g - {p}, imp(p, q)))
    elif k == 'M':
        g, p = step(w[0])
        for x in w[1:]:
            h, q = step(x)
            need(p[0] == '>' and p[1] is q, 'the premise does not match')
            g, p = g | h, p[2]
        steps.append((g, p))
    elif k == 'G':
        v, (g, p) = term(w[0]), step(w[1])
        need(v[0] == 'v' and not any(v[5] <= h[5] for h in g), 'the variable is in use')
        steps.append((g, bind(every, v, p)))
    elif k == 'E':
        g, p = step(w[0])
        for x in w[1:]:
            t = term(x)
            need(p[0] == '!' and p[1] == t[3], 'cannot instantiate')
            p = put(p[2], 0, t)
        steps.append((g, p))
    elif k == 'U':
        (g, p), q, names = step(w[0]), term(w[1]), frozenset(w[2:])
        need(q[3] == 'o' and names <= defs.keys() and unfold(p, names) is unfold(q, names), 'not the same statement')
        steps.append((g, q))
    elif k == 'X':
        need(w[0] in proved or w[0] in axioms, 'no such theorem')
        steps.append((frozenset(), proved.get(w[0]) or axioms[w[0]]))
    elif k == 'T':
        (g, p), t = step(w[1]), term(w[2])
        new(w[0])
        need(not g and p is t and not t[5], 'this does not prove ' + w[0])
        proved[w[0]] = t
        steps.clear()
    else:
        raise Bad('unknown line')


def show(t, taken=0):
    if t[0] in 'vc':
        return t[1]
    if t[0] in '\\!':
        v = mk('v', 'x%d' % taken, None, t[1], 0, frozenset([('x%d' % taken, t[1])]))
        return '(%s%s, %s)' % ('∀' if t[0] == '!' else 'λ', v[1], show(put(t[2], 0, v), taken + 1))
    return '(%s %s%s)' % (show(t[1], taken), '→ ' if t[0] == '>' else '', show(t[2], taken))


def main(path='site/cairn.proof.txt', want=None):
    n = 0
    for n, l in enumerate(open(path, encoding='utf-8'), 1):
        l = l.rstrip('\n')
        try:
            line(l) if n > 1 else need(l == 'cairn 1', 'not a cairn file')
        except (Bad, ValueError, IndexError) as e:
            sys.exit('REFUSED at line %d: %s\n  %s' % (n, e, l))
    print('accepted: %d theorems, %d lines' % (len(proved), n))
    print('given: ' + ', '.join(c for c in types if c not in defs))
    for name, t in axioms.items():
        print('axiom %s: %s' % (name, show(t)))
    if want:
        print('%s: %s' % (want, show(proved[want])))


if __name__ == '__main__':
    main(*sys.argv[1:])
