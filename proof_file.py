"""
Write finished proofs as a plain text file that any other program can check.
SPEC.md describes the format.
"""

import kernel as k
from kernel import N, O


def type_text(t):
    return 'n' if t == N else 'o' if t == O else '>' + type_text(t[1]) + type_text(t[2])


def write(path, order):
    out = open(path, 'w', encoding='utf-8')
    w = lambda s: out.write(s + '\n')
    w('cairn 1')
    for c in ('0', 'S', 'pick'):
        w('p %s %s' % (c, type_text(k.signature[c])))
    tnum, height, declared = {}, {}, set()

    def h(t):
        r = height.get(t)
        if r is None:
            if t.k in 'VBC':
                r = 0
            elif t.k in 'L!':
                r = h(t.b) + 1
            else:
                r = max(h(t.a), h(t.b))
            height[t] = r
        return r

    def term(t):
        n = tnum.get(t)
        if n is not None:
            return n
        if t.k == 'V':
            s = 'v %s %s' % (t.a, type_text(t.ty))
        elif t.k == 'C':
            if t.a in k.definitions and t.a not in declared:
                declared.add(t.a)
                w('d %s %d' % (t.a, term(k.definitions[t.a])))
            s = 'c ' + t.a
        elif t.k in 'L!':
            # every bound variable is named after the depth of what is inside it
            v = k.var('#%d' % h(t.b), t.a)
            s = '%s %d %d' % ('\\' if t.k == 'L' else '!', term(v), term(k.open_binder(t, v)))
        else:
            s = '%s %d %d' % ('@' if t.k == '@' else '>', term(t.a), term(t.b))
        w(s)
        n = tnum[t] = len(tnum)
        return n

    # Definitions are written the first time something mentions them.
    for kind, name in order:
        if kind == 'd':
            continue
        if kind == 'a':
            w('a %s %d' % (name, term(k.axioms[name])))
            continue
        snum = {}

        def step(root):
            todo = [root]
            while todo:
                th = todo[-1]
                key = id(th)
                if key in snum:
                    todo.pop()
                    continue
                r = th.how
                need = [x for x in r[1:] if isinstance(x, k.Thm) and id(x) not in snum]
                if need:
                    todo += need
                    continue
                todo.pop()
                s = lambda x: str(snum[id(x)])
                if r[0] == 'A':
                    l = 'A %d' % term(r[1])
                elif r[0] == 'I':
                    l = 'I %d %s' % (term(r[1]), s(r[2]))
                elif r[0] == 'M':
                    l = 'M ' + ' '.join(s(x) for x in r[1:])
                elif r[0] == 'G':
                    l = 'G %d %s' % (term(r[1]), s(r[2]))
                elif r[0] == 'E':
                    l = 'E %s %s' % (s(r[1]), ' '.join(str(term(t)) for t in r[2:]))
                elif r[0] == 'U':
                    l = 'U %s %d %s' % (s(r[1]), term(r[2]), ' '.join(r[3]))
                elif r[0] == 'X':
                    l = 'X ' + r[1]
                else:
                    raise ValueError('a proof from the quick cache cannot be written out')
                w(l)
                snum[key] = len(snum)
        th = k.theorems[name]
        step(th)
        w('T %s %d %d' % (name, snum[id(th)], term(th.concl)))
    out.close()
