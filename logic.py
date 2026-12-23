"""
Small derived moves, each one a short walk through the kernel. Not trusted.
"""

import kernel as k
from kernel import N, O
from syntax import capp, spine, num, neg, ex_name, show


class Stuck(Exception):
    """A step of a proof did not go through."""


class TimeUp(Exception):
    """One stone has taken too long. Deliberately not a Stuck: nothing may catch it and try again."""


_cited = {}
place_of = {}           # stone -> its position, while several are proved at once
horizon = [None]        # only stones before this position may be used


def visible(name):
    return horizon[0] is None or place_of.get(name, -1) < horizon[0]


def cite(name):
    th = _cited.get(name)
    if th is None:
        if not visible(name):
            raise Stuck('%s comes later than this' % name)
        th = _cited[name] = k.cite(name)
    return th


def have(name):
    return (name in k.theorems or name in k.axioms) and visible(name)


def new_stone():
    """Forget everything remembered from the proof before this one."""
    _cited.clear()
    for f in _on_new:
        f()


_on_new = []


def is_app(t, name, n):
    """If t is `name` applied to n arguments, return them."""
    args = []
    while t.k == '@':
        args.append(t.b)
        t = t.a
    if t.k == 'C' and t.a == name and len(args) == n:
        return args[::-1]
    return None


def head(t):
    while t.k == '@':
        t = t.a
    return t


def is_ex(t):
    """If t is `there exists x, body`, return the predicate."""
    if t.k == '@' and t.a.k == 'C' and t.a.a.startswith('∃'):
        return t.b
    return None


def false():
    return k.const('False')


def apply_pred(P, x):
    return k.app(P, x)


# conj, disj, exists

def conj(a, b):
    return k.mp(k.inst(cite('and_intro'), a.concl, b.concl), a, b)


def left(th):
    p, q = is_app(th.concl, '∧', 2)
    return k.mp(k.inst(cite('and_left'), p, q), th)


def right(th):
    p, q = is_app(th.concl, '∧', 2)
    return k.mp(k.inst(cite('and_right'), p, q), th)


def iff(ab, ba):
    p, q = ab.concl.a, ab.concl.b
    return k.mp(k.inst(cite('iff_intro'), p, q), ab, ba)


def iff_mp(th):
    p, q = is_app(th.concl, '↔', 2)
    return k.mp(k.inst(cite('iff_forward'), p, q), th)


def iff_mpr(th):
    p, q = is_app(th.concl, '↔', 2)
    return k.mp(k.inst(cite('iff_backward'), p, q), th)


def or_left(th, q):
    return k.mp(k.inst(cite('or_left'), th.concl, q), th)


def or_right(p, th):
    return k.mp(k.inst(cite('or_right'), p, th.concl), th)


def or_elim(th, a, b):
    """th: p or q;  a: p -> r;  b: q -> r."""
    p, q = is_app(th.concl, '∨', 2)
    return k.mp(k.inst(cite('or_elim'), p, q, a.concl.b), th, a, b)


def not_intro(th):
    """th: p -> False."""
    return k.mp(k.inst(cite('not_intro'), th.concl.a), th)


def not_elim(th):
    """From not p, the implication p -> False."""
    p, = is_app(th.concl, '¬', 1)
    return k.mp(k.inst(cite('not_elim'), p), th)


def absurd(th, goal):
    """th: False."""
    if goal is false():
        return th
    return k.mp(k.inst(cite('false_elim'), goal), th)


_n = [0]


def fresh(ty, stem='_'):
    _n[0] += 1
    return k.var('%s%d' % (stem, _n[0]), ty)


def ex_intro(goal, t, th):
    """goal: exists x, P x;  th: P t."""
    P = is_ex(goal)
    if P.ty[1] == N and have('exists_intro'):
        return k.mp(k.inst(cite('exists_intro'), P, t), th)
    r, x = fresh(O), fresh(P.ty[1])
    h = k.forall(x, k.imp(k.app(P, x), r))
    raw = k.gen(r, k.intro(h, k.mp(k.inst(k.assume(h), t), th)))
    return k.unfold(raw, goal, [goal.a.a])


def ex_elim(th, step):
    """th: exists x, P x;  step: for all x, P x -> r."""
    P = is_ex(th.concl)
    x = fresh(P.ty[1])
    r = k.open_binder(step.concl, x).b
    if P.ty[1] == N and have('exists_elim'):
        return k.mp(k.inst(cite('exists_elim'), P, r), th, step)
    raw = k.forall(r0 := fresh(O), k.imp(k.forall(x, k.imp(k.app(P, x), r0)), r0))
    return k.mp(k.inst(k.unfold(th, raw, [th.concl.a.a]), r), step)


# equality of numbers

def eq(a, b):
    return capp('=', a, b)


_refl = {}
_on_new.append(_refl.clear)


def refl(a):
    th = _refl.get(a)
    if th is None:
        th = _refl[a] = k.inst(cite('eq_refl'), a)
    return th


def sides(th):
    s = is_app(th.concl, '=', 2)
    if s is None:
        raise Stuck('not an equation: ' + show(th.concl))
    return s


def is_refl(th):
    a, b = sides(th)
    return a is b


def sym(th):
    a, b = sides(th)
    if a is b:
        return th
    return k.mp(k.inst(cite('eq_sym'), a, b), th)


def trans(th1, th2):
    a, b = sides(th1)
    c, d = sides(th2)
    if a is b:
        return th2
    if c is d:
        return th1
    return k.mp(k.inst(cite('eq_trans'), a, b, d), th1, th2)


def subst(P, e, th):
    """e: a = b;  th: P a;  gives P b."""
    a, b = sides(e)
    if a is b:
        return th
    return k.mp(k.inst(cite('subst'), P, a, b), e, th)


def cong(ctx, e):
    """ctx: a function N -> N;  e: a = b;  gives ctx a = ctx b."""
    a, b = sides(e)
    if a is b:
        return refl(k.app(ctx, a))
    z = fresh(N)
    P = k.lam(z, eq(k.app(ctx, a), k.app(ctx, z)))
    return subst(P, e, refl(k.app(ctx, a)))


def replace(t, table):
    """Swap free variables (or any closed subterm) for terms, simultaneously."""
    memo = {}

    def go(t):
        r = table.get(t)
        if r is not None:
            return r
        r = memo.get(t)
        if r is None:
            if t.k in 'VBC':
                r = t
            elif t.k == 'L':
                r = k._lam(t.a, go(t.b))
            elif t.k == '!':
                r = k._all(t.a, go(t.b))
            else:
                r = k._rebuild(t, go(t.a), go(t.b))
            memo[t] = r
        return r
    return go(t)
