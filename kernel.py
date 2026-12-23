"""
The kernel. This is the only part of Cairn that has to be right.

It knows two logical symbols, "implies" and "for all", and seven moves. There is
no built-in "and", "or", "not", "there exists" or "equals": those are ordinary
definitions made in stones/01-logic.stone, and everything known about them is
proved from the seven moves below.

    assume    p                          gives   {p} |- p
    intro     G |- q                     gives   G - {p} |- p -> q
    mp        G |- p -> q  and  D |- p   gives   G + D |- q
    gen       G |- p   (x not free in G) gives   G |- for all x, p
    inst      G |- for all x, p          gives   G |- p with t for x
    unfold    G |- p                     gives   G |- q, when p and q become the
                                         same once some definitions are expanded
    cite      a theorem already placed, or an axiom

The language of formulas is Church's simple theory of types: every term has a
type, built from N (numbers) and Prop (statements) with A -> B. Terms are kept
in beta-eta normal form at all times, so "the same statement" means "the same
object in memory".

Everything else in this repository (the proof language, the automation) only
ever calls these functions. If the automation is wrong, proofs fail; they do
not become false.
"""

import sys
sys.setrecursionlimit(100000)


class KernelError(Exception):
    pass


# ---------------------------------------------------------------- types
# A type is 'N', 'o' (Prop) or a tuple ('>', A, B). Tuples are interned.

N, O = 'N', 'o'
_types = {}


def arrow(a, b):
    k = ('>', a, b)
    return _types.setdefault(k, k)


# ---------------------------------------------------------------- terms
# Bound variables are de Bruijn indices, so renaming never matters.

class Term:
    """k is the kind:
    V variable    a = name
    B bound       a = index
    C constant    a = name
    @ apply       a = function, b = argument
    L lambda      a = type of the variable, b = body
    ! for all     a = type of the variable, b = body
    > implies     a, b = the two sides
    """
    __slots__ = ('k', 'a', 'b', 'ty', 'loose', 'fv', 'n')


_terms = {}


def _mk(k, a, b, ty, loose, fv):
    key = (k, a, b, ty)
    t = _terms.get(key)
    if t is None:
        t = Term()
        t.k, t.a, t.b, t.ty, t.loose, t.fv = k, a, b, ty, loose, fv
        t.n = len(_terms)
        _terms[key] = t
    return t


_none = frozenset()


def _join(s, t):
    if s is t or not t:
        return s
    if not s:
        return t
    if t <= s:
        return s
    if s <= t:
        return t
    return s | t


def var(name, ty):
    t = _mk('V', name, None, ty, 0, None)
    if t.fv is None:
        t.fv = frozenset((t,))
    return t


def _bound(i, ty):
    return _mk('B', i, None, ty, i + 1, _none)


def const(name):
    if name not in signature:
        raise KernelError('unknown constant ' + name)
    return _mk('C', name, None, signature[name], 0, _none)


def app(f, x):
    if type(f.ty) is not tuple or f.ty[1] != x.ty:
        raise KernelError('ill-typed application')
    if f.k == 'L':
        return _subst(f.b, 0, x)
    return _mk('@', f, x, f.ty[2], max(f.loose, x.loose), _join(f.fv, x.fv))


def _lam(ty, body):
    # eta: (x => f x) is f
    if body.k == '@' and body.b.k == 'B' and body.b.a == 0 and not _uses(body.a, 0):
        return _shift(body.a, -1, 1)
    return _mk('L', ty, body, arrow(ty, body.ty), max(body.loose - 1, 0), body.fv)


def _all(ty, body):
    if body.ty != O:
        raise KernelError('"for all" needs a statement')
    return _mk('!', ty, body, O, max(body.loose - 1, 0), body.fv)


def imp(p, q):
    if p.ty != O or q.ty != O:
        raise KernelError('"implies" needs two statements')
    return _mk('>', p, q, O, max(p.loose, q.loose), _join(p.fv, q.fv))


def _rebuild(t, a, b):
    if a is t.a and b is t.b:
        return t
    return app(a, b) if t.k == '@' else imp(a, b)


def _uses(t, i):
    """Does the loose index i occur in t?"""
    if t.loose <= i:
        return False
    if t.k == 'B':
        return t.a == i
    if t.k in 'L!':
        return _uses(t.b, i + 1)
    return _uses(t.a, i) or _uses(t.b, i)


def _shift(t, by, cut):
    """Add `by` to every loose index that is at least `cut`."""
    if t.loose <= cut or by == 0:
        return t
    if t.k == 'B':
        return _bound(t.a + by, t.ty)
    if t.k == 'L':
        return _lam(t.a, _shift(t.b, by, cut + 1))
    if t.k == '!':
        return _all(t.a, _shift(t.b, by, cut + 1))
    return _rebuild(t, _shift(t.a, by, cut), _shift(t.b, by, cut))


def _subst(t, d, u):
    """Put u where the loose index d is, and close the gap."""
    memo = {}

    def go(t, d):
        if t.loose <= d:
            return t
        key = (t, d)
        r = memo.get(key)
        if r is None:
            if t.k == 'B':
                r = _shift(u, d, 0) if t.a == d else _bound(t.a - 1, t.ty)
            elif t.k == 'L':
                r = _lam(t.a, go(t.b, d + 1))
            elif t.k == '!':
                r = _all(t.a, go(t.b, d + 1))
            else:
                r = _rebuild(t, go(t.a, d), go(t.b, d))
            memo[key] = r
        return r
    return go(t, d)


def _abstract(t, v):
    """Turn the free variable v into a loose index."""
    memo = {}

    def go(t, d):
        if v not in t.fv:
            return t
        key = (t, d)
        r = memo.get(key)
        if r is None:
            if t is v:
                r = _bound(d, v.ty)
            elif t.k == 'L':
                r = _lam(t.a, go(t.b, d + 1))
            elif t.k == '!':
                r = _all(t.a, go(t.b, d + 1))
            else:
                r = _rebuild(t, go(t.a, d), go(t.b, d))
            memo[key] = r
        return r
    return go(t, 0)


def lam(v, body):
    return _lam(v.ty, _abstract(body, v))


def forall(v, body):
    return _all(v.ty, _abstract(body, v))


def open_binder(t, u):
    """The body of a lambda or a "for all", with u for its variable."""
    if t.k not in 'L!' or u.ty != t.a or u.loose:
        raise KernelError('cannot open this binder')
    return _subst(t.b, 0, u)


# ---------------------------------------------------------------- what is on the ground

signature = {'0': N, 'S': arrow(N, N), 'pick': arrow(arrow(N, O), N)}
definitions = {}    # constant -> closed term
axioms = {}         # name -> closed formula
theorems = {}       # name -> Thm


def define(name, body):
    if name in signature:
        raise KernelError(name + ' is already defined')
    if body.fv or body.loose:
        raise KernelError('a definition must be closed')
    signature[name] = body.ty
    definitions[name] = body


def axiom(name, formula):
    if name in axioms or name in theorems:
        raise KernelError(name + ' is already taken')
    if formula.fv or formula.loose or formula.ty != O:
        raise KernelError('an axiom must be a closed statement')
    axioms[name] = formula


_unfold_memo = {}


def expand(t, names):
    """Replace the named constants by their definitions, all the way down."""
    memo = _unfold_memo.setdefault(names, {})

    def go(t):
        r = memo.get(t)
        if r is None:
            if t.k == 'C':
                r = go(definitions[t.a]) if t.a in names else t
            elif t.k in 'VB':
                r = t
            elif t.k == 'L':
                r = _lam(t.a, go(t.b))
            elif t.k == '!':
                r = _all(t.a, go(t.b))
            else:
                r = _rebuild(t, go(t.a), go(t.b))
            memo[t] = r
        return r
    return go(t)


# ---------------------------------------------------------------- the seven moves

class Thm:
    """hyps |- concl. Only the functions below may make one."""
    __slots__ = ('hyps', 'concl', 'how')

    def __init__(self, key, hyps, concl, how):
        if key is not _key:
            raise KernelError('theorems are proved, not declared')
        self.hyps, self.concl, self.how = hyps, concl, how


_key = object()


def assume(p):
    if p.ty != O or p.loose:
        raise KernelError('only a statement can be assumed')
    return Thm(_key, frozenset((p,)), p, ('A', p))


def intro(p, th):
    if p.ty != O or p.loose:
        raise KernelError('only a statement can be discharged')
    return Thm(_key, th.hyps - {p}, imp(p, th.concl), ('I', p, th))


def mp(th, *args):
    hyps, c = th.hyps, th.concl
    for a in args:
        if c.k != '>' or c.a is not a.concl:
            raise KernelError('the premise does not match')
        hyps, c = _join(hyps, a.hyps), c.b
    return Thm(_key, hyps, c, ('M', th) + args)


def gen(v, th):
    if v.k != 'V' or any(v in h.fv for h in th.hyps):
        raise KernelError('the variable is still in use by an assumption')
    return Thm(_key, th.hyps, forall(v, th.concl), ('G', v, th))


def inst(th, *terms):
    c = th.concl
    for t in terms:
        if c.k != '!':
            raise KernelError('nothing to instantiate')
        c = open_binder(c, t)
    return Thm(_key, th.hyps, c, ('E', th) + terms)


def unfold(th, target, names):
    names = frozenset(names)
    if target.loose or expand(th.concl, names) is not expand(target, names):
        raise KernelError('these do not become the same statement')
    return Thm(_key, th.hyps, target, ('U', th, target, tuple(sorted(names))))


def cite(name):
    if name in theorems:
        return Thm(_key, _none, theorems[name].concl, ('X', name))
    if name in axioms:
        return Thm(_key, _none, axioms[name], ('X', name))
    raise KernelError('nothing called ' + name)


def place(name, th, statement):
    """Put a finished stone on the pile."""
    if name in theorems or name in axioms:
        raise KernelError(name + ' is already taken')
    if th.hyps or th.concl.fv or th.concl is not statement:
        raise KernelError('this does not prove ' + name)
    theorems[name] = th
