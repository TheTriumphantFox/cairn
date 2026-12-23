"""
Arithmetic that writes its own proofs. Not trusted.

norm(t)     rewrites a number expression to a sorted polynomial, with a proof
ring(a, b)  proves a = b when both sides are the same polynomial
Arith       proves =, <=, <, their negations, or False from facts of that kind,
            by finding a combination of them that adds up to something absurd
"""

from fractions import Fraction
import kernel as k
from kernel import N
from syntax import capp, num, as_num, spine, show
from logic import *
import logic

ONE = None


def plus(a, b):
    return capp('+', a, b)


def times(a, b):
    return capp('*', a, b)


# ---------------------------------------------------------------- polynomials
# A monomial is a sorted tuple of atoms; a polynomial is a sorted tuple of
# (monomial, coefficient) followed by its constant. As a term the polynomial is
#   (x * (y * 1)) * 3  +  ( ... + constant)

_akey = {}


def akey(t):
    s = _akey.get(t)
    if s is None:
        def go(t):
            if t.k in 'VC':
                return t.a
            if t.k == 'B':
                return '#%d' % t.a
            if t.k == '@':
                return '(%s %s)' % (go(t.a), go(t.b))
            if t.k == '>':
                return '(%s>%s)' % (go(t.a), go(t.b))
            return '%s.%s' % (t.k, go(t.b))
        s = go(t)
        s = _akey[t] = (len(s), s)
    return s


def mkey(m):
    return (-len(m),) + tuple(akey(a) for a in m)


_mt, _pt = {}, {}


def mono_term(m):
    t = _mt.get(m)
    if t is None:
        t = _mt[m] = num(1) if not m else times(m[0], mono_term(m[1:]))
    return t


def poly_term(p):
    t = _pt.get(p)
    if t is None:
        if len(p) == 1:
            t = num(p[0])
        else:
            m, c = p[0]
            t = plus(times(mono_term(m), num(c)), poly_term(p[1:]))
        _pt[p] = t
    return t


def L(name, *ts):
    return k.inst(cite(name), *ts)


_num = {}
logic._on_new.append(_num.clear)


def num_add(a, b):
    """|- a + b = c for literals."""
    key = ('+', a, b)
    th = _num.get(key)
    if th is None:
        A = num(a)
        if b == 0:
            th = L('add_zero', A)
        else:
            th = k.mp(L('literal_add', A, num(b - 1), num(a + b - 1)), num_add(a, b - 1))
        _num[key] = th
    return th


def num_mul(a, b):
    key = ('*', a, b)
    th = _num.get(key)
    if th is None:
        A = num(a)
        if b == 0:
            th = L('mul_zero', A)
        else:
            th = k.mp(L('literal_mul', A, num(b - 1), num(a * (b - 1)), num(a * b)),
                      num_mul(a, b - 1), num_add(a * (b - 1), a))
        _num[key] = th
    return th


def rhs(th):
    return th.concl.b


def padd(p, q):
    """returns (r, |- p + q = r)"""
    P, Q = poly_term(p), poly_term(q)
    if len(p) == 1 and len(q) == 1:
        return (p[0] + q[0],), num_add(p[0], q[0])
    if q == (0,):
        return p, L('add_zero', P)
    if p == (0,):
        return q, L('zero_add', Q)
    kp = mkey(p[0][0]) if len(p) > 1 else None
    kq = mkey(q[0][0]) if len(q) > 1 else None
    if kq is None or (kp is not None and kp < kq):
        r, th = padd(p[1:], q)
        return (p[0],) + r, k.mp(L('poly_add_left', P.a.b, P.b, Q, rhs(th)), th)
    if kp is None or kq < kp:
        r, th = padd(p, q[1:])
        return (q[0],) + r, k.mp(L('poly_add_right', Q.a.b, P, Q.b, rhs(th)), th)
    m, a = p[0]
    b = q[0][1]
    r, th = padd(p[1:], q[1:])
    return ((m, a + b),) + r, k.mp(
        L('poly_add_both', mono_term(m), num(a), num(b), num(a + b), P.b, Q.b, rhs(th)),
        num_add(a, b), th)


def mmul(m, n):
    """monomials: returns (r, |- m * n = r)"""
    M, W = mono_term(m), mono_term(n)
    if not m:
        return n, L('one_mul', W)
    if not n:
        return m, L('mul_one', M)
    if akey(m[0]) <= akey(n[0]):
        r, th = mmul(m[1:], n)
        return (m[0],) + r, k.mp(L('mono_mul_left', m[0], M.b, W, rhs(th)), th)
    r, th = mmul(m, n[1:])
    return (n[0],) + r, k.mp(L('mono_mul_right', n[0], M, W.b, rhs(th)), th)


def pscale(m, a, q):
    """(m*a) * q"""
    M, A = mono_term(m), num(a)
    if len(q) == 1:
        c = q[0]
        if c == 0:
            return (0,), L('mul_zero', times(M, A))
        return ((m, a * c), 0), k.mp(L('poly_scale_const', M, A, num(c), num(a * c)), num_mul(a, c))
    (n, b), Q = q[0], poly_term(q[1:])
    r1, t1 = mmul(m, n)
    r2, t2 = pscale(m, a, q[1:])
    first = ((r1, a * b), 0)
    r3, t3 = padd(first, r2)
    return r3, k.mp(L('poly_scale', M, A, mono_term(n), num(b), Q, rhs(t1), num(a * b), rhs(t2), rhs(t3)),
                    t1, num_mul(a, b), t2, t3)


def cscale(c, q):
    """c * q for a literal c"""
    if c == 0:
        return (0,), L('zero_mul', poly_term(q))
    if c == 1:
        return q, L('one_mul', poly_term(q))
    if len(q) == 1:
        return (c * q[0],), num_mul(c, q[0])
    (n, b), Q = q[0], poly_term(q[1:])
    r, th = cscale(c, q[1:])
    return ((n, c * b),) + r, k.mp(L('poly_const_scale', num(c), mono_term(n), num(b), Q, num(c * b), rhs(th)),
                                   num_mul(c, b), th)


def pmul(p, q):
    if len(p) == 1:
        return cscale(p[0], q)
    m, a = p[0]
    P, Q = poly_term(p), poly_term(q)
    r1, t1 = pscale(m, a, q)
    r2, t2 = pmul(p[1:], q)
    r3, t3 = padd(r1, r2)
    return r3, k.mp(L('poly_mul', P.a.b, P.b, Q, rhs(t1), rhs(t2), rhs(t3)), t1, t2, t3)


_norm = {}
logic._on_new.append(_norm.clear)


def cong2(op, ta, tb):
    """ta: a = a';  tb: b = b';  gives op a b = op a' b'."""
    a, a1 = sides(ta)
    b, b1 = sides(tb)
    if a is a1 and b is b1:
        return refl(capp(op, a, b))
    lemma = {'+': 'add_congr', '*': 'mul_congr'}.get(op)
    if lemma and have(lemma):
        return k.mp(L(lemma, a, a1, b, b1), ta, tb)
    f = k.const(op)
    z = fresh(N)
    e1 = cong(k.lam(z, k.app(k.app(f, z), b)), ta)
    e2 = cong(k.app(f, a1), tb)
    return trans(e1, e2)


def norm(t):
    """returns (polynomial, |- t = polynomial)"""
    r = _norm.get(t)
    if r is None:
        r = _norm[t] = _do_norm(t)
        assert r[1].concl.b is poly_term(r[0]) and r[1].concl.a.b is t, show(t)
    return r


def _do_norm(t):
    n = as_num(t)
    if n is not None:
        return (n,), refl(t)
    h, a = spine(t)
    if h.k == 'C':
        if h.a == 'S' and len(a) == 1:
            p, th = norm(plus(a[0], num(1)))
            return p, trans(L('succ_eq', a[0]), th)
        if h.a in '+*' and len(a) == 2:
            p, tp = norm(a[0])
            q, tq = norm(a[1])
            r, th = (padd if h.a == '+' else pmul)(p, q)
            return r, trans(cong2(h.a, tp, tq), th)
        if h.a == '^' and len(a) == 2 and have('pow_add'):
            r = norm_pow(t, a[0], a[1])
            if r:
                return r
    # an atom; tidy the numbers inside it first
    e = tidy_args(t)
    s = rhs(e)
    if s is not t:
        p, th = norm(s)
        return p, trans(e, th)
    p = (((t,), 1), 0)
    return p, L('atom', t)


def norm_pow(t, a, e):
    p, te = norm(e)
    c = p[-1]
    if c == 0 and len(p) == 1:          # a ^ 0
        return norm_via(t, trans(cong(k.app(k.const('^'), a), te), L('pow_zero', a)))
    if c == 0 or c > 12:
        return None
    # a ^ (e' + c) = a ^ e' * (a * a * ...)
    rest = p[:-1] + (0,)
    r = pretty(rest)
    if len(p) == 1:
        if c == 1:
            return norm_via(t, trans(cong(k.app(k.const('^'), a), te), L('pow_one', a)))
        s = plus(num(c - 1), num(1))
        th = L('pow_succ', a, num(c - 1))
    else:
        s = plus(plus(r, num(c - 1)), num(1)) if c > 1 else plus(r, num(1))
        th = L('pow_succ', a, s.a.b)
    return norm_via(t, trans(cong(k.app(k.const('^'), a), ring(e, s)), th))


def norm_via(t, th):
    p, th2 = norm(rhs(th))
    return p, trans(th, th2)


def pretty(p):
    """The polynomial as a person would write it."""
    out = None
    for item in p[:-1]:
        m, c = item
        t = None
        for a in m:
            t = a if t is None else times(t, a)
        if c != 1:
            t = times(num(c), t)
        out = t if out is None else plus(out, t)
    if out is None:
        return num(p[-1])
    return plus(out, num(p[-1])) if p[-1] else out


def tidy(t):
    """|- t = t' with t' pretty"""
    p, th = norm(t)
    s = pretty(p)
    if s is t:
        return refl(t)
    q, th2 = norm(s)
    if p != q:
        return refl(t)
    return trans(th, sym(th2))


def tidy_args(t):
    """|- f a b = f a' b' with the number arguments tidied"""
    h, args = spine(t)
    th = refl(t)
    for i, a in enumerate(args):
        if a.ty != N:
            continue
        e = tidy(a)
        b = rhs(e)
        if b is a:
            continue
        z = fresh(N)
        cur = args[:i] + [z] + args[i + 1:]
        f = h
        for x in cur:
            f = k.app(f, x)
        th = trans(th, cong(k.lam(z, f), e))
        args[i] = b
    return th


def ring(a, b):
    if a is b:
        return refl(a)
    p, ta = norm(a)
    q, tb = norm(b)
    if p != q:
        raise Stuck('these are different polynomials:\n      %s\n      %s' % (show(a), show(b)))
    return trans(ta, sym(tb))


# ---------------------------------------------------------------- linear arithmetic

def as_dict(p):
    d = {m: c for m, c in p[:-1]}
    if p[-1]:
        d[()] = p[-1]
    return d


def certificate(rows):
    """rows: list of dicts (left - right) for facts left <= right. Look for
    weights w >= 0 whose combination has no negative coefficient and a positive
    constant: that is 'something positive <= 0'. Exact simplex, Bland's rule."""
    monos = sorted({m for r in rows for m in r if m}, key=mkey)
    n = len(rows)
    if not any(r.get((), 0) > 0 for r in rows):
        return None
    # rows of the tableau:  -(combination of m) + slack = 0 ;  constant + slack = 1
    A = [[Fraction(-r.get(m, 0)) for r in rows] for m in monos]
    A.append([Fraction(r.get((), 0)) for r in rows])
    b = [Fraction(0)] * len(monos) + [Fraction(1)]
    m = len(A)
    for i in range(m):
        A[i] += [Fraction(int(i == j)) for j in range(m)]
    cost = [Fraction(r.get((), 0)) for r in rows] + [Fraction(0)] * m
    basis = [n + i for i in range(m)]
    value = Fraction(0)
    for _ in range(4000):
        enter = next((j for j in range(n + m) if cost[j] > 0), None)
        if enter is None:
            break
        best = None
        for i in range(m):
            if A[i][enter] > 0:
                ratio = (b[i] / A[i][enter], basis[i])
                if best is None or ratio < best[0]:
                    best = (ratio, i)
        if best is None:
            break
        i = best[1]
        piv = A[i][enter]
        A[i] = [x / piv if x else x for x in A[i]]
        b[i] /= piv
        for j in range(m):
            f = A[j][enter]
            if j != i and f:
                A[j] = [x - f * y if y else x for x, y in zip(A[j], A[i])]
                b[j] -= f * b[i]
        f = cost[enter]
        cost = [x - f * y if y else x for x, y in zip(cost, A[i])]
        value += f * b[i]
        basis[i] = enter
        if value > 0:
            break
    if value <= 0:
        return None
    w = [Fraction(0)] * (n + m)
    for i in range(m):
        w[basis[i]] = b[i]
    w = w[:n]
    den = 1
    for x in w:
        den = den * x.denominator // __import__('math').gcd(den, x.denominator)
    w = [int(x * den) for x in w]
    g = 0
    for x in w:
        g = __import__('math').gcd(g, x)
    return [x // g for x in w]


def as_le(th):
    """A fact as a list of |- a <= b. None when it is not about order."""
    c = th.concl
    r = is_app(c, '≤', 2)
    if r:
        return [th]
    r = is_app(c, '<', 2)
    if r:
        return [k.mp(L('lt_as_le', *r), th)]
    r = is_app(c, '=', 2)
    if r:
        a, b = r
        return [k.mp(L('le_of_eq', a, b), th), k.mp(L('le_of_eq', b, a), sym(th))]
    r = is_app(c, '¬', 1)
    if r:
        q = is_app(r[0], '≤', 2)
        if q:
            return as_le(k.mp(L('lt_of_not_le', *q), th))
        q = is_app(r[0], '<', 2)
        if q:
            return [k.mp(L('le_of_not_lt', *q), th)]
    return None


def arithmetic(p):
    """Is p a statement this file understands?"""
    q = is_app(p, '¬', 1)
    if q:
        p = q[0]
    return any(is_app(p, r, 2) for r in ('=', '≤', '<'))


def refute(facts, splits=2):
    """False from a list of facts, or None."""
    rows, ths, ne = [], [], []
    for th in facts:
        les = as_le(th)
        if les is None:
            ne.append(th)
            continue
        for le in les:
            a, b = is_app(le.concl, '≤', 2)
            d = as_dict(norm(a)[0])
            for m, c in as_dict(norm(b)[0]).items():
                d[m] = d.get(m, 0) - c
            d = {m: c for m, c in d.items() if c}
            if any(c > 0 for c in d.values()):
                rows.append(d)
                ths.append(le)
    # drop facts that cannot matter: a negative monomial nothing can cancel
    while True:
        up = {m for r in rows for m, c in r.items() if c > 0}
        keep = [i for i, r in enumerate(rows) if all(c > 0 or m in up or not m for m, c in r.items())]
        if len(keep) == len(rows):
            break
        rows, ths = [rows[i] for i in keep], [ths[i] for i in keep]
    w = certificate(rows)
    if w is None:
        if splits:
            for i, th in enumerate(ne):
                a, b = is_app(is_app(th.concl, '¬', 1)[0], '=', 2)
                rest = [f for f in facts if f is not th]
                lt, gt = capp('<', a, b), capp('<', b, a)
                one = refute(rest + [k.assume(lt)], splits - 1)
                if one is None:
                    continue
                two = refute(rest + [k.assume(gt)], splits - 1)
                if two is None:
                    continue
                return or_elim(k.mp(L('lt_or_gt', a, b), th), k.intro(lt, one), k.intro(gt, two))
        return None
    total = None
    for c, th in zip(w, ths):
        if not c:
            continue
        a, b = is_app(th.concl, '≤', 2)
        if c > 1:
            th = k.mp(L('mul_le_left', num(c), a, b), th)
            a, b = is_app(th.concl, '≤', 2)
        if total is None:
            total = th
        else:
            p, q = is_app(total.concl, '≤', 2)
            total = k.mp(L('add_le_add', p, q, a, b), total, th)
    a, b = is_app(total.concl, '≤', 2)
    pa, pb = as_dict(norm(a)[0]), as_dict(norm(b)[0])
    diff = {m: pa.get(m, 0) - pb.get(m, 0) for m in {**pa, **pb}}
    diff[()] = diff.get((), 0) - 1
    d = tuple((m, c) for m, c in sorted(diff.items(), key=lambda x: mkey(x[0])) if c and m) + (diff[()],)
    D = pretty(d)
    return k.mp(L('no_gap', a, b, D), ring(a, plus(b, plus(D, num(1)))), total)


def atoms_of(t, out):
    if t.ty != N:
        h, a = spine(t)
        for x in a:
            if x.ty in (N, 'o'):
                atoms_of(x, out)
        return
    for m, c in norm(t)[0][:-1]:
        for a in m:
            out.add(a)


def congruences(facts, goal):
    """Equations between atoms like f(a) and f(b) where a = b follows."""
    found = set()
    for th in facts:
        atoms_of(th.concl, found)
    if goal is not None:
        atoms_of(goal, found)
    groups = {}
    for a in found:
        h, args = spine(a)
        if args:
            groups.setdefault((h, len(args)), []).append(a)
    out = []
    tried = 0
    for (h, n), atoms in groups.items():
        atoms.sort(key=akey)
        for i in range(len(atoms)):
            for j in range(i):
                x, y = atoms[j], atoms[i]
                ax, ay = spine(x)[1], spine(y)[1]
                if any(p is not q and p.ty != N for p, q in zip(ax, ay)):
                    continue
                tried += 1
                if tried > 60:
                    return out
                e = same_args(x, y, facts)
                if e is not None:
                    out.append(e)
    return out


def same_args(x, y, facts):
    """|- x = y (or x -> y as a pair of spines) when their arguments agree"""
    h, ax = spine(x)
    ay = spine(y)[1]
    es = []
    for p, q in zip(ax, ay):
        if p is q:
            es.append(None)
            continue
        e = prove_eq(p, q, facts)
        if e is None:
            return None
        es.append(e)
    th = refl(x)
    cur = list(ax)
    for i, e in enumerate(es):
        if e is None:
            continue
        z = fresh(N)
        f = h
        for a in cur[:i] + [z] + cur[i + 1:]:
            f = k.app(f, a)
        th = trans(th, cong(k.lam(z, f), e))
        cur[i] = ay[i]
    return th


def prove_eq(a, b, facts):
    if a is b:
        return refl(a)
    if norm(a)[0] == norm(b)[0]:
        return ring(a, b)
    if not have('eq_by_squeeze'):
        return None
    lt, gt = capp('<', a, b), capp('<', b, a)
    one = refute(facts + [k.assume(lt)], 0)
    if one is None:
        return None
    two = refute(facts + [k.assume(gt)], 0)
    if two is None:
        return None
    return k.mp(L('eq_by_squeeze', a, b), k.intro(lt, one), k.intro(gt, two))


def prove(goal, facts, congruence=True):
    """goal from facts, or None"""
    r = _prove(goal, facts)
    if r is None and congruence:
        more = congruences(facts, goal)
        if more:
            r = _prove(goal, facts + more)
            if r is None:
                again = congruences(facts + more, goal)
                if len(again) > len(more):
                    r = _prove(goal, facts + again)
    return r


def _prove(goal, facts):
    r = is_app(goal, '=', 2)
    if r:
        a, b = r
        if a is b:
            return refl(a)
        if norm(a)[0] == norm(b)[0]:
            return ring(a, b)
        lt, gt = capp('<', a, b), capp('<', b, a)
        one = refute(facts + [k.assume(lt)])
        if one is None:
            return None
        two = refute(facts + [k.assume(gt)])
        if two is None:
            return None
        return k.mp(L('eq_by_squeeze', a, b), k.intro(lt, one), k.intro(gt, two))
    r = is_app(goal, '≤', 2)
    if r:
        a, b = r
        h = capp('<', b, a)
        th = refute(facts + [k.assume(h)])
        return th and k.mp(L('le_by_contra', a, b), k.intro(h, th))
    r = is_app(goal, '<', 2)
    if r:
        a, b = r
        h = capp('≤', b, a)
        th = refute(facts + [k.assume(h)])
        return th and k.mp(L('lt_by_contra', a, b), k.intro(h, th))
    r = is_app(goal, '¬', 1)
    if r and arithmetic(r[0]):
        th = refute(facts + [k.assume(r[0])])
        return th and not_intro(k.intro(r[0], th))
    if goal is false():
        return refute(facts)
    return None
