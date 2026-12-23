"""
Looking for small proofs. Not trusted.

`by h1, lemma2` asks this file to get the goal from the named facts. It tries, in
order: an exact match, arithmetic, using a fact backwards (its conclusion matches,
so its premises become the new goals), and splitting on an "or".
"""

import kernel as k
from kernel import N, O
from syntax import capp, spine, num, show
from logic import *
import arith


class Fact:
    """A formula with a promise: call .th() to get the proof once the unknowns
    in it are settled."""
    __slots__ = ('form', 'th')

    def __init__(self, form, th):
        self.form, self.th = form, th


def known(th):
    return Fact(th.concl, lambda: th)


class Search:
    def __init__(self, budget=6000, use_arith=True):
        self.env, self.trail, self.birth = {}, [], {}
        self.count, self.budget = 0, budget
        self.memo = {}
        self.use_arith = use_arith

    # ------------------------------------------------------------ unknowns

    def meta(self, ty):
        v = fresh(ty, '?')
        self.birth[v] = _tick()
        return v

    def local(self, ty):
        v = fresh(ty, 'c')
        self.birth[v] = _tick()
        return v

    def is_meta(self, t):
        return t.k == 'V' and t.a[0] == '?'

    def metas(self, t):
        return [v for v in t.fv if v.a[0] == '?']

    def walk(self, t):
        while True:
            ms = [v for v in t.fv if v in self.env]
            if not ms:
                return t
            t = replace(t, {v: self.env[v] for v in ms})

    def undo(self, mark):
        while len(self.trail) > mark:
            del self.env[self.trail.pop()]

    def assign(self, m, t):
        if m in t.fv or m.ty != t.ty:
            return False
        b = self.birth[m]
        for v in t.fv:
            if self.birth.get(v, 0) > b:
                if v.a[0] != '?':
                    return False
                w = fresh(v.ty, '?')
                self.birth[w] = b
                self.env[v] = w
                self.trail.append(v)
        self.env[m] = self.walk(t)
        self.trail.append(m)
        return True

    def unify(self, a, b):
        a, b = self.walk(a), self.walk(b)
        if a is b:
            return True
        if a.ty != b.ty:
            return False
        if self.is_meta(a):
            return self.assign(a, b)
        if self.is_meta(b):
            return self.assign(b, a)
        for x, y in ((a, b), (b, a)):
            h, args = spine(x)
            if args and self.is_meta(h):
                if all(v.k == 'V' and v.a[0] == 'c' for v in args) and len(set(args)) == len(args):
                    t = y
                    for v in reversed(args):
                        t = k.lam(v, t)
                    return self.assign(h, t)
                return False
        if a.k == '@' and b.k == '@':
            ha, hb = head(a), head(b)
            if ha.k == 'C' and hb.k == 'C' and ha is not hb:
                return False
            return self.unify(a.a, b.a) and self.unify(a.b, b.b)
        if a.k == '>' and b.k == '>':
            return self.unify(a.a, b.a) and self.unify(a.b, b.b)
        if (a.k == 'L' or b.k == 'L') and a.k in 'L@VC' and b.k in 'L@VC':
            v = self.local(a.ty[1])
            return self.unify(k.open_binder(a, v) if a.k == 'L' else k.app(a, v),
                              k.open_binder(b, v) if b.k == 'L' else k.app(b, v))
        if a.k == '!' and b.k == '!' and a.a == b.a:
            v = self.local(a.a)
            return self.unify(k.open_binder(a, v), k.open_binder(b, v))
        return False

    def settle(self, t):
        """The final value of a term; unknowns nobody needed become zero."""
        t = self.walk(t)
        ms = self.metas(t)
        if ms:
            t = replace(t, {v: default(v.ty) for v in ms})
        return t

    # ------------------------------------------------------------ facts

    def clauses(self, fact):
        """Every way of using a fact: (premises, conclusion, finish)."""
        f, th = self.walk(fact.form), fact.th
        if f.k == '!':
            m = self.meta(f.a)
            yield from self.clauses(Fact(k.open_binder(f, m), lambda: k.inst(th(), self.settle(m))))
            return
        if f.k == '>':
            cell = []
            for ps, c, fin in self.clauses(Fact(f.b, lambda: k.mp(th(), cell[-1]))):
                def finish(ths, fin=fin):
                    cell.append(ths[0])
                    try:
                        return fin(ths[1:])
                    finally:
                        cell.pop()
                yield [f.a] + ps, c, finish
            return
        yield [], f, lambda ths: th()
        r = is_app(f, '∧', 2)
        if r:
            yield from self.clauses(Fact(r[0], lambda: left(th())))
            yield from self.clauses(Fact(r[1], lambda: right(th())))
        r = is_app(f, '↔', 2)
        if r:
            p, q = r
            yield from self.clauses(Fact(k.imp(p, q), lambda: iff_mp(th())))
            yield from self.clauses(Fact(k.imp(q, p), lambda: iff_mpr(th())))
        r = is_app(f, '¬', 1)
        if r:
            yield from self.clauses(Fact(k.imp(r[0], false()), lambda: not_elim(th())))

    def open_up(self, facts, new):
        """Add a fact, splitting 'and' and opening 'there exists'. Returns the
        facts and a wrapper that closes what was opened."""
        out, wraps, todo = list(facts), [], [new]
        while todo:
            f = todo.pop()
            form = self.walk(f.form)
            r = is_app(form, '∧', 2)
            if r:
                todo.append(Fact(r[1], lambda t=f.th: right(t())))
                todo.append(Fact(r[0], lambda t=f.th: left(t())))
                continue
            P = is_ex(form)
            if P is not None:
                x = self.local(P.ty[1])
                body = k.app(P, x)
                cell = {}

                def assumed(b=body, cell=cell):
                    if 'h' not in cell:
                        cell['h'] = k.assume(self.settle(b))
                    return cell['h']

                def wrap(th, t=f.th, x=x, b=body):
                    return ex_elim(t(), k.gen(x, k.intro(self.settle(b), th)))
                wraps.append(wrap)
                todo.append(Fact(body, assumed))
                continue
            out.append(Fact(form, f.th))

        def close(th):
            for w in reversed(wraps):
                th = w(th)
            return th
        return out, close

    # ------------------------------------------------------------ the search

    def spend(self, n):
        self.count += n
        if self.count > self.budget:
            raise Stuck('gave up after %d tries' % self.budget)

    def solve(self, goal, facts, depth):
        """Yields functions that build |- goal. Undo is the caller's business."""
        self.spend(1)
        goal = self.walk(goal)

        if goal.k == '>':
            cell = {}
            p = goal.a

            def assumed():
                return k.assume(self.settle(p))
            more, close = self.open_up(facts, Fact(p, assumed))
            for b in self.solve(goal.b, more, depth):
                yield lambda b=b: k.intro(self.settle(p), close(b()))
            return
        if goal.k == '!':
            v = self.local(goal.a)
            for b in self.solve(k.open_binder(goal, v), facts, depth):
                yield lambda b=b: k.gen(v, b())
            return
        r = is_app(goal, '∧', 2)
        if r:
            yield from self.direct(goal, facts)
            for a in self.solve(r[0], facts, depth):
                for b in self.solve(r[1], facts, depth):
                    yield lambda a=a, b=b: conj(a(), b())
            return
        r = is_app(goal, '↔', 2)
        if r:
            yield from self.direct(goal, facts)
            for a in self.solve(k.imp(*r), facts, depth):
                for b in self.solve(k.imp(r[1], r[0]), facts, depth):
                    yield lambda a=a, b=b: iff(a(), b())
            return
        r = is_app(goal, '¬', 1)
        if r:
            yield from self.direct(goal, facts)
            for b in self.solve(k.imp(r[0], false()), facts, depth):
                yield lambda b=b: not_intro(b())
            return
        if goal.k == 'C' and goal.a == 'True':
            yield lambda: cite('true')
            return

        yield from self.direct(goal, facts)
        r = is_app(goal, '∨', 2)
        P = is_ex(goal)
        if not r and P is None:
            th = self.arithmetic(goal, facts)
            if th is not None:
                yield lambda: th
                return
            yield from self.near(goal, facts)
        if depth > 0:
            yield from self.backward(goal, facts, depth)
        if r:
            p, q = r
            mark = len(self.trail)
            for a in self.solve(p, facts, depth):
                yield lambda a=a: or_left(a(), self.settle(q))
            self.undo(mark)
            for b in self.solve(q, facts, depth):
                yield lambda b=b: or_right(self.settle(p), b())
            self.undo(mark)
        if P is not None:
            m = self.meta(P.ty[1])
            for b in self.solve(k.app(P, m), facts, depth):
                yield lambda b=b: ex_intro(self.settle(goal), self.settle(m), b())
        yield from self.split(goal, facts, depth)

    def direct(self, goal, facts):
        gh = head(goal)
        if goal is not false():
            for f in facts:
                if f.form is false():
                    yield lambda f=f: absurd(f.th(), self.settle(goal))
                    return
        for f in reversed(facts):
            if not could_match(f.form, gh):
                continue
            for ps, c, fin in self.clauses(f):
                if ps:
                    continue
                mark = len(self.trail)
                if self.unify(c, goal):
                    yield lambda fin=fin: fin([])
                self.undo(mark)
        r = is_app(goal, '=', 2)
        if r:
            mark = len(self.trail)
            if self.unify(*r):
                yield lambda: refl(self.settle(r[0]))
            self.undo(mark)

    def ground(self, facts):
        out = []
        for f in facts:
            form = self.walk(f.form)
            if arith.arithmetic(form) and not self.metas(form):
                out.append(f)
        return out

    def arithmetic(self, goal, facts):
        if not self.use_arith or not have('no_gap') or self.metas(goal):
            return None
        if not (arith.arithmetic(goal) or goal is false()):
            return None
        g = self.ground(facts)
        key = (goal, frozenset(self.walk(f.form) for f in g))
        if key not in self.memo:
            self.spend(15 + len(g))
            self.memo[key] = arith.prove(goal, [f.th() for f in g])
        return self.memo[key]

    def near(self, goal, facts):
        """The goal differs from a fact only in how its numbers are written."""
        if not have('no_gap') or not self.use_arith or self.metas(goal) or goal is false():
            return
        h, args = spine(goal)
        if not args or not any(a.ty == N for a in args) or arith.arithmetic(goal):
            return
        g = None
        for f in reversed(facts):
            form = self.walk(f.form)
            h2, args2 = spine(form)
            if h2 is not h or len(args) != len(args2) or self.metas(form):
                continue
            if any(p is not q and p.ty != N for p, q in zip(args, args2)):
                continue
            if g is None:
                g = [x.th() for x in self.ground(facts)]
            self.spend(20)
            es = [None if p is q else arith.prove(capp('=', p, q), g) for p, q in zip(args2, args)]
            if any(e is None and p is not q for e, p, q in zip(es, args2, args)):
                continue

            def build(f=f, es=es, args2=args2):
                th = f.th()
                cur = list(args2)
                for i, e in enumerate(es):
                    if e is not None:
                        z = fresh(N)
                        t = h
                        for a in cur[:i] + [z] + cur[i + 1:]:
                            t = k.app(t, a)
                        th = subst(k.lam(z, t), e, th)
                        cur[i] = args[i]
                return th
            yield build

    def backward(self, goal, facts, depth):
        gh = head(goal)
        for f in reversed(facts):
            if not could_match(f.form, gh):
                continue
            for ps, c, fin in self.clauses(f):
                if not ps:
                    continue
                if self.is_meta(head(c)):
                    continue
                mark = len(self.trail)
                if self.unify(c, goal):
                    for ths in self.all_of(ps, facts, depth - 1):
                        yield lambda fin=fin, ths=ths: fin(ths())
                self.undo(mark)
        if goal is not false():
            for f in reversed(facts):
                if not could_match(f.form, false()):
                    continue
                for ps, c, fin in self.clauses(f):
                    if ps and c is false():
                        mark = len(self.trail)
                        for ths in self.all_of(ps, facts, depth - 1):
                            yield lambda fin=fin, ths=ths: absurd(fin(ths()), self.settle(goal))
                        self.undo(mark)

    def all_of(self, goals, facts, depth):
        """Solve several goals that may share unknowns, the clearest first."""
        if not goals:
            yield lambda: []
            return
        best = min(range(len(goals)), key=lambda i: self.vagueness(goals[i], i))
        rest = goals[:best] + goals[best + 1:]
        for a in self.solve(goals[best], facts, depth):
            for more in self.all_of(rest, facts, depth):
                def build(a=a, more=more):
                    ths = more()
                    return ths[:best] + [a()] + ths[best:]
                yield build

    def vagueness(self, g, i):
        g = self.walk(g)
        n = len(self.metas(g))
        return (n > 0, arith.arithmetic(g) and n > 0, n, i)

    def split(self, goal, facts, depth):
        if self.metas(goal):
            return
        for i, f in enumerate(facts):
            form = self.walk(f.form)
            r = is_app(form, '∨', 2)
            if not r or self.metas(form):
                continue
            p, q = r
            rest = facts[:i] + facts[i + 1:]
            fp, cp = self.open_up(rest, Fact(p, lambda: k.assume(p)))
            fq, cq = self.open_up(rest, Fact(q, lambda: k.assume(q)))
            for a in self.branch(goal, fp, depth):
                for b in self.branch(goal, fq, depth):
                    yield lambda: or_elim(f.th(), k.intro(p, cp(a())), k.intro(q, cq(b())))
                    return
                return
            return

    def branch(self, goal, facts, depth):
        """A case that contradicts itself is finished."""
        th = self.arithmetic(false(), facts) if goal is not false() else None
        if th is not None:
            yield lambda: absurd(th, goal)
        else:
            yield from self.solve(goal, facts, depth)

    def openings(self, named, facts):
        """Facts that end in "or" or "there exists", used forwards."""
        out, seen = [], set()
        for f in named:
            if f.form.k not in '!>' or not ends_open(f.form):
                continue
            n = 0
            for ps, c, fin in self.clauses(f):
                if not ps or not (is_app(c, '∨', 2) or is_ex(c) is not None):
                    continue
                mark = len(self.trail)
                try:
                    for ths in self.all_of(ps, facts, 0):
                        g = self.walk(c)
                        if not self.metas(g) and g not in seen:
                            seen.add(g)
                            th = fin(ths())
                            out.append(known(th))
                            n += 1
                        if n >= 3 or self.count > 600:
                            break
                except Stuck:
                    pass
                self.undo(mark)
        return out

    def forward(self, facts):
        """Cited facts whose premises are already within reach."""
        out = []
        for f in facts:
            form, th = f.form, f.th
            while form.k == '>':
                got = None
                self.count, keep, self.budget = 0, self.budget, 250
                try:
                    for b in self.solve(form.a, facts, 1):
                        got = b
                        break
                except Stuck:
                    pass
                self.budget = keep
                if got is None:
                    break
                th = (lambda th=th, got=got: k.mp(th(), got()))
                form = form.b
            if form is not f.form:
                once = th()
                th = lambda once=once: once
            out.append(Fact(form, th))
        return out


_clock = [0]


def _tick():
    _clock[0] += 1
    return _clock[0]


def default(ty):
    if ty == N:
        return num(0)
    if ty == O:
        return false()
    v = fresh(ty[1])
    return k.lam(v, default(ty[2]))


def ends_open(f):
    while f.k in '!>':
        f = f.b
    h = head(f)
    return h.k == 'C' and (h.a == '∨' or h.a[0] == '∃')


_heads = {}


def heads(f):
    """The symbols a fact could conclude with. None means anything."""
    r = _heads.get(f)
    if r is None:
        out = set()

        def go(f, bound):
            if f.k == '!':
                v = fresh(f.a, 'h')
                return go(k.open_binder(f, v), bound | {v})
            if f.k == '>':
                return go(f.b, bound)
            h, a = spine(f)
            if h in bound:
                out.add(None)
            out.add(h)
            if h.k == 'C':
                if h.a == '∧':
                    go(a[0], bound), go(a[1], bound)
                elif h.a == '↔':
                    go(a[0], bound), go(a[1], bound)
                elif h.a == '¬':
                    out.add(false())
        go(f, frozenset())
        r = _heads[f] = out
    return r


def could_match(f, h):
    hs = heads(f)
    return h in hs or None in hs or (f.fv and any(v.a[0] == '?' for v in f.fv))


def find(goal, ths, depth=4, budget=6000, use_arith=True, named=()):
    """|- goal from the theorems given, or Stuck. `named` are the ones the proof
    pointed at; only those are used forwards."""
    s = Search(budget, use_arith)
    facts, closers = [], []
    for th in ths:
        facts, close = s.open_up(facts, known(th))
        closers.append(close)
    facts = [f for f in facts]
    if any(f.form.k == '>' for f in facts):
        extra = s.forward(facts)
        s.count = 0
        for f, g in zip(list(facts), extra):
            if g.form is not f.form:
                facts, close = s.open_up(facts, g)
                closers.append(close)
    s.count = 0
    if goal is not false() and not arith.arithmetic(goal):
        th = s.arithmetic(false(), facts)       # facts that already contradict each other
        if th is not None:
            th = absurd(th, goal)
            for c in reversed(closers):
                th = c(th)
            return th
    s.count = 0
    for g in s.openings([known(th) for th in named], facts):
        facts, close = s.open_up(facts, g)
        closers.append(close)
    for d in range(1, depth + 1):
        s.count = 0
        try:
            for b in s.solve(goal, facts, d):
                th = b()
                for c in reversed(closers):
                    th = c(th)
                return th
        except Stuck:
            if d == depth:
                raise
        s.undo(0)
    raise Stuck('no proof found')
