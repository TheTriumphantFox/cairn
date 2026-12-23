"""
The proof language: reads .stone files and turns each proof into kernel moves.
Not trusted. HOW-TO-ADD-A-STONE.md explains the language to a person.
"""

import re
import time
import kernel as k
from kernel import N, O
import syntax as sx
from syntax import Parser, tokenize, parse, show, capp, exists, spine, num
from logic import *
import logic
import arith
from search import Search, find, known


class ProofError(Exception):
    def __init__(self, msg, line=None):
        super().__init__(msg)
        self.msg, self.line = msg, line


# ---------------------------------------------------------------- reading files

class Node:
    __slots__ = ('text', 'kids', 'line')

    def __init__(self, text, line):
        self.text, self.kids, self.line = text, [], line


OPEN_END = re.compile(r"(→|∧|∨|↔|,|\+|\*|=|≤|<|:=|:|\bby|\bwith|\band|\bor)$")


def read_tree(src):
    """Indentation to a tree. A line ending in an operator or with an open
    bracket carries on to the next line; so does prose after `say` or `why`."""
    raw = []
    for i, l in enumerate(src.split('\n'), 1):
        l = re.sub(r'(^|\s)--.*$', '', l).rstrip()
        if l.strip():
            raw.append([len(l) - len(l.lstrip()), l.strip(), i])
    lines = []
    for ind, text, i in raw:
        if lines:
            pind, ptext, pi = lines[-1]
            prose = re.match(r'(say|why|note)\b', ptext)
            depth = sum(ptext.count(c) for c in '([{') - sum(ptext.count(c) for c in ')]}')
            if (prose and ind > pind) or (not prose and not re.match(r'#|unfold\b', ptext) and (depth > 0 or OPEN_END.search(ptext))):
                lines[-1][1] += ' ' + text
                continue
        lines.append([ind, text, i])
    root = Node('', 0)
    stack = [(-1, root)]
    for ind, text, i in lines:
        while stack[-1][0] >= ind:
            stack.pop()
        n = Node(text, i)
        stack[-1][1].kids.append(n)
        stack.append((ind, n))
    return root.kids


# ---------------------------------------------------------------- context

class Ctx:
    __slots__ = ('scope', 'facts')

    def __init__(self, scope, facts):
        self.scope, self.facts = scope, facts

    def with_var(self, v):
        if v.a in self.scope:
            raise Stuck('the name %s is already in use' % v.a)
        return Ctx({**self.scope, v.a: v}, self.facts)

    def with_fact(self, label, th):
        return Ctx(self.scope, {**self.facts, label: th})


_auto = [0]


def auto_label():
    _auto[0] += 1
    return '_%d' % _auto[0]


def split_top(tokens, sep):
    """Split at separators that are not inside brackets."""
    out, cur, d = [], [], 0
    for t in tokens:
        if t in ('(', '[', '{', '#{'):
            d += 1
        elif t in (')', ']', '}'):
            d -= 1
        if d == 0 and t == sep:
            out.append(cur)
            cur = []
        else:
            cur.append(t)
    out.append(cur)
    return out


def split_by(tokens):
    """(before, after) the last top-level `by`"""
    d = 0
    for i in range(len(tokens) - 1, -1, -1):
        t = tokens[i]
        if t in (')', ']', '}'):
            d += 1
        elif t in ('(', '[', '{', '#{'):
            d -= 1
        if t == 'by' and d == 0:
            return tokens[:i], tokens[i + 1:]
    return tokens, None


def labelled(tokens):
    """`h: P` or just `P`"""
    if len(tokens) > 2 and tokens[1] == ':' and re.match(r'[A-Za-z_]', tokens[0]):
        return tokens[0], tokens[2:]
    return auto_label(), tokens


# ---------------------------------------------------------------- facts by name

def fact(tokens, ctx):
    """NAME or NAME(arg, ...). An argument is a term, a fact, or _."""
    if not tokens:
        raise Stuck('a fact is missing')
    name = tokens[0]
    if name in ctx.facts:
        th = ctx.facts[name]
    elif have(name):
        th = cite(name)
    else:
        raise Stuck('no fact called ' + name)
    if len(tokens) == 1:
        return th
    if tokens[1] != '(' or tokens[-1] != ')':
        raise Stuck('cannot read this fact: ' + ' '.join(tokens))
    # first read the arguments, letting each `_` be settled by the ones after it
    search = Search()
    form, plan = th.concl, []
    for arg in split_top(tokens[2:-1], ','):
        form = search.walk(form)
        if form.k not in '!>':
            r = is_app(form, '¬', 1)
            if not r:
                raise Stuck('%s takes fewer arguments' % name)
            form = k.imp(r[0], false())
            plan.append(('not', None, None))
        if form.k == '!':
            t = search.meta(form.a) if arg == ['_'] else parse(arg, ctx.scope)
            plan.append(('term', t, None))
            form = k.open_binder(form, t)
        else:
            a = None if arg == ['_'] else fact(arg, ctx)
            if a is not None:
                search.unify(form.a, a.concl)
            plan.append(('fact', form.a, a))
            form = form.b
    held = []
    for kind, t, a in plan:
        if kind == 'not':
            th = not_elim(th)
        elif kind == 'term':
            t = search.walk(t)
            for v in search.metas(t):
                w = fresh(v.ty, 'g')
                search.env[v] = w
                held.append(w)
            th = k.inst(th, search.walk(t))
        else:
            want = th.concl.a
            if a is None or a.concl is not want:
                a = find(want, ([a] if a else []) + list(ctx.facts.values()), 3)
            th = k.mp(th, a)
    for v in reversed(held):
        th = k.gen(v, th)
    return th


def justify(goal, tokens, ctx):
    """by ..."""
    t0 = time.time()
    try:
        return _justify(goal, tokens, ctx)
    finally:
        if time.time() - t0 > 0.7:
            print('    %.1f s: by %s   for %s' % (time.time() - t0, ' '.join(tokens), show(goal)), flush=True)


def _justify(goal, tokens, ctx):
    if tokens and tokens[0] == 'rw':
        undo, g = [], goal
        for it in split_top(tokens[1:], ','):
            back = it[0] == '←'
            e = equation(fact(it[1:] if back else it, ctx), back, g, ctx)
            P, g = rewrite_once(g, e)
            undo.append((P, e))
        th = find(g, list(ctx.facts.values()), 3)
        for P, e in reversed(undo):
            th = subst(P, sym(e), th)
        return th
    ths, defs, depth, only, mode, budget = [], [], 4, False, None, 6000
    for item in split_top(tokens, ','):
        if not item:
            continue
        w = item[0]
        if w == 'only':
            only, item = True, item[1:]
            if not item:
                continue
            w = item[0]
        if w == 'def':
            defs += item[1:]
        elif w == 'depth':
            depth = int(item[1])
        elif w == 'budget':
            budget = int(item[1])
        elif w in ('arith', 'ring') and len(item) == 1:
            mode = w
        else:
            ths.append(fact(item, ctx))
    if mode == 'ring':
        r = is_app(goal, '=', 2)
        if not r:
            raise Stuck('ring proves equations')
        return arith.ring(*r)
    facts = ([] if only else list(ctx.facts.values())) + ths
    for f in facts:
        if f.concl is goal:         # precisely what was asked, whatever it quantifies over
            return f
    target = goal
    if defs:
        names = frozenset(defs)
        target = k.expand(goal, names)
        facts = [unfold_fact(f, names) for f in facts]
    if mode == 'arith':
        s = Search()
        fs = []
        closers = []
        for f in facts:
            fs, close = s.open_up(fs, known(f))
            closers.append(close)
        fs2 = s.forward(fs)
        ground = []
        for f in fs2:
            if arith.arithmetic(f.form):
                ground.append(f.th())
        if arith.arithmetic(target) or target is false():
            th = arith.prove(target, ground)
        else:
            th = arith.prove(false(), ground)
            th = th and absurd(th, target)
        if th is None:
            raise Stuck('the arithmetic does not add up')
        for c in reversed(closers):
            th = c(th)
    else:
        th = find(target, facts, depth, budget, named=[unfold_fact(f, names) for f in ths] if defs else ths)
    if th.concl is not target:
        raise Stuck('internal: proved something else: ' + show(th.concl))
    return k.unfold(th, goal, defs) if defs else th


def unfold_fact(th, names):
    c = k.expand(th.concl, names)
    return th if c is th.concl else k.unfold(th, c, names)


# ---------------------------------------------------------------- rewriting

def subterms(t):
    """closed subterms, outermost first"""
    seen, todo = set(), [t]
    while todo:
        t = todo.pop(0)
        if t in seen:
            continue
        seen.add(t)
        if t.loose == 0:
            yield t
        if t.k in 'L!':
            todo.append(t.b)
        elif t.k in '@>':
            todo += [t.a, t.b]


def equation(f, back, t, ctx):
    """Match one side of the fact f somewhere in t. Returns |- from = to."""
    s = Search()
    for ps, c, fin in s.clauses(known(f)):
        r = is_app(c, '=', 2)
        if not r:
            continue
        a = r[1] if back else r[0]
        for x in subterms(t):
            if x.ty != N:
                continue
            mark = len(s.trail)
            if s.unify(a, x):
                ths = []
                try:
                    for p in ps:
                        p = s.walk(p)
                        if s.metas(p):
                            raise Stuck('')
                        ths.append(find(p, list(ctx.facts.values()), 3))
                    e = fin(ths)
                except Stuck:
                    s.undo(mark)
                    continue
                return sym(e) if back else e
            s.undo(mark)
    raise Stuck('nothing to rewrite with %s in %s' % (show(f.concl), show(t)))


def rewrite_once(t, e):
    """The predicate P with P from = t."""
    a, b = sides(e)
    z = fresh(N)
    P = k.lam(z, replace(t, {a: z}))
    return P, k.app(P, b)


# ---------------------------------------------------------------- running a proof

def revert(ctx, v):
    """Facts that mention v, to be carried through an induction on it."""
    moved = {l: th for l, th in ctx.facts.items()
             if v in th.concl.fv or any(v in h.fv for h in th.hyps)}
    kept = {l: th for l, th in ctx.facts.items() if l not in moved}
    return moved, kept


def carry(goal, moved):
    for th in reversed(list(moved.values())):
        goal = k.imp(th.concl, goal)
    return goal


def uncarry(ctx, goal, moved, body):
    """Prove `moved1 -> moved2 -> ... -> goal` by assuming them under their old names."""
    hyps = []
    for l in moved:
        p, goal = goal.a, goal.b
        ctx = ctx.with_fact(l, k.assume(p))
        hyps.append(p)
    th = body(ctx, goal)
    for p in reversed(hyps):
        th = k.intro(p, th)
    return th


def nodes_of(node):
    """a `case by ...` line or an indented block"""
    rest = node.text.split(None, 1)[1] if ' ' in node.text else ''
    out = [Node(rest, node.line)] if rest else []
    if out:
        out[0].kids = node.kids
        return out
    return node.kids


def run(nodes, ctx, goal):
    if not nodes:
        raise ProofError('the proof stops here, but this is still open:\n' + state(ctx, goal))
    node, rest = nodes[0], nodes[1:]
    parts = [p.strip() for p in node.text.split(' ; ')]
    if len(parts) > 1:
        first = [Node(p, node.line) for p in parts]
        first[-1].kids = node.kids
        return run(first + rest, ctx, goal)
    try:
        th = step(node, rest, ctx, goal)
    except ProofError as e:
        if e.line is None:
            e.line = node.line
        raise
    except logic.TimeUp as e:
        if not e.args:
            raise logic.TimeUp(node.line, node.text)
        raise
    except (Stuck, k.KernelError, sx.SyntaxProblem) as e:
        raise ProofError('%s\n    in: %s\n%s' % (e, node.text, state(ctx, goal)), node.line)
    if th.concl is not goal:
        raise ProofError('internal: wrong conclusion %s\n%s' % (show(th.concl), state(ctx, goal)), node.line)
    return th


def state(ctx, goal):
    out = []
    for l, th in ctx.facts.items():
        out.append('    %s: %s' % (l, show(th.concl)))
    return '\n'.join(out + ['    goal: ' + show(goal)])


def end(rest):
    if rest:
        raise ProofError('the proof was already finished', rest[0].line)


def step(node, rest, ctx, goal):
    word, _, tail = node.text.partition(' ')
    kids = node.kids

    if word == 'why':
        return run(rest, ctx, goal)

    if word == 'by':
        end(rest)
        return justify(goal, tokenize(tail), ctx)

    if word == 'fix':
        names = tail.split()

        def go(names, ctx, goal):
            if not names:
                return run(rest, ctx, goal)
            if goal.k != '!':
                raise Stuck('there is no "for all" to fix a variable for')
            v = k.var(names[0], goal.a)
            return k.gen(v, go(names[1:], ctx.with_var(v), k.open_binder(goal, v)))
        return go(names, ctx, goal)

    if word == 'assume':
        toks = tokenize(tail)
        groups = []
        if ':' in toks:
            for part in split_top(toks, ';'):
                l, p = labelled(part)
                groups.append((l, parse(p, ctx.scope)))
        else:
            groups = [(l, None) for l in toks]

        def go(groups, ctx, goal):
            if not groups:
                return run(rest, ctx, goal)
            r = is_app(goal, '¬', 1)
            if r:
                return not_intro(go(groups, ctx, k.imp(r[0], false())))
            if goal.k != '>':
                raise Stuck('there is nothing to assume')
            l, p = groups[0]
            if p is not None and p is not goal.a:
                raise Stuck('the assumption here is ' + show(goal.a))
            return k.intro(goal.a, go(groups[1:], ctx.with_fact(l, k.assume(goal.a)), goal.b))
        return go(groups, ctx, goal)

    if word == 'have':
        toks, why = split_by(tokenize(tail))
        l, p = labelled(toks)
        p = parse(p, ctx.scope)
        th = justify(p, why, ctx) if why is not None else run(kids, ctx, p)
        return run(rest, ctx.with_fact(l, th), goal)

    if word == 'suffices':
        toks, why = split_by(tokenize(tail))
        l, p = labelled(toks)
        p = parse(p, ctx.scope)
        ctx2 = ctx.with_fact(l, k.assume(p))
        th = justify(goal, why, ctx2) if why is not None else run(kids, ctx2, goal)
        return k.mp(k.intro(p, th), run(rest, ctx, p))

    if word == 'get':
        toks, why = split_by(tokenize(tail))
        vs, scope = [], ctx.scope
        if 'with' in toks:
            i = toks.index('with')
            ps = Parser(toks[:i], ctx.scope)
            while ps.peek() is not None:
                bs, _ = ps.binders()
                vs += [v for v, g in bs]
                ps.eat(',')
            toks = toks[i + 1:]
        scope = {**ctx.scope, **{v.a: v for v in vs}}
        hs = []
        for part in split_top(toks, 'and'):
            l, p = labelled(part)
            hs.append((l, parse(p, scope)))
        body = hs[-1][1]
        for l, p in reversed(hs[:-1]):
            body = capp('∧', p, body)
        stmt = body
        for v in reversed(vs):
            stmt = exists(v, stmt)
        th = justify(stmt, why, ctx) if why is not None else run(kids, ctx, stmt)

        def go(vs, th, ctx):
            if vs:
                v = vs[0]
                ctx2 = ctx.with_var(v)
                p = k.app(is_ex(th.concl), v)
                inner = go(vs[1:], k.assume(p), ctx2)
                return ex_elim(th, k.gen(v, k.intro(p, inner)))
            for l, _ in hs[:-1]:
                ctx = ctx.with_fact(l, left(th))
                th = right(th)
            return run(rest, ctx.with_fact(hs[-1][0], th), goal)
        return go(vs, th, ctx)

    if word == 'either':
        toks, why = split_by(tokenize(tail))
        hs = []
        for part in split_top(toks, 'or'):
            l, p = labelled(part)
            hs.append((l, parse(p, ctx.scope)))
        stmt = hs[-1][1]
        for l, p in reversed(hs[:-1]):
            stmt = capp('∨', p, stmt)
        if why is None:
            raise Stuck('`either` needs a reason')
        th = justify(stmt, why, ctx)
        blocks = [nodes_of(c) for c in kids]
        if len(blocks) == len(hs) - 1:
            blocks.append(rest)
        elif len(blocks) == len(hs):
            end(rest)
        else:
            raise Stuck('there should be %d cases' % len(hs))

        def go(i, th):
            l, p = hs[i]
            if i == len(hs) - 1:
                return run(blocks[i], ctx.with_fact(l, th), goal)
            a, b = is_app(th.concl, '∨', 2)
            one = k.intro(a, run(blocks[i], ctx.with_fact(l, k.assume(a)), goal))
            two = k.intro(b, go(i + 1, k.assume(b)))
            return or_elim(th, one, two)
        return go(0, th)

    if word == 'contra':
        end_label = tail.strip() or auto_label()
        r = is_app(goal, '¬', 1)
        p = r[0] if r else sx.neg(goal)
        th = k.intro(p, run(rest, ctx.with_fact(end_label, k.assume(p)), false()))
        if r:
            return not_intro(th)
        return k.mp(k.inst(cite('by_contradiction'), goal), th)

    if word == 'exact':
        end(rest)
        th = fact(tokenize(tail), ctx)
        return th if th.concl is goal else find(goal, [th], 1)

    if word == 'use':
        ts = [parse(t, ctx.scope) for t in split_top(tokenize(tail), ',')]

        def go(ts, goal):
            if not ts:
                return run(rest, ctx, goal)
            P = is_ex(goal)
            if P is None:
                raise Stuck('there is no "exists" here')
            return ex_intro(goal, ts[0], go(ts[1:], k.app(P, ts[0])))
        return go(ts, goal)

    if word == 'split':
        blocks = [nodes_of(c) for c in kids]
        if len(blocks) == 1:
            blocks.append(rest)
        else:
            end(rest)

        def go(bs, goal):
            if len(bs) == 1:
                return run(bs[0], ctx, goal)
            r = is_app(goal, '∧', 2)
            if r:
                return conj(run(bs[0], ctx, r[0]), go(bs[1:], r[1]))
            r = is_app(goal, '↔', 2)
            if r:
                return iff(run(bs[0], ctx, k.imp(*r)), go(bs[1:], k.imp(r[1], r[0])))
            raise Stuck('there is no "and" to split')
        return go(blocks, goal)

    if word in ('left', 'right'):
        r = is_app(goal, '∨', 2)
        if not r:
            raise Stuck('there is no "or" here')
        if word == 'left':
            return or_left(run(rest, ctx, r[0]), r[1])
        return or_right(r[0], run(rest, ctx, r[1]))

    if word == 'unfold':
        toks = tail.split()
        names, at = toks, None
        if 'at' in toks:
            i = toks.index('at')
            names, at = toks[:i], toks[i + 1:]
        names = frozenset(names)
        for n in names:
            if n not in k.definitions:
                raise Stuck('%s is not a definition' % n)
        if at:
            for l in at:
                if l not in ctx.facts:
                    raise Stuck('no fact called ' + l)
                ctx = ctx.with_fact(l, unfold_fact(ctx.facts[l], names))
            return run(rest, ctx, goal)
        g = k.expand(goal, names)
        if g is goal:
            raise Stuck('nothing to unfold')
        return k.unfold(run(rest, ctx, g), goal, names)

    if word == 'rewrite':
        toks = tokenize(tail)
        at = None
        if 'at' in toks:
            i = toks.index('at')
            toks, at = toks[:i], toks[i + 1:]
        items = []
        for it in split_top(toks, ','):
            back = it[0] == '←'
            items.append((fact(it[1:] if back else it, ctx), back))
        if at:
            for l in at:
                th = ctx.facts[l]
                for f, back in items:
                    e = equation(f, back, th.concl, ctx)
                    P, _ = rewrite_once(th.concl, e)
                    th = subst(P, e, th)
                ctx = ctx.with_fact(l, th)
            return run(rest, ctx, goal)
        undo = []
        g = goal
        for f, back in items:
            e = equation(f, back, g, ctx)
            P, g = rewrite_once(g, e)
            undo.append((P, e))
        r = is_app(g, '=', 2)
        th = refl(r[0]) if r and r[0] is r[1] and not rest else run(rest, ctx, g)
        for P, e in reversed(undo):
            th = subst(P, sym(e), th)
        return th

    if word == 'subst':
        th = ctx.facts[tail.strip()]
        a, b = sides(th)
        if a.k == 'V' and a not in b.fv:
            v, t, e = a, b, sym(th)
        elif b.k == 'V' and b not in a.fv:
            v, t, e = b, a, th
        else:
            raise Stuck('neither side is a plain variable')
        ctx2 = Ctx(ctx.scope, {l: x for l, x in ctx.facts.items() if l != tail.strip()})
        # e: t = v
        table = {v: t}
        for l, x in list(ctx2.facts.items()):
            if v in x.concl.fv:
                P = k.lam(v, x.concl)
                ctx2 = ctx2.with_fact(l, subst(P, sym(e), x))
        P = k.lam(v, goal)
        return subst(P, e, run(rest, ctx2, k.app(P, t)))

    if word == 'induct' or word == 'strong':
        toks = tail.split()
        v = ctx.scope.get(toks[0])
        if v is None or v.k != 'V' or v.ty != N:
            raise Stuck('induction needs a number variable')
        moved, kept = revert(ctx, v)
        base_ctx = Ctx(ctx.scope, kept)
        g = carry(goal, moved)
        P = k.lam(v, g)
        if word == 'strong':
            m = fresh(N, 'm')
            ih = k.forall(m, k.imp(capp('<', m, v), k.app(P, m)))
            c2 = base_ctx.with_fact(toks[1], k.assume(ih))
            th = uncarry(c2, g, moved, lambda c, gg: run(rest, c, gg))
            th = k.mp(k.inst(cite('strong_induction'), P), k.gen(v, k.intro(ih, th)))
        else:
            end(rest)
            if len(kids) != 2 or kids[0].text.split()[0] != 'base' or kids[1].text.split()[0] != 'step':
                raise Stuck('induction needs `base` and `step`')
            sw = kids[1].text.split(None, 2)
            if len(sw) < 2:
                raise Stuck('`step` names the induction hypothesis')
            sn = Node('step ' + (sw[2] if len(sw) > 2 else ''), kids[1].line)
            sn.text = sn.text.strip()
            sn.kids = kids[1].kids
            zero = num(0)
            scope0 = {n: x for n, x in ctx.scope.items() if n != v.a}
            b = uncarry(Ctx(scope0, kept), k.app(P, zero), moved, lambda c, gg: run(nodes_of(kids[0]), c, gg))
            c2 = base_ctx.with_fact(sw[1], k.assume(g))
            nxt = capp('+', v, num(1)) if have('induction_plus') else k.app(k.const('S'), v)
            s = uncarry(c2, k.app(P, nxt), moved, lambda c, gg: run(nodes_of(sn), c, gg))
            lemma = 'induction_plus' if have('induction_plus') else 'induction'
            th = k.mp(k.inst(cite(lemma), P), b, k.gen(v, k.intro(g, s)))
        th = k.inst(th, v)
        return k.mp(th, *moved.values()) if moved else th

    if word == 'apply':
        f = fact(tokenize(tail), ctx)
        s = Search()
        for ps, c, fin in s.clauses(known(f)):
            mark = len(s.trail)
            if ps and s.unify(c, goal):
                goals = [s.walk(p) for p in ps]
                if any(s.metas(p) for p in goals):
                    s.undo(mark)
                    continue
                if kids:
                    blocks = [nodes_of(c) for c in kids]
                    if len(blocks) == len(goals) - 1:
                        blocks.append(rest)
                    else:
                        end(rest)
                else:
                    blocks = [rest]
                if len(blocks) != len(goals):
                    raise Stuck('this leaves %d goals: %s' % (len(goals), '; '.join(show(g) for g in goals)))
                return fin([run(b, ctx, g) for b, g in zip(blocks, goals)])
            s.undo(mark)
        raise Stuck('its conclusion does not match the goal')

    if word == 'calc':
        end(rest)
        ths, last = [], None
        lines = ([Node(tail, node.line)] if tail else []) + kids
        for n in lines:
            toks, why = split_by(tokenize(n.text))
            if toks[0] == '_':
                toks = toks[1:]
                ps = Parser(toks, ctx.scope)
                p = ps.infix(last, 50)
                if ps.peek() is not None:
                    raise ProofError('cannot read this step', n.line)
            else:
                p = parse(toks, ctx.scope)
            h, a = spine(p)
            if len(a) == 1:      # not (a = b)
                h, a = spine(a[0])
            last = a[-1]
            try:
                ths.append(justify(p, why if why is not None else ['ring'], ctx) if (why is not None or not n.kids)
                           else run(n.kids, ctx, p))
            except Stuck as e:
                raise ProofError('%s\n    in: %s\n%s' % (e, n.text, state(ctx, p)), n.line)
        if all(is_app(t.concl, '=', 2) for t in ths):
            th = ths[0]
            for t in ths[1:]:
                th = trans(th, t)
            if th.concl is goal:
                return th
            return find(goal, [th], 2)
        if is_app(ths[0].concl, 'cong', 3) or is_app(ths[-1].concl, 'cong', 3):
            return cong_chain(ths, goal)
        th = arith.prove(goal, ths, False)
        return th or find(goal, ths, 2)

    raise Stuck('unknown step: ' + word)


def cong_chain(ths, goal):
    m = None
    for t in ths:
        r = is_app(t.concl, 'cong', 3)
        if r:
            m = r[0]
    acc = None
    for t in ths:
        if is_app(t.concl, '=', 2):
            a, b = sides(t)
            t = k.mp(k.inst(cite('cong_of_eq'), m, a, b), t)
        if acc is None:
            acc = t
        else:
            _, a, b = is_app(acc.concl, 'cong', 3)
            _, _, c = is_app(t.concl, 'cong', 3)
            acc = k.mp(k.inst(cite('cong_trans'), m, a, b, c), acc, t)
    return acc if acc.concl is goal else find(goal, [acc], 2)
