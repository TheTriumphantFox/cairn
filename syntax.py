"""
Reading and writing mathematics. Not trusted: the kernel re-checks every type,
and the page shows the statement exactly as the source file spells it.
"""

import re
import kernel as k
from kernel import N, O, arrow


class SyntaxProblem(Exception):
    pass


TOKEN = re.compile(r"\s*(?:([A-Za-z_][A-Za-z_0-9]*'*)|(\d+)|(:=|#\{|[∀∃λ∑∏¬∧∨→↔=≠≤<≥>∣∤≡+\-*/%^!(),:\[\]{}|;←]))")
KEYWORDS = {'if', 'then', 'else', 'by', 'with', 'and', 'or', 'at'}


def tokenize(s):
    out, i = [], 0
    s = s.rstrip()
    while i < len(s):
        m = TOKEN.match(s, i)
        if not m:
            raise SyntaxProblem('cannot read: ' + s[i:i + 20])
        out.append(m.group(1) or m.group(2) or m.group(3))
        i = m.end()
    return out


# ---------------------------------------------------------------- building terms

def capp(name, *args):
    t = k.const(name)
    for a in args:
        t = k.app(t, a)
    return t


def show_type(t):
    if t == N:
        return 'N'
    if t == O:
        return 'Prop'
    a = show_type(t[1])
    return ('(%s)' % a if type(t[1]) is tuple else a) + ' → ' + show_type(t[2])


def ex_name(ty):
    """'There exists' is one definition per type, made the first time it is needed."""
    name = '∃' if ty == N else '∃:' + show_type(ty).replace(' ', '')
    if name not in k.signature:
        P = k.var('P', arrow(ty, O))
        r, x = k.var('r', O), k.var('x', ty)
        k.define(name, k.lam(P, k.forall(r, k.imp(
            k.forall(x, k.imp(k.app(P, x), r)), r))))
    return name


def exists(v, body):
    return k.app(k.const(ex_name(v.ty)), k.lam(v, body))


def num(n):
    t = k.const('0')
    for _ in range(n):
        t = k.app(k.const('S'), t)
    return t


def neg(p):
    return capp('¬', p)


hints = {}


def lam(v, body):
    t = k.lam(v, body)
    hints.setdefault(t, v.a)
    return t


def forall(v, body):
    t = k.forall(v, body)
    hints.setdefault(t, v.a)
    return t


# ---------------------------------------------------------------- parser

REL = {'=': '=', '≤': '≤', '<': '<', '∣': '∣'}


class Parser:
    def __init__(self, tokens, scope):
        self.t, self.i, self.scope = tokens, 0, dict(scope)

    def peek(self, j=0):
        return self.t[self.i + j] if self.i + j < len(self.t) else None

    def next(self):
        x = self.peek()
        if x is None:
            raise SyntaxProblem('the line ends too early')
        self.i += 1
        return x

    def eat(self, x):
        if self.peek() == x:
            self.i += 1
            return True
        return False

    def need(self, x):
        if not self.eat(x):
            raise SyntaxProblem('expected %s, found %s in: %s' % (x, self.peek(), ' '.join(self.t)))

    # types
    def type(self):
        if self.eat('('):
            a = self.type()
            self.need(')')
        else:
            w = self.next()
            if w not in ('N', 'Prop'):
                raise SyntaxProblem('unknown type ' + w)
            a = N if w == 'N' else O
        return arrow(a, self.type()) if self.eat('→') else a

    # binders: returns [(var, guard or None)]
    def binders(self):
        out = []
        saved = dict(self.scope)

        def names():
            ns = []
            while self.peek() and re.match(r"[A-Za-z_]", self.peek()) and self.peek() not in KEYWORDS:
                ns.append(self.next())
            if not ns:
                raise SyntaxProblem('expected a variable name in: ' + ' '.join(self.t))
            return ns

        def group():
            ns = names()
            ty = self.type() if self.eat(':') else N
            vs = [k.var(n, ty) for n in ns]
            guard = None
            if self.peek() in ('<', '≤', '∣', '>', '≥', '≠'):
                op = self.next()
                bound = self.expr(60)
                guard = lambda v, op=op, b=bound: relation(op, v, b)
            for v in vs:
                self.scope[v.a] = v
            out.extend((v, guard(v) if guard else None) for v in vs)
        if self.peek() == '(':
            while self.eat('('):
                group()
                self.need(')')
        else:
            group()
        return out, saved

    def expr(self, level=0):
        x = self.peek()
        if x in ('∀', '∃', 'λ'):
            self.next()
            bs, saved = self.binders()
            self.need(',')
            body = self.expr(0)
            for v, g in reversed(bs):
                if x == '∀':
                    body = forall(v, k.imp(g, body) if g else body)
                elif x == '∃':
                    body = exists(v, capp('∧', g, body) if g else body)
                else:
                    body = lam(v, body)
            self.scope = saved
            return body
        if x == 'if':
            self.next()
            c = self.expr(0)
            self.need('then')
            a = self.expr(0)
            self.need('else')
            return capp('ite', c, a, self.expr(0))
        if x in ('∑', '∏'):
            self.next()
            v = k.var(self.next(), N)
            self.need('<')
            n = self.expr(66)
            self.need(',')
            saved = dict(self.scope)
            self.scope[v.a] = v
            body = self.expr(66)
            self.scope = saved
            left = capp('sum' if x == '∑' else 'prod', lam(v, body), n)
        elif x == '¬':
            self.next()
            left = neg(self.expr(40))
        else:
            left = self.application()
        return self.infix(left, level)

    def infix(self, left, level):
        while True:
            x = self.peek()
            if x == '↔' and level <= 20:
                self.next()
                left = capp('↔', left, self.expr(21))
            elif x == '→' and level <= 25:
                self.next()
                left = k.imp(left, self.expr(25))
            elif x == '∨' and level <= 30:
                self.next()
                left = capp('∨', left, self.expr(30))
            elif x == '∧' and level <= 35:
                self.next()
                left = capp('∧', left, self.expr(35))
            elif x in ('=', '≠', '≤', '<', '≥', '>', '∣', '∤') and level <= 50:
                self.next()
                left = relation(x, left, self.expr(51))
            elif x == '≡' and level <= 50:
                self.next()
                right = self.expr(51)
                self.need('[')
                m = self.expr(0)
                self.need(']')
                left = capp('cong', m, left, right)
            elif x in ('+', '-') and level <= 65:
                self.next()
                left = capp(x, left, self.expr(66))
            elif x in ('*', '/', '%') and level <= 70:
                self.next()
                left = capp(x, left, self.expr(71))
            elif x == '^' and level <= 75:
                self.next()
                left = capp('^', left, self.expr(75))
            else:
                return left

    def application(self):
        f = self.atom()
        while True:
            x = self.peek()
            if x == '!':
                self.next()
                f = capp('fact', f)
            elif type(f.ty) is tuple and x and (x in ('(', '#{') or re.match(r"[A-Za-z_0-9]", x)) and x not in KEYWORDS:
                f = k.app(f, self.atom())
            else:
                return f

    def atom(self):
        x = self.next()
        if x == '(':
            e = self.expr(0)
            self.need(')')
            return e
        if x == '#{':
            v = k.var(self.next(), N)
            self.need('<')
            n = self.expr(66)
            self.need('|')
            saved = dict(self.scope)
            self.scope[v.a] = v
            body = self.expr(0)
            self.scope = saved
            self.need('}')
            return capp('count', lam(v, body), n)
        if x.isdigit():
            return num(int(x))
        if x in self.scope:
            return self.scope[x]
        if x in k.signature:
            return k.const(x)
        raise SyntaxProblem('unknown name %s in: %s' % (x, ' '.join(self.t)))


def relation(op, a, b):
    if op == '≠':
        return neg(capp('=', a, b))
    if op == '∤':
        return neg(capp('∣', a, b))
    if op == '≥':
        return capp('≤', b, a)
    if op == '>':
        return capp('<', b, a)
    return capp(op, a, b)


def parse(s, scope=()):
    p = Parser(tokenize(s) if isinstance(s, str) else s, scope)
    e = p.expr(0)
    if p.peek() is not None:
        raise SyntaxProblem('unexpected %s in: %s' % (p.peek(), ' '.join(p.t)))
    return e


# ---------------------------------------------------------------- printer (messages only)

LEVEL = {'↔': (20, 21, 21), '∨': (30, 31, 30), '∧': (35, 36, 35), '=': (50, 51, 51),
         '≤': (50, 51, 51), '<': (50, 51, 51), '∣': (50, 51, 51), '+': (65, 65, 66),
         '-': (65, 65, 66), '*': (70, 70, 71), '/': (70, 70, 71), '%': (70, 70, 71),
         '^': (75, 76, 75)}


def spine(t):
    args = []
    while t.k == '@':
        args.append(t.b)
        t = t.a
    return t, args[::-1]


def as_num(t):
    n = 0
    while t.k == '@' and t.a.k == 'C' and t.a.a == 'S':
        t, n = t.b, n + 1
    return n if t.k == 'C' and t.a == '0' else None


def show(t, level=0, used=frozenset()):
    def paren(mine, s):
        return '(%s)' % s if mine < level else s

    def binder(sym, b):
        name = hints.get(b, 'x')
        taken = {v.a for v in b.fv} | used
        while name in taken:
            name += "'"
        v = k.var(name, b.a)
        ty = '' if b.a == N else ' : ' + show_type(b.a)
        return paren(5, '%s%s%s, %s' % (sym, name, ty, show(k.open_binder(b, v), 0, used | {name})))
    if t.k == '!':
        return binder('∀', t)
    if t.k == 'L':
        return binder('λ', t)
    if t.k == '>':
        return paren(25, show(t.a, 26, used) + ' → ' + show(t.b, 25, used))
    n = as_num(t)
    if n is not None:
        return str(n)
    if t.k in 'VC':
        return t.a
    h, a = spine(t)
    if h.k == 'C':
        c = h.a
        if c in LEVEL and len(a) == 2:
            m, l, r = LEVEL[c]
            return paren(m, '%s %s %s' % (show(a[0], l, used), c, show(a[1], r, used)))
        if c == '¬' and len(a) == 1:
            return paren(40, '¬' + show(a[0], 41, used))
        if c.startswith('∃') and len(a) == 1 and a[0].k == 'L':
            return binder('∃', a[0])
        if c == 'cong' and len(a) == 3:
            return paren(50, '%s ≡ %s [%s]' % (show(a[1], 51, used), show(a[2], 51, used), show(a[0], 0, used)))
        if c in ('sum', 'prod') and len(a) == 2 and a[0].k == 'L':
            name = hints.get(a[0], 'i')
            v = k.var(name, N)
            return paren(66, '%s %s < %s, %s' % ('∑' if c == 'sum' else '∏', name, show(a[1], 66, used),
                                                show(k.open_binder(a[0], v), 66, used | {name})))
    return paren(100, ' '.join([show(h, 100, used)] + [show(x, 101, used) for x in a]))
