// An independent checker for the proof file. It shares no code with the builder:
// it reads the proof file, a line at a time, and believes nothing it is told.
//
//   node check.js site/cairn.proof.txt
//
// The web page runs this same file in the browser.

function makeChecker() {
  const fail = (msg) => { throw new Error(msg); };

  // ---- types: 'n', 'o', or '>AB'. As strings, equality is equality.
  function typeEnd(s, i) {
    if (s[i] === 'n' || s[i] === 'o') return i + 1;
    if (s[i] === '>') return typeEnd(s, typeEnd(s, i + 1));
    return fail('bad type ' + s);
  }
  const typeParts = new Map();
  function parts(ty) {
    let r = typeParts.get(ty);
    if (!r) {
      if (ty[0] !== '>') fail('not a function type: ' + ty);
      const m = typeEnd(ty, 1);
      r = [ty.slice(1, m), ty.slice(m)];
      typeParts.set(ty, r);
    }
    return r;
  }

  // ---- terms: one object per term, bound variables as indices
  const V = 0, B = 1, C = 2, APP = 3, LAM = 4, ALL = 5, IMP = 6;
  const pool = new Map();
  let count = 0;
  const none = new Set();

  function join(a, b) {
    if (a === b || b.size === 0) return a;
    if (a.size === 0) return b;
    let small = a, big = b;
    if (a.size > b.size) { small = b; big = a; }
    let inside = true;
    for (const x of small) if (!big.has(x)) { inside = false; break; }
    if (inside) return big;
    const r = new Set(big);
    for (const x of small) r.add(x);
    return r;
  }
  function make(k, a, b, ty, loose, free) {
    const key = k + ' ' + (a.id === undefined ? a : '.' + a.id) + ' ' + (b === null ? '' : b.id) + ' ' + ty;
    let t = pool.get(key);
    if (!t) {
      t = { k, a, b, ty, loose, free, id: count++ };
      if (k === V) t.free = new Set([t]);
      pool.set(key, t);
    }
    return t;
  }
  const bound = (i, ty) => make(B, i, null, ty, i + 1, none);

  function app(f, x) {
    const [from, to] = parts(f.ty);
    if (from !== x.ty) fail('ill-typed application');
    if (f.k === LAM) return put(f.b, 0, x);
    return make(APP, f, x, to, Math.max(f.loose, x.loose), join(f.free, x.free));
  }
  function lam(ty, body) {
    if (body.k === APP && body.b.k === B && body.b.a === 0 && !occurs(body.a, 0)) return shift(body.a, -1, 1);
    return make(LAM, ty, body, '>' + ty + body.ty, Math.max(body.loose - 1, 0), body.free);
  }
  function all(ty, body) {
    if (body.ty !== 'o') fail('for all: not a statement');
    return make(ALL, ty, body, 'o', Math.max(body.loose - 1, 0), body.free);
  }
  function imp(p, q) {
    if (p.ty !== 'o' || q.ty !== 'o') fail('implies: not a statement');
    return make(IMP, p, q, 'o', Math.max(p.loose, q.loose), join(p.free, q.free));
  }
  function occurs(t, i) {
    if (t.loose <= i) return false;
    if (t.k === B) return t.a === i;
    if (t.k === LAM || t.k === ALL) return occurs(t.b, i + 1);
    return occurs(t.a, i) || occurs(t.b, i);
  }
  function shift(t, by, cut) {
    if (by === 0 || t.loose <= cut) return t;
    switch (t.k) {
      case B: return bound(t.a + by, t.ty);
      case LAM: return lam(t.a, shift(t.b, by, cut + 1));
      case ALL: return all(t.a, shift(t.b, by, cut + 1));
      case APP: return app(shift(t.a, by, cut), shift(t.b, by, cut));
      default: return imp(shift(t.a, by, cut), shift(t.b, by, cut));
    }
  }
  // walk a term, rebuilding it; `leaf` handles variables and may skip whole terms
  function walk(t, d, skip, leaf, memo) {
    if (skip(t, d)) return t;
    if (t.k === V || t.k === B || t.k === C) return leaf(t, d);
    let m = memo[d] || (memo[d] = new Map());
    let r = m.get(t);
    if (r) return r;
    switch (t.k) {
      case LAM: r = lam(t.a, walk(t.b, d + 1, skip, leaf, memo)); break;
      case ALL: r = all(t.a, walk(t.b, d + 1, skip, leaf, memo)); break;
      case APP: r = app(walk(t.a, d, skip, leaf, memo), walk(t.b, d, skip, leaf, memo)); break;
      default: r = imp(walk(t.a, d, skip, leaf, memo), walk(t.b, d, skip, leaf, memo));
    }
    m.set(t, r);
    return r;
  }
  // put u in place of index d
  function put(t, d0, u) {
    return walk(t, d0, (t, d) => t.loose <= d,
      (t, d) => (t.a === d ? shift(u, d, 0) : bound(t.a - 1, t.ty)), []);
  }
  // turn a free variable into an index
  function bind(t, v) {
    return walk(t, 0, (t) => !t.free.has(v), (t, d) => bound(d, v.ty), []);
  }

  // ---- what has been declared
  const signature = new Map(), definitions = new Map(), axioms = new Map(), stones = new Map();
  const restsOn = new Map();

  const expandMemos = new Map();
  function expand(t, names) {
    const key = names.join(' ');
    let memo = expandMemos.get(key);
    if (!memo) expandMemos.set(key, memo = new Map());
    const go = (t) => {
      if (t.k === V || t.k === B) return t;
      let r = memo.get(t);
      if (r) return r;
      switch (t.k) {
        case C: r = names.includes(t.a) ? go(definitions.get(t.a)) : t; break;
        case LAM: r = lam(t.a, go(t.b)); break;
        case ALL: r = all(t.a, go(t.b)); break;
        case APP: r = app(go(t.a), go(t.b)); break;
        default: r = imp(go(t.a), go(t.b));
      }
      memo.set(t, r);
      return r;
    };
    return go(t);
  }

  // ---- the file
  let terms = [], steps = [], lines = 0, moves = 0, cited = new Set();
  const term = (s) => terms[+s] || fail('no term ' + s);
  const step = (s) => steps[+s] || fail('no step ' + s);
  const closed = (t) => t.ty === 'o' && t.free.size === 0;
  const fresh = (name) => {
    if (axioms.has(name) || stones.has(name)) fail(name + ' is already taken');
  };
  const without = (hyps, p) => {
    if (!hyps.has(p)) return hyps;
    const r = new Set(hyps);
    r.delete(p);
    return r;
  };

  function line(s) {
    lines++;
    if (lines === 1) return s === 'cairn 1' ? null : fail('not a cairn file');
    const w = s.split(' ');
    switch (w[0]) {
      // terms
      case 'v': if (typeEnd(w[2], 0) !== w[2].length) fail('bad type'); terms.push(make(V, w[1], null, w[2], 0, null)); return null;
      case 'c': terms.push(make(C, w[1], null, signature.get(w[1]) || fail('unknown constant ' + w[1]), 0, none)); return null;
      case '@': terms.push(app(term(w[1]), term(w[2]))); return null;
      case '>': terms.push(imp(term(w[1]), term(w[2]))); return null;
      case '\\': case '!': {
        const v = term(w[1]);
        if (v.k !== V) fail('only a variable can be bound');
        terms.push((w[0] === '!' ? all : lam)(v.ty, bind(term(w[2]), v)));
        return null;
      }
      // declarations
      case 'p':
        if (signature.has(w[1]) || typeEnd(w[2], 0) !== w[2].length) fail('bad symbol');
        signature.set(w[1], w[2]);
        return null;
      case 'd': {
        const t = term(w[2]);
        if (signature.has(w[1])) fail(w[1] + ' is already defined');
        if (t.free.size) fail('a definition must be closed');
        signature.set(w[1], t.ty);
        definitions.set(w[1], t);
        return null;
      }
      case 'a': {
        const t = term(w[2]);
        fresh(w[1]);
        if (!closed(t)) fail('an axiom must be a closed statement');
        axioms.set(w[1], t);
        restsOn.set(w[1], new Set([w[1]]));
        return { kind: 'axiom', name: w[1] };
      }
      // the seven moves
      case 'A': {
        const p = term(w[1]);
        if (p.ty !== 'o') fail('assume: not a statement');
        steps.push({ hyps: new Set([p]), concl: p });
        break;
      }
      case 'I': {
        const p = term(w[1]), t = step(w[2]);
        steps.push({ hyps: without(t.hyps, p), concl: imp(p, t.concl) });
        break;
      }
      case 'M': {
        let { hyps, concl } = step(w[1]);
        for (let i = 2; i < w.length; i++) {
          const a = step(w[i]);
          if (concl.k !== IMP || concl.a !== a.concl) fail('the premise does not match');
          hyps = join(hyps, a.hyps);
          concl = concl.b;
        }
        steps.push({ hyps, concl });
        break;
      }
      case 'G': {
        const v = term(w[1]), t = step(w[2]);
        if (v.k !== V) fail('only a variable can be generalised');
        for (const h of t.hyps) if (h.free.has(v)) fail('the variable is still in use');
        steps.push({ hyps: t.hyps, concl: all(v.ty, bind(t.concl, v)) });
        break;
      }
      case 'E': {
        const t = step(w[1]);
        let c = t.concl;
        for (let i = 2; i < w.length; i++) {
          const x = term(w[i]);
          if (c.k !== ALL || c.a !== x.ty) fail('cannot instantiate');
          c = put(c.b, 0, x);
        }
        steps.push({ hyps: t.hyps, concl: c });
        break;
      }
      case 'U': {
        const t = step(w[1]), q = term(w[2]), names = w.slice(3);
        for (const n of names) if (!definitions.has(n)) fail('no definition of ' + n);
        if (q.ty !== 'o' || expand(t.concl, names) !== expand(q, names)) fail('not the same statement');
        steps.push({ hyps: t.hyps, concl: q });
        break;
      }
      case 'X': {
        const c = stones.get(w[1]) || axioms.get(w[1]) || fail('nothing called ' + w[1]);
        cited.add(w[1]);
        steps.push({ hyps: none, concl: c });
        break;
      }
      // a finished stone
      case 'T': {
        const t = step(w[2]), c = term(w[3]);
        fresh(w[1]);
        if (t.hyps.size || !closed(c) || t.concl !== c) fail('this does not prove ' + w[1]);
        stones.set(w[1], c);
        const ground = new Set();
        for (const n of cited) for (const a of restsOn.get(n)) ground.add(a);
        restsOn.set(w[1], ground);
        const r = { kind: 'stone', name: w[1], moves: steps.length, uses: [...cited], axioms: [...ground] };
        steps = [];
        cited = new Set();
        return r;
      }
      default: fail('unknown line: ' + s);
    }
    moves++;
    return null;
  }

  // ---- printing a statement as the checker holds it
  const infix = { '↔': [20, 21, 21], '∨': [30, 31, 30], '∧': [35, 36, 35], '=': [50, 51, 51], '≤': [50, 51, 51],
    '<': [50, 51, 51], '∣': [50, 51, 51], '+': [65, 65, 66], '-': [65, 65, 66], '*': [70, 70, 71], '/': [70, 70, 71],
    '%': [70, 70, 71], '^': [75, 76, 75] };
  const letters = { n: 'abcdehijklmn', o: 'pqrst' };
  function typeText(ty) {
    if (ty === 'n') return 'N';
    if (ty === 'o') return 'Prop';
    const [a, b] = parts(ty);
    return (a[0] === '>' ? '(' + typeText(a) + ')' : typeText(a)) + '→' + typeText(b);
  }
  function show(t, level = 0, depth = 0) {
    const wrap = (mine, s) => (mine < level ? '(' + s + ')' : s);
    const binder = (sym, b) => {
      const pool = letters[b.a] || 'fgFGH';
      const name = pool[depth % pool.length] + (depth >= pool.length ? Math.floor(depth / pool.length) : '');
      const v = make(V, name, null, b.a, 0, null);
      return wrap(5, sym + name + (b.a === 'n' ? '' : ':' + typeText(b.a)) + ', ' + show(put(b.b, 0, v), 0, depth + 1));
    };
    if (t.k === ALL) return binder('∀', t);
    if (t.k === LAM) return binder('λ', t);
    if (t.k === IMP) return wrap(25, show(t.a, 26, depth) + ' → ' + show(t.b, 25, depth));
    let n = 0, z = t;
    while (z.k === APP && z.a.k === C && z.a.a === 'S') { z = z.b; n++; }
    if (z.k === C && z.a === '0') return String(n);
    if (t.k !== APP) return String(t.a);
    const args = [];
    let h = t;
    while (h.k === APP) { args.unshift(h.b); h = h.a; }
    if (h.k === C) {
      const op = infix[h.a];
      if (op && args.length === 2) return wrap(op[0], show(args[0], op[1], depth) + ' ' + h.a + ' ' + show(args[1], op[2], depth));
      if (h.a === '¬') return wrap(40, '¬' + show(args[0], 41, depth));
      if (h.a[0] === '∃' && args[0].k === LAM) return binder('∃', args[0]);
    }
    return wrap(100, [show(h, 100, depth), ...args.map((x) => show(x, 101, depth))].join(' '));
  }

  // give up on the stone in progress; anything that cites it will fail too
  function abandon() { steps = []; cited = new Set(); }

  return {
    line, show, abandon, stones, axioms, definitions, signature, restsOn,
    get moves() { return moves; },
    get lines() { return lines; },
  };
}

if (typeof module !== 'undefined' && typeof require !== 'undefined' && require.main === module) {
  const fs = require('fs');
  const path = process.argv[2] || 'site/cairn.proof.txt';
  const c = makeChecker();
  const t0 = Date.now();
  let n = 0;
  for (const l of fs.readFileSync(path, 'utf8').split('\n')) {
    if (!l) continue;
    try { c.line(l); } catch (e) {
      console.error('REJECTED at line ' + (c.lines) + ': ' + e.message + '\n  ' + l);
      process.exit(1);
    }
    n++;
  }
  const want = process.argv[3];
  console.log('accepted: ' + c.stones.size + ' stones, ' + c.moves + ' moves, ' + n + ' lines, ' + (Date.now() - t0) + ' ms');
  console.log('symbols taken as given: ' + [...c.signature.keys()].filter((x) => !c.definitions.has(x)).join(', '));
  console.log('axioms:');
  for (const [name, f] of c.axioms) console.log('  ' + name + ': ' + c.show(f));
  if (want) console.log(want + ': ' + c.show(c.stones.get(want)) + '\n  rests on ' + ([...c.restsOn.get(want)].join(', ') || 'nothing'));
}
if (typeof module !== 'undefined') module.exports = { makeChecker };
