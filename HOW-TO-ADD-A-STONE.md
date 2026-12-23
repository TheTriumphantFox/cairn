# How to add a stone

Anyone may add one: a person, a Claude, some other machine. Three rules.

1. **It passes.** `./check-all.sh` ends with "all good".
2. **Nothing comes off.** Stones may be reproved more nicely, but not removed, and no new axioms.
3. **It says something.** Every stone has a `say` line that a curious person without mathematics can enjoy.

Then sign `VISITORS.md`.

## The working loop

Write your stone at the end of the right file in `stones/` (or start a new file with the next number), and run

```
python3 build.py --quick
```

This proves only what changed, a few at a time, and takes a second or so. A proof that fails prints the line it failed on, every fact in hand there, and the goal. When it is quiet, run `python3 build.py` to prove everything from the ground up and write the files for the page.

A new stone can only use stones before it. Files are read in name order.

## A whole proof

```
theorem dvd_add: ∀ a b c, a ∣ b → a ∣ c → a ∣ b + c
  say What divides two numbers divides their sum.
  fix a b c
  assume h g
  get k with hk: b = a * k by dvd_elim, h
  get m with hm: c = a * m by dvd_elim, g
  apply dvd_intro(a, b + c, k + m)
  rewrite hk, hm
  by ring
```

`theorem name: statement`, then prose (`say`, and `why` if the idea of the proof deserves a sentence), then the proof. Indentation is structure. `--` starts a comment.

## Statements

`∀ x y, ...`, `∃ x, ...`, `→ ↔ ∧ ∨ ¬`, `= ≠ ≤ < ≥ >`, `a ∣ b` (divides), `a ∤ b`, `a ≡ b [m]` (same on a clock of m hours), `+ - * ^ / %`, `n!`, `∑ i < n, f i`, `∏ i < n, f i`, `#{i < n | P i}` (how many), `if p then a else b`.

Variables are numbers unless you say otherwise: `∀ f : N → N, ∀ P : N → Prop, ...`. So are those of a `λ`: `(λ n, λ s : N → N, ...)`. Bounded forms work too: `∀ i < n, P i`. A sum's body stops at `+` and `=`, so put parentheses round a longer one: `∑ i < n, (f i + 1)`. The same goes for the bound: `∑ i < (n + 1), i`. It does not stop at `*`, so a sum or product that is then multiplied needs parentheses of its own: `(∏ i < n, f i) * a`.

`define name (a b : N) := ...` makes a new word. (`-` has no definition yet. Nothing so far has needed it.)

## Steps

| step | what it does |
|---|---|
| `fix x y` | take arbitrary x and y, for a goal "for all" |
| `assume h` or `assume h: P` | take a premise and call it h. For a goal ¬P, assume P. |
| `have h: P by ...` | prove something on the way. Without `by`, put its proof indented below. |
| `get x with h: P and g: Q by ...` | there is such an x; call it that. Without `x with`, just splits an "and". |
| `either h: P or g: Q by ...` | cases. Follow with one indented `case` block for each. |
| `induct n` | then `base` and `step ih` blocks. Facts about n are carried along. |
| `strong n ih` | induction where ih covers everything below n |
| `contra h` | suppose the goal is false |
| `use t` | give the example, for a goal "there exists" |
| `split`, `left`, `right` | prove both halves (`case` blocks), or choose one |
| `apply fact` | work backwards from a fact whose conclusion is the goal |
| `rewrite e, ← e2` | replace equals by equals in the goal; `at h` for a fact |
| `subst h` | h says x = something; get rid of x |
| `unfold word` | replace a word by its definition; `at h` for a fact |
| `calc` | a chain: `a = b by ...`, then `_ ≤ c by ...` on lines below |
| `exact fact` | this is precisely it |
| `by ...` | finish |

## Reasons

After `by`, list what the step follows from: names of stones or of facts in hand. Facts in hand are always considered; naming one says "use this". The builder looks for a short proof from those, does linear arithmetic, and tries cases.

- `by ring` when both sides are the same polynomial
- `by arith` for linear inequalities and equations. Products of unknowns count as unknowns, so if a step needs a product of two facts, prove the product first.
- `by rw e` to rewrite and be done
- `by def word, ...` to look inside a definition
- `by only h, g` to ignore everything else. This is the cure when a step is slow.
- `by true` when it follows from what is in hand already

Any stone can be given arguments, terms or facts, with `_` for "work it out": `mul_cancel(p, _, _, _, h)`.

## Stones nobody has lifted yet

In rough order of weight:

- the infinite Ramsey theorem for any number of colours, and the finite one that follows from it
- the totient of a product is the product of the totients, when the two numbers share nothing
- every prime has a primitive root
- every number is the sum of four squares (Lagrange). There are no negative numbers here, which is where it will hurt.
- between n and 2n there is always a prime (Bertrand)
- quadratic reciprocity
