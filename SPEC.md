# The proof file

`site/cairn.proof.txt` holds every proof on the cairn as plain text. This page is all you need to write a program that checks it. `check.js` and `check.py` are two such programs. If everything else in this repository is lost, keep the proof file and this page.

## Types and terms

A **type** is written with no spaces: `n` (numbers), `o` (statements), or `>AB` for functions from A to B. So `>nn` takes a number to a number, and `>>non` takes a property of numbers to a number.

A **term** is one of:

| term | type |
|---|---|
| a variable, which has a name and a type | its type |
| a constant, which has a name | the type it was declared with |
| an application `f x`, where f has type `>AB` and x has type A | B |
| a lambda, `x ↦ t`, where x has type A and t has type B | `>AB` |
| "for all x, p", where p has type `o` | `o` |
| "p implies q", where p and q have type `o` | `o` |

Variables with the same name and different types are different variables.

**Two terms count as the same** when they differ only in the names of bound variables, after simplifying both as far as they go with these two rules:

- `(x ↦ t) s` becomes t with s in place of x (renaming bound variables where needed, so that no variable of s is captured)
- `(x ↦ f x)` becomes f, when x does not occur in f

Everything has a type, so simplifying always ends, and the order does not matter. The easy way to do this is to keep every term simplified from the moment it is made, with numbered bound variables (de Bruijn indices).

## Lines

The first line is `cairn 1`. Every other line starts with one character and a space, with fields separated by single spaces. Terms are numbered from 0 through the whole file. Steps are numbered from 0 within one theorem. A line may only mention terms, steps and names that came before it.

**Terms.** Each of these lines makes the next term.

| line | the term |
|---|---|
| `v name type` | a variable |
| `c name` | a constant, already declared |
| `@ f x` | term f applied to term x |
| `\ v t` | the lambda that binds variable v in term t |
| `! v t` | "for all v, t" |
| `> p q` | "p implies q" |

**Declarations.**

| line | meaning |
|---|---|
| `p name type` | a primitive constant. There should be exactly three: `0`, `S` (the next number) and `pick`. |
| `d name t` | a new constant, defined to be term t. The name must be new and t must have no free variables. Its type is the type of t. |
| `a name t` | an axiom. The name must be new, and t must be a statement with no free variables. |

**Steps.** A step is a set of assumptions and a conclusion, written G ⊢ p. Each of these lines makes the next step.

| line | from | to |
|---|---|---|
| `A p` | a statement p | {p} ⊢ p |
| `I p s` | s: G ⊢ q | G without p ⊢ p implies q. (p need not be in G.) |
| `M s t` | s: G ⊢ p implies q, and t: H ⊢ p | G and H together ⊢ q |
| `G v s` | s: G ⊢ p, where variable v is not free in anything in G | G ⊢ for all v, p |
| `E s t` | s: G ⊢ for all x, p, where t has the type of x | G ⊢ p with t in place of x |
| `U s q name ...` | s: G ⊢ p, where p and q become the same once the named defined constants are replaced by their definitions, repeatedly, until none of those names is left | G ⊢ q |
| `X name` | an axiom, or a theorem already finished | ⊢ its statement |

`M s t u ...` means apply s to t, then the result to u, and so on. `E s t u ...` likewise.

**Finishing.** `T name s t` ends a theorem. Step s must have no assumptions, and its conclusion must be the same as term t, which must have no free variables. The name must not belong to an axiom or an earlier theorem. After this line the steps are forgotten and numbering starts again at 0. Terms are kept.

## What to print

A checker that says "accepted" is only half useful. It should also print the primitive constants and the axioms, because those are what the reader is asked to believe, and it should be able to print any theorem's statement with its definitions, because a proof of the wrong statement is worth nothing.
