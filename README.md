# The Pythagorean theorem in Lean 4, proved and explained

This repository contains a complete, compiling Lean 4 proof of the Pythagorean
theorem, together with a walkthrough written for someone who knows high school
geometry but has never seen Lean.

## 1. What is proved, and how to check it

**Versions used**

- Lean 4.24.0 (`leanprover/lean4:v4.24.0`)
- Mathlib `v4.24.0`, pinned in `lakefile.toml` and `lake-manifest.json`

**Exact commands**

```
git clone <this repo>
cd pythagoras-lean
lake exe cache get     # download prebuilt Mathlib oleans, a few minutes
lake build             # must print: Build completed successfully
```

The last line of `Pythagoras.lean` is `#print axioms Pythagoras.pythagoras`.
On a successful build Lean prints:

```
'Pythagoras.pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Those three are the standard Lean/Mathlib axioms, shared by essentially all of
Mathlib. The file contains no `sorry`, no `admit`, no `axiom` declaration of our
own, and no `@[implemented_by]` tricks. The proof is checked by the Lean kernel,
not by a test suite.

**The statement.** Three points `A`, `B`, `C` of the real plane. If the sides
`AB` and `AC` are perpendicular, then the square of the hypotenuse `BC` is the
sum of the squares of the legs `AB` and `AC`:

```lean
theorem pythagoras (A B C : ℝ × ℝ) (h : dot A B C = 0) :
    sqdist B C = sqdist A B + sqdist A C
```

where `sqdist P Q = (Q.1 - P.1)^2 + (Q.2 - P.2)^2` and `dot A B C` is the dot
product `(B - A) . (C - A)`. Perpendicularity is exactly the vanishing of that
dot product, so the hypothesis is the usual right angle condition, written in
coordinates.

**Contents of `Pythagoras.lean`**

| Name | Role |
| --- | --- |
| `sqdist` | squared distance between two points, by coordinates |
| `dot` | dot product of the two vectors leaving `A` |
| `sqdist_sub` | the single algebraic identity used by the proof |
| `sqdist_sub_of_dot_eq_zero` | kills the cross term using the right angle |
| `pythagoras` | the theorem itself, for a right triangle in the plane |
| `pythagoras_inner` | the same relation for two orthogonal vectors in `EuclideanSpace ℝ (Fin 2)` |
| two `example`s | 3-4-5 triangle checked numerically by `norm_num` |

This is deliberately not a one line alias of `Mathlib`'s existing theorem. The
argument is carried out from the definition of squared distance, through an
explicit expansion of a squared difference of vectors, and only then uses the
right angle hypothesis. The abstract inner product version `pythagoras_inner`
is added as a second, independent formulation.

## 2. How the proof works, step by step

Notation: write `u = B - A` and `v = C - A` for the two vectors leaving the
vertex `A`. In coordinates,

- `u = (B.1 - A.1, B.2 - A.2)`
- `v = (C.1 - A.1, C.2 - A.2)`

The segment `BC` is the difference `u - v`, because going from `B` to `C` means
undoing `u` and then applying `v`.

**Step 1. Expand a squared difference (`sqdist_sub`).**

In coordinates, with `u = (u₁, u₂)` and `v = (v₁, v₂)`,

```
|u - v|^2 = (u₁ - v₁)^2 + (u₂ - v₂)^2
          = u₁^2 + u₂^2 + v₁^2 + v₂^2 - 2 (u₁ v₁ + u₂ v₂)
          = |u|^2 + |v|^2 - 2 (u . v)
```

This is the only computation in the whole proof, and in Lean it is the two
words `unfold sqdist dot; ring`. The tactic `ring` proves polynomial identities
by normalising both sides, so Lean checks every coefficient rather than taking
our word for it. In the file this is

```lean
theorem sqdist_sub (A B C : ℝ × ℝ) :
    sqdist B C = sqdist A B + sqdist A C - 2 * dot A B C := by
  unfold sqdist dot
  ring
```

Reading it in geometry: the square on the hypotenuse, plus twice the product of
the legs and the cosine of the angle between them, equals the sum of the squares
on the legs. That is the law of cosines, obtained here purely by expanding
squares.

**Step 2. Use the right angle (`sqdist_sub_of_dot_eq_zero`).**

A right angle at `A` means the two legs are perpendicular, and perpendicular
means the dot product is zero: `u . v = 0`. Substituting `0` for the cross term
removes the correction term entirely. In Lean:

```lean
theorem sqdist_sub_of_dot_eq_zero (A B C : ℝ × ℝ) (h : dot A B C = 0) :
    sqdist B C = sqdist A B + sqdist A C - 2 * 0 := by
  rw [sqdist_sub, h]
```

`rw [sqdist_sub, h]` rewrites the goal using Step 1 and then using the
hypothesis, so the statement becomes the one displayed.

**Step 3. Clean up (`pythagoras`).**

`2 * 0` is `0`, and subtracting zero changes nothing:

```lean
theorem pythagoras (A B C : ℝ × ℝ) (h : dot A B C = 0) :
    sqdist B C = sqdist A B + sqdist A C := by
  rw [sqdist_sub_of_dot_eq_zero A B C h]
  ring
```

The final `ring` removes the `- 2 * 0`. The three steps are kept as separate
theorems on purpose: each one corresponds to one sentence of the geometric
argument, and Lean will refuse to accept any of them if the algebra is wrong.

**The numerical checks.** The two `example`s compute `3^2 + 4^2` and `5^2` from
the definitions with `norm_num`, which evaluates the arithmetic inside Lean. A
reader who wants to see the theorem actually produce numbers can read those two
lines first.

**The abstract version (`pythagoras_inner`).** The same statement is proved for
two orthogonal vectors of `EuclideanSpace ℝ (Fin 2)`, this time by combining
Mathlib's identity `‖u - v‖^2 = ‖u‖^2 - 2⟪u, v⟫ + ‖v‖^2` with the hypothesis
`inner ℝ u v = 0`. It is included to show that the coordinate proof above is not
an accident of the chosen encoding.

## 3. How Lean works, for a beginner

**A proof assistant is a program that checks proofs.** You write mathematics in
a formal language, and a small trusted core, the kernel, verifies every step
against the rules. If the kernel accepts the file, the theorem is proved
relative to the axioms that the file declares. Lean 4 is such a system, and it
is also a full programming language, which is why the same tool is used for
software verification.

**Types and propositions.** In Lean every expression has a type. The number `3`
has type `Nat`, the point `(3, 0)` has type `ℝ × ℝ`, and a statement such as
`sqdist B C = sqdist A B + sqdist A C` has type `Prop`, the type of
propositions. A theorem is a definition whose type is a proposition: proving the
proposition means producing an expression of that type. This is the
propositions as types correspondence, and it is why a proof and a program are
the same kind of object in Lean.

**Definitions, theorems and the difference.** `def` introduces an object
(`sqdist`, `dot`). `theorem` and `lemma` introduce a proposition together with
its proof. The keywords do not change what is stored: a theorem is a definition
whose type happens to be a proposition.

**Tactics.** A proof can be written as a single term, but long terms are
unreadable. Tactics are commands that build the proof term for you, step by
step. `unfold` replaces a name by its definition. `rw [h]` rewrites the goal
using an equation `h`. `ring` normalises both sides of a polynomial identity and
closes the goal when they agree. `norm_num` evaluates concrete arithmetic. After
each tactic the system prints the remaining goal, which is how interactive users
work: the proof is a conversation with the goal state.

**The kernel.** Tactics are not trusted. Whatever a tactic does, it produces a
proof term, and that term is checked by the kernel, which knows only a handful
of primitive rules: application, abstraction, definitional unfolding, and the
axioms. A bug in a tactic can make it fail to prove something, but it cannot
make the kernel accept a false statement, unless the kernel itself is buggy.
That is why "it compiles" means "it is proved" in this setting.

**What Mathlib is.** Mathlib is the large community library of mathematics for
Lean: real numbers, analysis, algebra, topology, linear algebra, and much more,
with tens of thousands of theorems. This project uses Mathlib for the real
numbers `ℝ`, the plane `ℝ × ℝ`, `EuclideanSpace`, and the tactics `ring`,
`norm_num` and `rw`. Mathlib is pinned by version so that the proof keeps
compiling as the library evolves.

## 4. Where Lean is used beyond this example

- **Research mathematics.** Large formalisation projects have checked serious
  theorems, including the odd order theorem, parts of the sphere eversion
  theorem, and the Liquid Tensor Experiment. The goal is not to replace paper
  proofs but to certify that the details hold.
- **Software and hardware verification.** Lean is used to prove properties of
  programs and of circuits, for instance in verified compilers and smart
  contract work, where an unchecked bug costs money.
- **Cryptography.** Correctness of arithmetic implementations, of reduction
  steps and of protocol invariants can be proved rather than tested on samples.
- **AI and automated theorem proving.** Lean is the standard benchmark language
  for machine learning systems that search for proofs, because a proof is
  machine checkable: a model cannot bluff its way past the kernel.
- **Teaching.** A proof assistant gives students immediate, unfailingly honest
  feedback on each step, which is useful in courses on logic, discrete
  mathematics and algebra.

## License

MIT.
