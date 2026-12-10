/-
  The Pythagorean theorem, proved in Lean 4.

  The statement is a coordinate statement: take three points A, B, C of the
  real plane.  If the two sides meeting at A are perpendicular, that is, if
  the dot product of the vectors AB and AC is zero, then the squared length
  of BC equals the sum of the squared lengths of AB and AC.

  The proof is done in three named steps so that each line of Lean can be
  matched to a line of the plain English walkthrough in README.md.
-/

import Mathlib

namespace Pythagoras

/-- Squared distance between two points of the plane, written with
coordinates: `sqdist P Q = (Q.x - P.x)^2 + (Q.y - P.y)^2`. -/
def sqdist (P Q : ℝ × ℝ) : ℝ := (Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2

/-- Dot product of the vectors `AB` and `AC`. -/
def dot (A B C : ℝ × ℝ) : ℝ :=
  (B.1 - A.1) * (C.1 - A.1) + (B.2 - A.2) * (C.2 - A.2)

/-- Step 1, the only computation: expanding `|u - v|^2`, where `u = AB` and
`v = AC`, gives `|u|^2 + |v|^2 - 2 (u . v)`. -/
theorem sqdist_sub (A B C : ℝ × ℝ) :
    sqdist B C = sqdist A B + sqdist A C - 2 * dot A B C := by
  unfold sqdist dot
  ring

/-- Step 2: if the angle at `A` is right, the cross term `u . v` vanishes. -/
theorem sqdist_sub_of_dot_eq_zero (A B C : ℝ × ℝ) (h : dot A B C = 0) :
    sqdist B C = sqdist A B + sqdist A C - 2 * 0 := by
  rw [sqdist_sub, h]

/-- Step 3, the Pythagorean theorem in coordinate form. -/
theorem pythagoras (A B C : ℝ × ℝ) (h : dot A B C = 0) :
    sqdist B C = sqdist A B + sqdist A C := by
  rw [sqdist_sub_of_dot_eq_zero A B C h]
  ring

/-- The same theorem in the language of abstract Euclidean spaces: two
orthogonal vectors satisfy `|u - v|^2 = |u|^2 + |v|^2`, which is the
hypotenuse relation for the right triangle with legs `u` and `v`. -/
theorem pythagoras_inner (u v : EuclideanSpace ℝ (Fin 2))
    (h : inner ℝ u v = 0) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, h]
  ring

/-- Concrete check: the triangle with legs 3 and 4 has `3^2 + 4^2 = 25`. -/
example : sqdist ((0, 0) : ℝ × ℝ) ((3, 0) : ℝ × ℝ)
    + sqdist ((0, 0) : ℝ × ℝ) ((0, 4) : ℝ × ℝ) = 25 := by
  unfold sqdist
  norm_num

/-- Concrete check, hypotenuse computed directly, same result. -/
example : sqdist ((3, 0) : ℝ × ℝ) ((0, 4) : ℝ × ℝ) = 25 := by
  unfold sqdist
  norm_num

end Pythagoras

#print axioms Pythagoras.pythagoras
