import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace PiE

/-- Worst possible rounding error for an integer approximation to q*x on [lo, hi],
when q is nonnegative. -/
def rowError (q a : ℤ) (lo hi : ℚ) : ℚ :=
  max (a - q * lo) (q * hi - a)

private theorem rowError_bound {q a : ℤ} {lo hi : ℚ} {x : ℝ}
    (hq : 0 ≤ q) (hl : (lo : ℝ) ≤ x) (hu : x ≤ (hi : ℝ)) :
    |(a : ℝ) - q * x| ≤ (rowError q a lo hi : ℝ) := by
  have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  simp only [rowError, Rat.cast_max, Rat.cast_sub, Rat.cast_intCast, Rat.cast_mul]
  rw [abs_le]
  constructor
  · have := le_max_right ((a : ℝ) - q * lo) ((q : ℝ) * hi - a)
    linarith [mul_le_mul_of_nonneg_left hu hq']
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hl hq') _).trans (le_max_left _ _)

/-- For any one row, the error budget bounds its integer dot product with a relation. -/
theorem relation_row_abs_lt {n : ℕ}
    (x : Fin n → ℝ) (lo hi : Fin n → ℚ) (H K : ℤ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin (n+1))
    (hbox : ∀ j, (lo j : ℝ) ≤ x j ∧ x j ≤ (hi j : ℝ)) (hq : 0 ≤ A i 0)
    (hbudget : (∑ j : Fin n, rowError (A i 0) (A i j.succ) (lo j) (hi j)) * H < K)
    (c : Fin (n+1) → ℤ) (hc : ∀ j : Fin n, |c j.succ| ≤ H)
    (hrel : (c 0 : ℝ) + ∑ j : Fin n, (c j.succ : ℝ) * x j = 0) :
    |A.mulVec c i| < K := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  suffices h : |((A i 0 : ℝ) * c 0 + ∑ j : Fin n, (A i j.succ : ℝ) * c j.succ)| < K by
    exact_mod_cast h
  have heq : (A i 0 : ℝ) * c 0 + ∑ j : Fin n, (A i j.succ : ℝ) * c j.succ =
      ∑ j : Fin n, ((A i j.succ : ℝ) - A i 0 * x j) * c j.succ := by
    have hz := congrArg ((A i 0 : ℝ) * ·) hrel
    simp only [mul_add, Finset.mul_sum, mul_zero] at hz
    simp only [sub_mul, Finset.sum_sub_distrib]
    simp_rw [mul_comm (c _ : ℝ) (x _), ← mul_assoc] at hz
    linarith only [hz]
  rw [heq]
  calc
    _ ≤ ∑ j : Fin n, |((A i j.succ : ℝ) - A i 0 * x j) * c j.succ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, (rowError (A i 0) (A i j.succ) (lo j) (hi j) : ℝ) * H := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have he := rowError_bound (a := A i j.succ) hq (hbox j).1 (hbox j).2
      exact mul_le_mul he (by exact_mod_cast hc j) (abs_nonneg _) ((abs_nonneg _).trans he)
    _ < K := by
      rw [← Finset.sum_mul]
      exact_mod_cast hbudget

/-- Independent integer rows close to multiples of (1,x) exclude affine integer
relations with bounded nonconstant coefficients. The constant term is unrestricted. -/
theorem affine_relation_eq_zero_of_certificate {n : ℕ}
    (x : Fin n → ℝ) (lo hi : Fin n → ℚ) (H : ℤ)
    (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hBA : B * A = 1)
    (hbox : ∀ j, (lo j : ℝ) ≤ x j ∧ x j ≤ (hi j : ℝ))
    (hq : ∀ i, 0 ≤ A i 0)
    (hbudget : ∀ i, (∑ j : Fin n, rowError (A i 0) (A i j.succ) (lo j) (hi j)) * H < 1)
    (c : Fin (n+1) → ℤ) (hc : ∀ j : Fin n, |c j.succ| ≤ H)
    (hrel : (c 0 : ℝ) + ∑ j : Fin n, (c j.succ : ℝ) * x j = 0) :
    c = 0 := by
  have hzero : A.mulVec c = 0 := by
    funext i
    apply Int.abs_lt_one_iff.mp
    exact relation_row_abs_lt x lo hi H 1 A i hbox (hq i) (hbudget i) c hc hrel
  have hb := congrArg B.mulVec hzero
  simpa only [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_zero] using hb

end PiE
