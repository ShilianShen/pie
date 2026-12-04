import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Localization
import PiE.QuadraticCandidates

namespace PiE

noncomputable def pair : Fin 2 → ℝ := ![Real.pi, Real.exp 1]

/-- The assertion that π and e are algebraically independent over ℚ. -/
def Independent : Prop := AlgebraicIndependent ℚ pair

/-- The polynomial criterion for the conjecture. -/
theorem independent_iff :
    Independent ↔ ∀ p : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.aeval pair p = 0 → p = 0 :=
  algebraicIndependent_iff

/-- Clearing the rational coefficients' denominators reduces the conjecture to
vanishing of integer polynomials at the same real pair. -/
theorem independent_iff_integer :
    Independent ↔ ∀ p : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.aeval pair p = 0 → p = 0 := by
  constructor
  · intro h
    exact algebraicIndependent_iff.mp
      (AlgebraicIndependent.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ) h)
  · intro h
    let := MvPolynomial.algebraMvPolynomial (σ := Fin 2) (R := ℤ) (S := ℚ)
    apply IsLocalization.injective_of_map_algebraMap_zero (MvPolynomial (Fin 2) ℚ)
      (M := (nonZeroDivisors ℤ).map (MvPolynomial.C (σ := Fin 2)))
      (MvPolynomial.aeval (R := ℚ) pair).toRingHom
    intro p hp
    have hz : MvPolynomial.aeval pair p = 0 := by
      simpa only [MvPolynomial.algebraMap_def, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
        ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ] using hp
    rw [h p hz, map_zero]

/-- A nonzero affine integer relation forces any three sufficiently accurate
simultaneous approximations to lie in its kernel. Each row is (q, p, r). -/
theorem det_eq_zero_of_affine_relation {x y ε : ℝ}
    (A : Matrix (Fin 3) (Fin 3) ℤ) (c : Fin 3 → ℤ) (hc : c ≠ 0)
    (hrel : (c 0 : ℝ) + c 1 * x + c 2 * y = 0)
    (hx : ∀ i, |(A i 1 : ℝ) - A i 0 * x| ≤ ε)
    (hy : ∀ i, |(A i 2 : ℝ) - A i 0 * y| ≤ ε)
    (hbudget : ε * (|(c 1 : ℝ)| + |(c 2 : ℝ)|) < 1) : A.det = 0 := by
  by_contra hdet
  apply hc
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  funext i
  change A.mulVec c i = 0
  apply Int.abs_lt_one_iff.mp
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  suffices h : |(A i 0 : ℝ) * c 0 + A i 1 * c 1 + A i 2 * c 2| < 1 by
    exact_mod_cast h
  have heq : (A i 0 : ℝ) * c 0 + A i 1 * c 1 + A i 2 * c 2 =
      ((A i 1 : ℝ) - A i 0 * x) * c 1 + ((A i 2 : ℝ) - A i 0 * y) * c 2 := by
    linear_combination (A i 0 : ℝ) * hrel
  rw [heq]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ ε * |(c 1 : ℝ)| + ε * |(c 2 : ℝ)| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hy i) (abs_nonneg _))
    _ < 1 := by simpa only [mul_add] using hbudget

end PiE
