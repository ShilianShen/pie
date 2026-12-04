import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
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

end PiE
