import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import PiE.Quadratic

namespace PiE

noncomputable def pair : Fin 2 → ℝ := ![Real.pi, Real.exp 1]

/-- The assertion that π and e are algebraically independent over ℚ. -/
def Independent : Prop := AlgebraicIndependent ℚ pair

/-- The polynomial criterion for the conjecture. -/
theorem independent_iff :
    Independent ↔ ∀ p : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.aeval pair p = 0 → p = 0 :=
  algebraicIndependent_iff

end PiE
