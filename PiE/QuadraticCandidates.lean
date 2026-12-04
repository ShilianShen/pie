import PiE.Quadratic

namespace PiE

private def smallDigits : List ℤ := [-1, 0, 1]

private def residualBox : List (Fin 6 → ℤ) := do
  let a ← smallDigits
  let b ← smallDigits
  let c ← smallDigits
  let d ← smallDigits
  let e ← [-2, -1, 0, 1, 2]
  let f ← smallDigits
  return ![a, b, c, d, e, f]

private theorem mem_residualBox (z : Fin 6 → ℤ)
    (hz : ∀ i, |z i| < (if i = 4 then 3 else 2)) : z ∈ residualBox := by
  have small (i : Fin 6) (hi : i ≠ 4) : z i ∈ smallDigits := by
    have h := abs_lt.mp (by simpa [hi] using hz i : |z i| < 2)
    simp only [smallDigits, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have large : z 4 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
    have h := abs_lt.mp (by simpa using hz 4 : |z 4| < 3)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  simp only [residualBox, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_singleton]
  refine ⟨z 0, small 0 (by decide), z 1, small 1 (by decide), z 2, small 2 (by decide),
    z 3, small 3 (by decide), z 4, large, z 5, small 5 (by decide), ?_⟩
  funext i
  fin_cases i <;> rfl

/-- Residual vectors in the certificate box whose reconstructed nonconstant coefficients
all have absolute value at most 1035. -/
def heightFilteredResiduals1035 : List (Fin 6 → ℤ) :=
  residualBox.filter fun z => decide (∀ j : Fin 5, |quadraticReconstruction.mulVec z j.succ| ≤ 1035)

/-- Every actual relation of the given height has a representative in the filtered list. -/
theorem mem_heightFilteredResiduals1035 (c : Fin 6 → ℤ)
    (hc : ∀ j : Fin 5, |c j.succ| ≤ 1035)
    (hz : (c 0 : ℝ) + ∑ j : Fin 5, (c j.succ : ℝ) * quadraticTerms Real.pi (Real.exp 1) j = 0) :
    ∃ z ∈ heightFilteredResiduals1035, c = quadraticReconstruction.mulVec z := by
  obtain ⟨z, rfl, hb⟩ := quadratic_candidates_1035 c hc hz
  exact ⟨z, List.mem_filter.mpr ⟨mem_residualBox z hb, decide_eq_true hc⟩, rfl⟩

set_option maxRecDepth 16384 in
/-- The filtered list contains the zero vector and thirteen sign pairs. -/
theorem length_heightFilteredResiduals1035 : heightFilteredResiduals1035.length = 27 := by
  decide +kernel

end PiE
