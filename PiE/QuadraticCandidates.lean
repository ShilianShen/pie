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

-- Coefficients of P(X+3,Y+2), in the same monomial order as quadraticTerms.
private def translated (c : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![c 0 + 3*c 1 + 2*c 2 + 9*c 3 + 6*c 4 + 4*c 5,
    c 1 + 6*c 3 + 2*c 4, c 2 + 3*c 4 + 4*c 5, c 3, c 4, c 5]

private noncomputable def shiftedValue (k : Fin 6 → ℤ) : ℝ :=
  k 0 + ∑ j : Fin 5, (k j.succ : ℝ) * quadraticTerms (Real.pi - 3) (Real.exp 1 - 2) j

private def lowerBound (k : Fin 6 → ℤ) : ℚ :=
  k 0 + ∑ j : Fin 5, min ((k j.succ : ℚ) * shiftedTermsLo j) (k j.succ * shiftedTermsHi j)

private theorem lowerBound_le (k : Fin 6 → ℤ) : (lowerBound k : ℝ) ≤ shiftedValue k := by
  simp only [lowerBound, shiftedValue, Rat.cast_add, Rat.cast_sum, Rat.cast_min,
    Rat.cast_mul, Rat.cast_intCast]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  rcases le_total 0 (k j.succ : ℝ) with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (shiftedTerms_bounds j).1 h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (shiftedTerms_bounds j).2 h)

set_option maxRecDepth 16384 in
private theorem candidateSigns :
    heightFilteredResiduals1035.all (fun z =>
      let c := quadraticReconstruction.mulVec z
      decide (c = 0 ∨ 0 < lowerBound (translated c) ∨ 0 < lowerBound (-translated c))) = true := by
  decide +kernel

/-- Every integer polynomial of total degree at most two with nonconstant
coefficients of absolute value at most 1035 is nonzero at (π,e) unless it is zero. -/
theorem quadratic_relation_1035 (c : Fin 6 → ℤ)
    (hc : ∀ j : Fin 5, |c j.succ| ≤ 1035)
    (hz : (c 0 : ℝ) + ∑ j : Fin 5, (c j.succ : ℝ) * quadraticTerms Real.pi (Real.exp 1) j = 0) :
    c = 0 := by
  have hshift : shiftedValue (translated c) = 0 := by
    simp [shiftedValue, translated, quadraticTerms, Fin.sum_univ_succ] at hz ⊢
    linear_combination hz
  obtain ⟨z, hmem, rfl⟩ := mem_heightFilteredResiduals1035 c hc hz
  rcases of_decide_eq_true (List.all_eq_true.mp candidateSigns z hmem) with h | h | h
  · exact h
  · have hle := lowerBound_le (translated (quadraticReconstruction.mulVec z))
    rw [hshift] at hle
    exact False.elim (h.not_ge (by exact_mod_cast hle))
  · have hneg : shiftedValue (-(translated (quadraticReconstruction.mulVec z))) = 0 := by
      simpa [shiftedValue, Finset.sum_neg_distrib, add_comm] using congrArg Neg.neg hshift
    have hle := lowerBound_le (-translated (quadraticReconstruction.mulVec z))
    rw [hneg] at hle
    exact False.elim (h.not_ge (by exact_mod_cast hle))

end PiE
