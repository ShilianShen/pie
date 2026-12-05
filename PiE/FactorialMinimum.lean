import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

namespace PiE

private def atanSum (x : ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * (x ^ (2*j+1) / (2*j+1 : ℕ))

private theorem atan_bounds (x : ℚ) (hx : 0 ≤ x) (hx' : x < 1) (k : ℕ) :
    (atanSum x (2*k) : ℝ) ≤ Real.arctan x ∧ Real.arctan x ≤ (atanSum x (2*k+1) : ℝ) := by
  have hx0 : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hx1 : (x : ℝ) < 1 := by exact_mod_cast hx'
  let f (j : ℕ) := (x : ℝ) ^ (2*j+1) / ((2*j+1 : ℕ) : ℝ)
  have ha : Antitone f := by
    intro i j hij
    dsimp only [f]
    calc
      _ ≤ (x : ℝ) ^ (2*i+1) / ((2*j+1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx0 hx1.le (by omega)) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by positivity)
        (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega))
  have hs := (Real.hasSum_arctan (x := (x : ℝ)) (by rwa [Real.norm_eq_abs, abs_of_nonneg hx0])).tendsto_sum_nat
  simp only [mul_div_assoc] at hs
  simpa only [atanSum, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_div, Rat.cast_natCast, f] using
    And.intro (Antitone.alternating_series_le_tendsto (f := f) hs ha k)
      (Antitone.tendsto_le_alternating_series (f := f) hs ha k)

private def piLo : ℚ :=
  314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745028410 / 10^164
private def radius : ℚ := 1 / 10^164

set_option maxRecDepth 4096 in
private theorem pi_interval : (piLo : ℝ) ≤ Real.pi ∧ Real.pi ≤ ((piLo + radius : ℚ) : ℝ) := by
  have h5 := atan_bounds (1/5) (by norm_num) (by norm_num) 59
  have h239 := atan_bounds (1/239) (by norm_num) (by norm_num) 18
  have hlo : piLo ≤ 16 * atanSum (1/5) (2*59) - 4 * atanSum (1/239) (2*18+1) := by decide +kernel
  have hhi : 16 * atanSum (1/5) (2*59+1) - 4 * atanSum (1/239) (2*18) ≤ piLo + radius := by decide +kernel
  have hlo' := (Rat.cast_le (K := ℝ)).mpr hlo
  have hhi' := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hlo' hhi' h5 h239 ⊢
  simp only [one_div] at h5 h239
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  exact ⟨by linarith only [hlo', h5.1, h239.2, hm], by linarith only [hhi', h5.2, h239.1, hm]⟩

/-- Scaled distance from n! π to its nearest integer. -/
noncomputable def factorialPiScore (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * |n.factorial * Real.pi - round ((n.factorial : ℝ) * Real.pi)|

private def centerScore (n : ℕ) : ℚ :=
  let t := n.factorial * piLo
  (n + 1 : ℚ) * |t - round t|

private def scoreRadius (n : ℕ) : ℚ := (n + 1 : ℚ) * n.factorial * radius

private theorem score_enclosed (n : ℕ) :
    ((centerScore n - scoreRadius n : ℚ) : ℝ) ≤ factorialPiScore n ∧
      factorialPiScore n ≤ ((centerScore n + scoreRadius n : ℚ) : ℝ) := by
  have hdist (u v : ℝ) : |u - round u| ≤ |u-v| + |v-round v| :=
    (round_le u (round v)).trans (abs_sub_le u v (round v : ℝ))
  let u := (n.factorial : ℝ) * Real.pi
  let v := ((n.factorial * piLo : ℚ) : ℝ)
  have huv : |u-v| ≤ (n.factorial : ℝ) * radius := by
    dsimp [u, v]
    push_cast
    rw [← mul_sub, abs_mul, Nat.abs_cast, abs_of_nonneg (sub_nonneg.mpr pi_interval.1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := pi_interval.2
    push_cast at h
    linarith
  have h₁ := hdist u v
  have h₂ := hdist v u
  rw [abs_sub_comm v u] at h₂
  have hw : 0 ≤ (n + 1 : ℝ) := by positivity
  have scale := And.intro
    (mul_le_mul_of_nonneg_left (show |v-round v| - n.factorial * (radius : ℝ) ≤ |u-round u| by linarith) hw)
    (mul_le_mul_of_nonneg_left (show |u-round u| ≤ |v-round v| + n.factorial * (radius : ℝ) by linarith) hw)
  dsimp only [u, v] at scale
  simp only [Rat.round_cast] at scale
  simp only [Rat.cast_mul, Rat.cast_natCast, mul_add, mul_sub, ← mul_assoc] at scale
  simpa only [factorialPiScore, centerScore, scoreRadius, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_intCast, Rat.cast_abs, Rat.cast_one] using scale

-- The two best scores have narrow certificates. All other indices clear 0.24.
private def scoreBand (n : ℕ) : ℚ × ℚ :=
  if n = 5 then (53289/1000000, 53290/1000000)
  else if n = 8 then (142134/1000000, 142135/1000000)
  else (24/100, 51)

set_option maxRecDepth 4096 in
private theorem finite_certificate : ∀ i : Fin 99,
    let n := i.val + 2
    (scoreBand n).1 < centerScore n - scoreRadius n ∧
      centerScore n + scoreRadius n < (scoreBand n).2 := by decide +kernel

/-- The strict ordering on 2 ≤ n ≤ 100 includes rational enclosures for
the two smallest scores and a uniform lower bound for all other indices. -/
theorem factorial_pi_minimum_100 :
    53289/1000000 < factorialPiScore 5 ∧ factorialPiScore 5 < 53290/1000000 ∧
    142134/1000000 < factorialPiScore 8 ∧ factorialPiScore 8 < 142135/1000000 ∧
    ∀ n, 2 ≤ n → n ≤ 100 → n ≠ 5 → n ≠ 8 → 24/100 < factorialPiScore n := by
  have h n (hl : 2 ≤ n) (hu : n ≤ 100) :
      ((scoreBand n).1 : ℝ) < factorialPiScore n ∧ factorialPiScore n < ((scoreBand n).2 : ℝ) := by
    have hc := finite_certificate ⟨n-2, by omega⟩
    dsimp only at hc
    rw [Nat.sub_add_cancel hl] at hc
    exact ⟨((Rat.cast_lt (K := ℝ)).mpr hc.1).trans_le (score_enclosed n).1,
      (score_enclosed n).2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr hc.2)⟩
  have h5 := h 5 (by decide) (by decide)
  have h8 := h 8 (by decide) (by decide)
  norm_num [scoreBand] at h5 h8 ⊢
  refine ⟨h5.1, h5.2, h8.1, h8.2, ?_⟩
  intro n hl hu h5' h8'
  have hother := (h n hl hu).1
  norm_num [scoreBand, h5', h8'] at hother
  exact hother

end PiE
