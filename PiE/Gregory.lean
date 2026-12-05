import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import PiE.GregoryDenominator

namespace PiE

private noncomputable def gregoryKernel (K : ℕ) (t : ℝ) := t ^ (2 * K) / (1 + t ^ 2)

private theorem continuous_gregoryKernel (K : ℕ) : Continuous (gregoryKernel K) :=
  (continuous_id.pow _).div (continuous_const.add (continuous_id.pow _))
    (fun t => ne_of_gt (by positivity))

private theorem integral_gregoryKernel_add_succ (K : ℕ) :
    (∫ t : ℝ in 0..1, gregoryKernel K t) + (∫ t : ℝ in 0..1, gregoryKernel (K + 1) t) =
      1 / (2 * (K : ℝ) + 1) := by
  rw [← intervalIntegral.integral_add ((continuous_gregoryKernel K).intervalIntegrable 0 1)
    ((continuous_gregoryKernel (K + 1)).intervalIntegrable 0 1)]
  calc
    _ = ∫ t : ℝ in 0..1, t ^ (2 * K) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [gregoryKernel, Nat.mul_add, Nat.mul_one, pow_add]
      field_simp [show (1 + t ^ 2) ≠ 0 by positivity]
    _ = _ := by simp [integral_pow]

private theorem gregory_remainder (K : ℕ) :
    Real.pi - (gregorySum K : ℝ) =
      4 * (-1 : ℝ) ^ K * ∫ t : ℝ in 0..1, gregoryKernel K t := by
  induction K with
  | zero =>
    simp [gregorySum, gregoryKernel, Real.arctan_one]
    ring
  | succ K ih =>
    have hstep : (gregorySum (K + 1) : ℝ) = (gregorySum K : ℝ) +
        4 * (-1 : ℝ) ^ K / (2 * (K : ℝ) + 1) := by
      simp [gregorySum, Finset.sum_range_succ, mul_add, mul_div_assoc]
    rw [hstep, pow_succ]
    linear_combination ih + (4 * (-1 : ℝ) ^ K) * (integral_gregoryKernel_add_succ K)

/-- Lower bound on the actual error after K terms of the Gregory series for π. -/
theorem gregory_error_lower (K : ℕ) : 2 / (2 * (K : ℝ) + 1) ≤ |Real.pi - gregorySum K| := by
  have hmono : (∫ t : ℝ in 0..1, t ^ (2 * K) / 2) ≤ ∫ t : ℝ in 0..1, gregoryKernel K t := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (((continuous_id.pow _).div_const _).intervalIntegrable 0 1)
      ((continuous_gregoryKernel K).intervalIntegrable 0 1)
    intro t ht
    apply div_le_div_of_nonneg_left (pow_nonneg ht.1 _) (by positivity : 0 < 1 + t ^ 2)
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  rw [intervalIntegral.integral_div, integral_pow] at hmono
  simp at hmono
  rw [gregory_remainder, abs_mul, abs_mul, abs_pow]
  norm_num
  rw [div_eq_mul_inv]
  linarith [le_abs_self (∫ t : ℝ in 0..1, gregoryKernel K t)]

/-- Whenever the scaled truncation is an integer z, that particular z misses
n! π by more than n! / (n+1). This holds for every truncation length. -/
theorem gregory_scaled_error_of_integral {K n : ℕ} (hn : 2 ≤ n) {z : ℤ}
    (hz : (n.factorial : ℚ) * gregorySum K = z) :
    (n.factorial : ℝ) < (n + 1 : ℝ) * |n.factorial * Real.pi - z| := by
  have hKn : K < n := by
    by_cases hK : 2 ≤ K
    · exact gregorySum_index_lt_of_integral hK hz
    · omega
  have hratio : 1 / (n + 1 : ℝ) < 2 / (2 * (K : ℝ) + 1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    linarith [show (K : ℝ) < n by exact_mod_cast hKn]
  have h := (div_lt_iff₀ (by positivity)).mp (hratio.trans_le (gregory_error_lower K))
  have hz' : (n.factorial : ℝ) * (gregorySum K : ℝ) = z := by exact_mod_cast hz
  rw [← hz', ← mul_sub, abs_mul, Nat.abs_cast]
  have hscaled := mul_lt_mul_of_pos_left h (show (0 : ℝ) < n.factorial by positivity)
  linarith only [hscaled]

end PiE
