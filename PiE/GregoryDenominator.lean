import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic

namespace PiE

/-- The first K terms of Gregory's series for π. -/
def gregorySum (K : ℕ) : ℚ :=
  4 * ∑ j ∈ Finset.range K, (-1 : ℚ) ^ j / ((2 * j + 1 : ℕ) : ℚ)

/-- A prime strictly between K and 2K survives reduction of the truncated
sum, so the factorial denominator must have index greater than K. -/
theorem gregorySum_index_lt_of_integral {K n : ℕ} (hK : 2 ≤ K) {z : ℤ}
    (hz : (n.factorial : ℚ) * gregorySum K = z) : K < n := by
  obtain ⟨p, hp, hKp, hpK⟩ := Nat.exists_prime_lt_and_le_two_mul K (by omega)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
  have hip : 2 * i + 1 = p := by omega
  have hiK : i ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  let f (j : ℕ) : ℚ := (-1 : ℚ) ^ j / ((2 * j + 1 : ℕ) : ℚ)
  have hsign (j : ℕ) : padicNorm p ((-1 : ℚ) ^ j) = 1 := by
    rcases neg_one_pow_eq_or ℚ j with h | h <;> simp only [h, padicNorm.neg, padicNorm.one]
  have hspecial : padicNorm p (f i) = p := by
    simp only [f, hip, padicNorm.div, hsign, padicNorm.padicNorm_p_of_prime, one_div, inv_inv]
  have hrest : padicNorm p (∑ j ∈ (Finset.range K).erase i, f j) ≤ 1 := by
    apply padicNorm.sum_le' _ (by norm_num)
    intro j hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    have hjK := Finset.mem_range.mp hj
    have hnd : ¬ p ∣ 2 * j + 1 := by
      intro hd
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega : 2 * j + 1 ≠ 0) hd (by omega)
      omega
    simp only [f, padicNorm.div, hsign, (padicNorm.nat_eq_one_iff _).mpr hnd, div_one, le_rfl]
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hsum : padicNorm p (∑ j ∈ Finset.range K, f j) = p := by
    rw [← Finset.add_sum_erase _ f hiK, padicNorm.add_eq_max_of_ne, hspecial, max_eq_left]
    · exact hrest.trans hp1.le
    · rw [hspecial]
      exact (hrest.trans_lt hp1).ne'
  have h2 : ¬ p ∣ 2 := fun h => (by omega : 2 < p).not_ge (Nat.le_of_dvd (by decide) h)
  have h4 : padicNorm p 4 = 1 := by
    apply (padicNorm.nat_eq_one_iff 4).mpr
    change ¬p ∣ 2 * 2
    exact fun h => (hp.dvd_mul.mp h).elim h2 h2
  by_contra! hn
  have hfac : padicNorm p (n.factorial : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).mpr (fun h => (hp.dvd_factorial.mp h).not_gt (by omega))
  have hint := padicNorm.of_int (p := p) z
  rw [← hz, padicNorm.mul, hfac, one_mul] at hint
  change padicNorm p (4 * ∑ j ∈ Finset.range K, f j) ≤ 1 at hint
  rw [padicNorm.mul, h4, hsum, one_mul] at hint
  exact hp1.not_ge hint

end PiE
