import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Localization
import PiE.QuadraticCandidates
import PiE.Gregory
import PiE.FactorialMinimum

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

/-- Integer numerator obtained by truncating the series for e after 1/n!. -/
def expFactorialNumerator (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.factorial / k.factorial

/-- For denominator n!, the signed error is positive and tends to zero with n. -/
theorem exp_factorial_error (n : ℕ) :
    0 < (n.factorial : ℝ) * Real.exp 1 - expFactorialNumerator n ∧
      (n.factorial : ℝ) * Real.exp 1 - expFactorialNumerator n ≤
        (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2 := by
  let S := ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / k.factorial
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hnum : (expFactorialNumerator n : ℝ) = n.factorial * S := by
    simp only [expFactorialNumerator, Nat.cast_sum, S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_div_charZero (Nat.factorial_dvd_factorial (Finset.mem_range_succ_iff.mp hk))]
    simp [div_eq_mul_inv]
  have hnext : S + 1 / ((n + 1).factorial : ℝ) ≤ Real.exp 1 := by
    simpa only [S, Finset.sum_range_succ (n := n + 1), one_pow] using
      Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) (n + 1 + 1)
  have hupper := Real.exp_bound' (x := 1) (by norm_num) le_rfl (Nat.succ_pos n)
  simp only [one_pow, one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hupper
  change Real.exp 1 ≤ S + _ at hupper
  rw [hnum, ← mul_sub]
  constructor
  · apply mul_pos hfac
    have : (0 : ℝ) < 1 / (n + 1).factorial := by positivity
    linarith
  · calc
      _ ≤ (n.factorial : ℝ) * (((n + 1 : ℝ) + 1) /
            (((n + 1 : ℝ) * n.factorial) * (n + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hupper]) hfac.le
      _ = _ := by field_simp; ring

/-- The last summand contributes 1 when passing to the next factorial denominator. -/
theorem expFactorialNumerator_succ (n : ℕ) :
    expFactorialNumerator (n + 1) = (n + 1) * expFactorialNumerator n + 1 := by
  unfold expFactorialNumerator
  rw [Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos _), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.factorial_succ, Nat.mul_div_assoc _
    (Nat.factorial_dvd_factorial (Finset.mem_range_succ_iff.mp hk))]

/-- Three consecutive rows (k!, p k, expFactorialNumerator k), starting at n. -/
def factorialApproxMatrix (p : ℕ → ℤ) (n : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i =>
    let k := n + i.val
    ![(k.factorial : ℤ), p k, (expFactorialNumerator k : ℤ)]

/-- The determinant compares two successive integer differences in the middle column. -/
theorem det_factorialApproxMatrix (p : ℕ → ℤ) (n : ℕ) :
    (factorialApproxMatrix p n).det = (n.factorial : ℤ) *
      ((p (n + 1) - (n + 1 : ℤ) * p n) - (p (n + 2) - (n + 2 : ℤ) * p (n + 1))) := by
  rw [Matrix.det_fin_three]
  simp [factorialApproxMatrix, Nat.factorial_succ, expFactorialNumerator_succ]
  ring

/-- Nearest integer to n! x, with half-integers rounded upwards. -/
noncomputable def factorialRound (x : ℝ) (n : ℕ) : ℤ := round (n.factorial * x)

/-- A constant difference from N onwards determines x - d e as an explicit rational. -/
theorem sub_mul_exp_eq_rat_of_constant_diff (x : ℝ) (N : ℕ) (d : ℤ)
    (hd : ∀ n ≥ N, factorialRound x (n + 1) - (n + 1 : ℤ) * factorialRound x n = d) :
    x - d * Real.exp 1 =
      (((factorialRound x N - d * (expFactorialNumerator N : ℤ) : ℤ) : ℚ) / N.factorial : ℚ) := by
  let a : ℚ := ((factorialRound x N - d * (expFactorialNumerator N : ℤ) : ℤ) : ℚ) / N.factorial
  change x - d * Real.exp 1 = (a : ℝ)
  have htail (n : ℕ) (hn : N ≤ n) :
      (factorialRound x n : ℝ) - d * expFactorialNumerator n = n.factorial * (a : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [a]; push_cast; field_simp
    | succ n hn ih =>
      have hstep : (factorialRound x (n + 1) : ℝ) - (n + 1 : ℝ) * factorialRound x n = d := by
        exact_mod_cast hd n hn
      rw [expFactorialNumerator_succ, Nat.factorial_succ]
      push_cast
      linear_combination hstep + ((n : ℝ) + 1) * ih
  by_contra hne
  let δ := x - d * Real.exp 1 - (a : ℝ)
  have hδ : 0 < |δ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 / 2 + |(d : ℝ)| * 2) / |δ|)
  let n := max m N
  have hmn : m ≤ n.factorial := (Nat.le_max_left m N).trans n.self_le_factorial
  have hlarge := (div_lt_iff₀ hδ).mp (hm.trans_le (show (m : ℝ) ≤ n.factorial by exact_mod_cast hmn))
  have he := exp_factorial_error n
  have herr : |(n.factorial : ℝ) * Real.exp 1 - expFactorialNumerator n| ≤ 2 := by
    rw [abs_of_pos he.1]
    apply he.2.trans
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hid : (n.factorial : ℝ) * δ =
      (n.factorial * x - factorialRound x n) -
        d * (n.factorial * Real.exp 1 - expFactorialNumerator n) := by
    dsimp only [δ]
    linear_combination htail n (Nat.le_max_right m N)
  apply hlarge.not_ge
  calc
    (n.factorial : ℝ) * |δ| = |(n.factorial : ℝ) * δ| := by rw [abs_mul, Nat.abs_cast]
    _ ≤ 1 / 2 + |(d : ℝ)| * 2 := by
      rw [hid, sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul]
      exact add_le_add (abs_sub_round _) (mul_le_mul_of_nonneg_left herr (abs_nonneg _))

private theorem factorialRound_eq_of_sub_mul_exp_eq_rat (x : ℝ) (d : ℤ) (q : ℚ)
    (hx : x - d * Real.exp 1 = (q : ℝ)) (k : ℕ) (hk : max q.den (2 * d.natAbs) ≤ k) :
    (factorialRound x k : ℝ) = k.factorial * (q : ℝ) + d * expFactorialNumerator k := by
  have hdiv := Nat.dvd_factorial q.pos ((le_max_left _ _).trans hk)
  let z : ℤ := ((k.factorial / q.den : ℕ) : ℤ) * q.num + d * expFactorialNumerator k
  have hz : (z : ℝ) = k.factorial * (q : ℝ) + d * expFactorialNumerator k := by
    simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Nat.cast_div_charZero hdiv, Rat.cast_def]
    ring
  have hd : 2 * |(d : ℝ)| ≤ k := by
    have hnat := (le_max_right q.den (2 * d.natAbs)).trans hk
    simpa [Nat.cast_natAbs] using (show ((2 * d.natAbs : ℕ) : ℝ) ≤ k by exact_mod_cast hnat)
  have he := exp_factorial_error k
  have hclose : |(k.factorial : ℝ) * x - z| < 1 / 2 := by
    have herr : (k.factorial : ℝ) * x - z =
        d * (k.factorial * Real.exp 1 - expFactorialNumerator k) := by
      rw [hz]
      linear_combination (k.factorial : ℝ) * hx
    rw [herr, abs_mul, abs_of_pos he.1]
    apply (mul_le_mul_of_nonneg_left he.2 (abs_nonneg (d : ℝ))).trans_lt
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ (k + 2 : ℝ) by positivity)]
  have hp : factorialRound x k = z := by
    apply round_eq_iff.mpr
    obtain ⟨hl, hu⟩ := abs_lt.mp hclose
    constructor <;> linarith
  rw [hp, hz]

/-- Clearing the rational denominator and rounding the exponential tail gives
the constant difference d for every n ≥ max(q.den, 2|d|). -/
theorem constant_diff_of_sub_mul_exp_eq_rat (x : ℝ) (d : ℤ) (q : ℚ)
    (hx : x - d * Real.exp 1 = (q : ℝ)) (n : ℕ) (hn : max q.den (2 * d.natAbs) ≤ n) :
    factorialRound x (n + 1) - (n + 1 : ℤ) * factorialRound x n = d := by
  have hround := factorialRound_eq_of_sub_mul_exp_eq_rat x d q hx
  suffices h : (factorialRound x (n + 1) : ℝ) - (n + 1 : ℝ) * factorialRound x n = d by
    exact_mod_cast h
  rw [hround (n + 1) (hn.trans (Nat.le_succ n)), hround n hn, Nat.factorial_succ,
    expFactorialNumerator_succ]
  push_cast
  ring

/-- Eventual constancy with value d characterizes x ∈ ℚ + d e. -/
theorem eventually_constant_diff_iff (x : ℝ) (d : ℤ) :
    (∃ N : ℕ, ∀ n ≥ N, factorialRound x (n + 1) - (n + 1 : ℤ) * factorialRound x n = d) ↔
      ∃ q : ℚ, x - d * Real.exp 1 = (q : ℝ) := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨_, sub_mul_exp_eq_rat_of_constant_diff x N d hN⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, constant_diff_of_sub_mul_exp_eq_rat x d q hq⟩

/-- A mixed affine integer relation at (x,e) exists exactly when the rounded
factorial differences for some positive integer multiple of x stabilize at a nonzero integer. -/
theorem mixed_affine_relation_iff_scaled_constant_diff (x : ℝ) :
    (∃ a b c : ℤ, b ≠ 0 ∧ c ≠ 0 ∧ (a : ℝ) + b * x + c * Real.exp 1 = 0) ↔
      ∃ m d : ℤ, 0 < m ∧ d ≠ 0 ∧ ∃ N : ℕ, ∀ n ≥ N,
        factorialRound (m * x) (n + 1) - (n + 1 : ℤ) * factorialRound (m * x) n = d := by
  simp_rw [eventually_constant_diff_iff]
  constructor
  · rintro ⟨a, b, c, hb, hc, hrel⟩
    rcases lt_or_gt_of_ne hb with hb | hb
    · refine ⟨-b, c, neg_pos.mpr hb, hc, (a : ℚ), ?_⟩
      push_cast
      linear_combination -hrel
    · refine ⟨b, -c, hb, neg_ne_zero.mpr hc, (-a : ℚ), ?_⟩
      push_cast
      linear_combination hrel
  · rintro ⟨m, d, hm, hd, q, hq⟩
    have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
    refine ⟨-q.num, (q.den : ℤ) * m, -((q.den : ℤ) * d),
      mul_ne_zero hden hm.ne', neg_ne_zero.mpr (mul_ne_zero hden hd), ?_⟩
    rw [Rat.cast_def] at hq
    have h := (eq_div_iff (show (q.den : ℝ) ≠ 0 by exact_mod_cast q.den_nz)).mp hq
    push_cast
    linear_combination h

/-- A rational relation with m x and d e bounds the distance from n! x to the
nearest integer from below once n clears the denominator and the rounding threshold. -/
theorem factorialRound_error_lower_of_relation (x : ℝ) (m d : ℤ) (hm : 0 < m) (q : ℚ)
    (hx : m * x - d * Real.exp 1 = (q : ℝ)) (n : ℕ) (hn : max q.den (2 * d.natAbs) ≤ n) :
    |(d : ℝ)| / (m * (n + 1 : ℝ)) ≤ |(n.factorial : ℝ) * x - factorialRound x n| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have htail : 1 ≤ (n + 1 : ℝ) * (n.factorial * Real.exp 1 - expFactorialNumerator n) := by
    have he := (exp_factorial_error (n + 1)).1
    rw [Nat.factorial_succ, expFactorialNumerator_succ] at he
    push_cast at he
    linarith only [he]
  have hscaled : (n.factorial : ℝ) * (m * x) - factorialRound (m * x) n =
      d * (n.factorial * Real.exp 1 - expFactorialNumerator n) := by
    rw [factorialRound_eq_of_sub_mul_exp_eq_rat _ d q hx n hn]
    linear_combination (n.factorial : ℝ) * hx
  have hnear : |(d : ℝ)| * (n.factorial * Real.exp 1 - expFactorialNumerator n) ≤
      (m : ℝ) * |(n.factorial : ℝ) * x - factorialRound x n| := by
    calc
      _ = |(n.factorial : ℝ) * (m * x) - factorialRound (m * x) n| := by
        rw [hscaled, abs_mul, abs_of_pos (exp_factorial_error n).1]
      _ ≤ |(n.factorial : ℝ) * (m * x) - ((m * factorialRound x n : ℤ) : ℝ)| :=
        round_le _ _
      _ = _ := by
        rw [Int.cast_mul, mul_left_comm (n.factorial : ℝ), ← mul_sub, abs_mul, abs_of_pos hm']
  apply (div_le_iff₀ (mul_pos hm' (by positivity))).2
  nlinarith only [mul_le_mul_of_nonneg_left htail (abs_nonneg (d : ℝ)),
    mul_le_mul_of_nonneg_right hnear (show 0 ≤ (n + 1 : ℝ) by positivity)]

/-- For the columns 1,Y at the two centers 1,e, no nonzero integer
multiplier turns the evaluation determinant into an integer. -/
theorem exp_center_minor_no_integer_multiple (D z : ℤ) (hD : D ≠ 0) :
    (D : ℝ) * (!![(1 : ℝ), 1; 1, Real.exp 1]).det ≠ z := by
  intro h
  simp only [Matrix.det_fin_two_of, one_mul, mul_one] at h
  let q : ℚ := (z : ℚ) / D + 1
  have he : Real.exp 1 = (q : ℝ) := by
    dsimp [q]
    push_cast
    apply sub_eq_iff_eq_add.mp
    apply (eq_div_iff (show (D : ℝ) ≠ 0 by exact_mod_cast hD)).2
    simpa only [mul_comm] using h
  -- At x = 0 every factorial difference vanishes. Rational e would force it to be 1.
  obtain ⟨N, hN⟩ := (eventually_constant_diff_iff 0 1).2 ⟨-q, by simp [he]⟩
  simpa [factorialRound] using hN N le_rfl

/-- A selected interpolation minor with one multiplicative base replaced by an
indeterminate. The other factors in each entry are contained in its coefficient. -/
noncomputable def interpolationMinor {R : Type*} [CommRing R] {M : ℕ}
    (J h : Fin M → ℕ) (c : Matrix (Fin M) (Fin M) R) : Polynomial R :=
  (Matrix.of fun i j => Polynomial.monomial (J i * h j) (c i j)).det

theorem interpolationMinor_natDegree_le {R : Type*} [CommRing R] {M K : ℕ}
    (J h : Fin M → ℕ) (c : Matrix (Fin M) (Fin M) R) (hJ : ∀ i, J i < K) :
    (interpolationMinor J h c).natDegree ≤ (K - 1) * ∑ j, h j := by
  unfold interpolationMinor
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simp only [hs, Units.neg_smul, one_smul, Polynomial.natDegree_neg, Matrix.of_apply]
  all_goals
    apply (Polynomial.natDegree_prod_le _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans
      (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hJ (σ j))))

/-- Clearing all rational coefficients of the minor preserves its degree bound. -/
theorem interpolationMinor_clear_denominators {M K : ℕ} (J h : Fin M → ℕ)
    (c : Matrix (Fin M) (Fin M) ℚ) (hJ : ∀ i, J i < K) :
    ∃ (D : ℤ) (P : Polynomial ℤ), D ≠ 0 ∧
      P.map (algebraMap ℤ ℚ) = D • interpolationMinor J h c ∧
      P.natDegree ≤ (K - 1) * ∑ j, h j := by
  let p := interpolationMinor J h c
  obtain ⟨D, hD, heq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨D, _, nonZeroDivisors.ne_zero hD, heq, ?_⟩
  rw [← Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), heq]
  exact (Polynomial.natDegree_smul_le D p).trans (interpolationMinor_natDegree_le J h c hJ)

end PiE
