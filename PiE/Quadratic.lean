import PiE.IntegerCertificate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace PiE

/-- The five nonconstant monomials of total degree at most two. -/
def quadraticTerms {R : Type*} [Semiring R] (x y : R) : Fin 5 → R :=
  ![x, y, x*x, x*y, y*y]

private def piLo : ℚ := 314159265358979323846 / 10^20
private def piHi : ℚ := 314159265358979323847 / 10^20
private def expLo : ℚ := 363916618873 / 133877442384 - 1 / 10^20
private def expHi : ℚ := 363916618873 / 133877442384 + 1 / 10^20

private theorem terms_mono {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ≤ x) (hy : b ≤ y) (j : Fin 5) :
    quadraticTerms a b j ≤ quadraticTerms x y j := by
  fin_cases j <;> simp [quadraticTerms] <;> first
    | assumption
    | exact mul_le_mul hx hx ha (ha.trans hx)
    | exact mul_le_mul hx hy hb (ha.trans hx)
    | exact mul_le_mul hy hy hb (hb.trans hy)

private theorem cast_terms (a b : ℚ) (j : Fin 5) :
    (quadraticTerms (R := ℚ) a b j : ℝ) = quadraticTerms (a : ℝ) (b : ℝ) j := by
  fin_cases j <;> simp [quadraticTerms]

private theorem quadratic_box (j : Fin 5) :
    (quadraticTerms (R := ℚ) piLo expLo j : ℝ) ≤ quadraticTerms Real.pi (Real.exp 1) j ∧
    quadraticTerms Real.pi (Real.exp 1) j ≤ (quadraticTerms (R := ℚ) piHi expHi j : ℝ) := by
  have hp : (piLo : ℝ) ≤ Real.pi := by
    convert Real.pi_gt_d20.le using 1 <;> norm_num [piLo]
  have hP : Real.pi ≤ (piHi : ℝ) := by
    convert Real.pi_lt_d20.le using 1 <;> norm_num [piHi]
  have he := abs_le.mp Real.exp_one_near_20
  have hel : (expLo : ℝ) ≤ Real.exp 1 := by
    push_cast [expLo]; linarith [he.1]
  have heu : Real.exp 1 ≤ (expHi : ℝ) := by
    push_cast [expHi]; linarith [he.2]
  rw [cast_terms, cast_terms]
  exact ⟨terms_mono (by norm_num [piLo]) (by norm_num [expLo]) hp hel j,
    terms_mono Real.pi_pos.le (Real.exp_pos _).le hP heu j⟩

-- Integer rows found by lattice reduction. Only exact rational and integer
-- inequalities enter the verification below.
private def rows : Matrix (Fin 6) (Fin 6) ℤ := !![
  535897952723896, 1683573071351202, 1456721666797771, 5289100792738541, 4576426086736956, 3959780035978953;
  1122502945688039, 3526447007806446, 3051279359655547, 11078660012998439, 9585876820344035, 8294237236903825;
  2065606559711373, 6489294393196136, 5614900776009229, 20386719592646416, 17639731028546223, 15262882748026479;
  844367780643199, 2652659616596592, 2295229594658701, 8333575963974171, 7210676432881654, 6239080899302167;
  6062998421022562, 19047471298210997, 16480938433841514, 59839395899922110, 51776395108022173, 44799835460663664;
  980495309157372, 3080316860128053, 2665262581771818, 9677100818507070, 8373169346782109, 7244934844102173]

private def inverseRows : Matrix (Fin 6) (Fin 6) ℤ := !![
  15503, -15480, -11552, -10341, 7334, -2860;
  102, -341, 258, -1351, 101, 330;
  -1115, 1493, -1077, 100, 87, 545;
  -676, 179, 391, 820, -334, 700;
  306, 993, 1038, 609, -606, -268;
  -1182, 304, 128, 138, 79, -579]

/-- No nonzero integer quadratic of coefficient height at most 480 on its
nonconstant terms vanishes at (π,e). There is no bound on the constant. -/
theorem quadratic_relation_480 (c : Fin 6 → ℤ)
    (hc : ∀ j : Fin 5, |c j.succ| ≤ 480)
    (hz : (c 0 : ℝ) + ∑ j : Fin 5, (c j.succ : ℝ) * quadraticTerms Real.pi (Real.exp 1) j = 0) :
    c = 0 := by
  refine affine_relation_eq_zero_of_certificate _ (quadraticTerms piLo expLo)
    (quadraticTerms piHi expHi) 480 rows inverseRows ?_ quadratic_box ?_ ?_ c hc hz
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · decide
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ, rowError, rows, quadraticTerms,
      piLo, piHi, expLo, expHi, max_def]

end PiE
