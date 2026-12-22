import Chain
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Bounds for the failure probability of one correction, uniform in the number of points and small
for many points. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal
namespace Band
open Access Access.Exposure

variable {n m : ℕ}

/-- A small ratio at which the rate of the lower tail is at least one. -/
def ratio : ℝ := exp (-3)

lemma ratio_pos : 0 < ratio := exp_pos _
lemma ratio_lt : ratio < 1 := by rw [ratio, exp_lt_one_iff]; norm_num

lemma rate_ratio : 1 ≤ rate ratio := by
  rw [rate, ratio, log_exp]; linarith [exp_pos (-3 : ℝ)]

lemma firstSq_cost : (m : ℝ) ≤ m * rate ratio := by
  exact le_mul_of_one_le_right (Nat.cast_nonneg m) rate_ratio

section
variable {T s h : ℝ}

/-- The bound which is used at late corrections. -/
theorem cost_late (hT : 5 ≤ T) (hs : 0 < s) (hs1 : s ^ 2 ≤ 1) (hh : 0 < h)
    (hq : 192 * T * s ^ 2 ≤ h ^ 2) : cost n m ratio s h (exp (-T)) ≤
      ENNReal.ofReal (exp (-m)) + ENNReal.ofReal (68 * exp (-T)) := by
  have hs2 : 0 < s ^ 2 := by positivity
  have h1 : 2 * exp (-((max (h / 4) (√n * exp (-T) / 2) / (2 * s)) ^ 2 / 2)) ≤ 2 * exp (-T) := by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) two_pos.le
    have h2 : (h / 4 / (2 * s)) ^ 2 ≤ (max (h / 4) (√n * exp (-T) / 2) / (2 * s)) ^ 2 := by
      gcongr; exact le_max_left _ _
    have h3 : (h / 4 / (2 * s)) ^ 2 = h ^ 2 / (64 * s ^ 2) := by field_simp; ring
    have h4 : 3 * T ≤ h ^ 2 / (64 * s ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have h2 : risk n s h (exp (-T)) ≤ ENNReal.ofReal (64 * exp (-T)) := by
    refine (excess_markov hs (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 3 * T ≤ (h / 4) ^ 2 / (4 * s ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h4 : exp (-((h / 4) ^ 2 / (4 * s ^ 2))) ≤ exp (-(3 * T)) := exp_le_exp.2 (by linarith)
    have h5 : exp (-(3 * T)) = exp (-T) * exp (-T) ^ 2 := by
      rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    rw [div_le_iff₀ (by positivity)]
    calc 16 * s ^ 2 * exp (-((h / 4) ^ 2 / (4 * s ^ 2))) ≤ 16 * 1 * exp (-(3 * T)) := by gcongr
      _ = _ := by rw [h5]; ring
  calc cost n m ratio s h (exp (-T))
      ≤ ENNReal.ofReal (exp (-m)) + 2 * ENNReal.ofReal (2 * exp (-T)) +
        ENNReal.ofReal (64 * exp (-T)) := by
        unfold cost
        gcongr
        exact firstSq_cost
    _ = _ := by
        have h3 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [h3, ← ENNReal.ofReal_mul two_pos.le, add_assoc, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 2; ring

/-- The bound which is used at early corrections, where the number of points is large. -/
theorem cost_early (hn : 0 < n) (hT : 5 ≤ T) (hs : 0 < s) (hs1 : s ^ 2 ≤ 1) (hh : 0 < h)
    (hq : 192 * T * s ^ 2 ≤ h ^ 2) : cost n m ratio s h (exp (-T)) ≤
      ENNReal.ofReal (exp (-m)) +
        ENNReal.ofReal (4 * exp (-(n * exp (-T) ^ 2 / 32)) + 192 / (n * exp (-T) ^ 4)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs2 : 0 < s ^ 2 := by positivity
  have hE := exp_pos (-T)
  have h1 : 2 * exp (-((max (h / 4) (√n * exp (-T) / 2) / (2 * s)) ^ 2 / 2)) ≤
      2 * exp (-(n * exp (-T) ^ 2 / 32)) := by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) two_pos.le
    have h2 : (√n * exp (-T) / 2 / (2 * s)) ^ 2 ≤
        (max (h / 4) (√n * exp (-T) / 2) / (2 * s)) ^ 2 := by
      gcongr; exact le_max_right _ _
    have h3 : (√n * exp (-T) / 2 / (2 * s)) ^ 2 = n * exp (-T) ^ 2 / (16 * s ^ 2) := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hn'.le]; field_simp; ring
    have h4 : n * exp (-T) ^ 2 / 16 ≤ n * exp (-T) ^ 2 / (16 * s ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
    linarith
  have h2 : risk n s h (exp (-T)) ≤ ENNReal.ofReal (192 / (n * exp (-T) ^ 4)) := by
    have h3 : 3 * T ≤ (h / 4) ^ 2 / (4 * s ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h4 : exp (-((h / 4) ^ 2 / (4 * s ^ 2))) ≤ exp (-(3 * T)) := exp_le_exp.2 (by linarith)
    have h5 : exp (-(3 * T)) = exp (-T) * exp (-T) ^ 2 := by
      rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    have h6 : exp (-T) ≤ 1 / 128 := by
      have h7 : (128 : ℝ) ≤ exp T := by
        have h8 : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
        calc (128 : ℝ) ≤ (2.7182818283 : ℝ) ^ 5 := by norm_num
          _ ≤ exp 1 ^ 5 := by gcongr
          _ = exp 5 := by rw [← exp_nat_mul]; norm_num
          _ ≤ exp T := exp_le_exp.2 hT
      rw [exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h7
    refine (excess_cheb hs (by positivity) hn (by positivity) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · calc 16 * s ^ 2 * exp (-((h / 4) ^ 2 / (4 * s ^ 2))) ≤ 16 * 1 * exp (-(3 * T)) := by gcongr
        _ = 16 * exp (-T) * exp (-T) ^ 2 := by rw [h5]; ring
        _ ≤ 16 * (1 / 128) * exp (-T) ^ 2 := by gcongr
        _ = _ := by ring
    · have h7 : s ^ 4 ≤ 1 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : 0 < n * exp (-T) ^ 4 := by positivity
      calc 12 * s ^ 4 * (n * exp (-T) ^ 4) ≤ 12 * 1 * (n * exp (-T) ^ 4) := by gcongr
        _ = _ := by ring
  calc cost n m ratio s h (exp (-T))
      ≤ ENNReal.ofReal (exp (-m)) + 2 * ENNReal.ofReal (2 * exp (-(n * exp (-T) ^ 2 / 32))) +
        ENNReal.ofReal (192 / (n * exp (-T) ^ 4)) := by
        unfold cost
        gcongr
        exact firstSq_cost
    _ = _ := by
        have h3 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [h3, ← ENNReal.ofReal_mul two_pos.le, add_assoc, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 2; ring

end

end Band
