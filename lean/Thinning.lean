import Survival
import Procedure
import Event
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rows that stay near a prescribed point through one block of adaptive requests. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal

namespace Band

open Access Access.Exposure

variable {n d : ℕ}

/-- Few of many independent events happen only with small probability. -/
lemma count_tail (S : Finset (Fin n)) {E : Fin n → Set ℝ} (hE : ∀ i, MeasurableSet (E i)) {q t : ℝ}
    (h : ∀ i ∈ S, q ≤ (gaussianReal 0 1).real (E i)) :
    gv (Fin n) {g | ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) (g i) < t} ≤
      ENNReal.ofReal (exp (t - S.card * q / 2)) := by
  classical
  let F : Fin n → ℝ → ℝ := fun i x => if i ∈ S then exp (-(E i).indicator (fun _ => (1 : ℝ)) x) else 1
  have hind : ∀ i, Measurable ((E i).indicator fun _ => (1 : ℝ)) := fun i =>
    measurable_const.indicator (hE i)
  have hprod : ∀ g : Fin n → ℝ, exp (-∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) (g i)) =
      ∏ i, F i (g i) := by
    intro g
    rw [← Finset.sum_neg_distrib, exp_sum, Finset.prod_ite_mem, Finset.univ_inter]
  have hF : ∀ i, ∫ x, F i x ∂(gaussianReal 0 1) ≤ if i ∈ S then exp (-(q / 2)) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [F, if_pos hi]
      have e : ∀ x, exp (-(E i).indicator (fun _ => (1 : ℝ)) x) =
          1 - (1 - exp (-1)) * (E i).indicator (fun _ => (1 : ℝ)) x := by
        intro x
        by_cases hx : x ∈ E i
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
      have i1 : Integrable ((E i).indicator fun _ => (1 : ℝ)) (gaussianReal 0 1) :=
        (integrable_const 1).indicator (hE i)
      simp_rw [e]
      rw [integral_sub (integrable_const _) (i1.const_mul _), integral_const_mul,
        integral_indicator_const _ (hE i)]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      have h1 := h i hi
      have h2 : exp (-1) ≤ 1 / 2 := by
        rw [exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith [add_one_le_exp (1 : ℝ)])
      have h3 := add_one_le_exp (-(q / 2))
      have h4 : (0 : ℝ) ≤ (gaussianReal 0 1).real (E i) := measureReal_nonneg
      nlinarith
    · simp [F, if_neg hi]
  have hF0 : ∀ i x, 0 ≤ F i x := fun i x => by
    simp only [F]; split_ifs
    · exact (exp_pos _).le
    · exact zero_le_one
  have hm : Measurable fun g : Fin n → ℝ => -∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) (g i) :=
    (Finset.measurable_sum _ fun i _ => (hind i).comp (measurable_pi_apply i)).neg
  have hb : Integrable (fun g : Fin n → ℝ =>
      exp (-∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) (g i))) (gv (Fin n)) := by
    refine Integrable.of_bound (measurable_exp.comp hm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun g => ?_)
    rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : ∫⁻ g, ENNReal.ofReal (exp (-∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) (g i)))
      ∂(gv (Fin n)) ≤ ENNReal.ofReal (exp (-(S.card * q / 2))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hb (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [hprod, gv]
    rw [integral_fintype_prod_eq_prod]
    refine (Finset.prod_le_prod (fun i _ => integral_nonneg fun x => hF0 i x)
      fun i _ => hF i).trans (le_of_eq ?_)
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← exp_nat_mul]
    congr 1; ring
  refine (measure_mono fun g hg => ?_).trans ((markov_exp (s := -t) hm h1).trans (le_of_eq ?_))
  · have : ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) (g i) < t := hg
    change -t ≤ -_
    linarith
  · rw [← exp_add, neg_neg]
    congr 2; ring

/-- A shifted normal variable is near zero with probability bounded below. -/
lemma small_ball {σ μ M ρ : ℝ} (hσ : 0 < σ) (h1 : σ ≤ 1) (hμ : |μ| ≤ σ * M)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ρ / 4 * exp (-M ^ 2) ≤ (gaussianReal 0 1).real {x | |σ * x + μ| ≤ ρ} := by
  set c := -(μ / σ) with hc
  have hcM : |c| ≤ M := by
    rw [hc, abs_neg, abs_div, abs_of_pos hσ, div_le_iff₀ hσ]; linarith
  have hsub : Set.Icc (c - ρ) (c + ρ) ⊆ {x | |σ * x + μ| ≤ ρ} := by
    intro x hx
    have e : σ * x + μ = σ * (x - c) := by rw [hc]; field_simp; ring
    have h2 : |x - c| ≤ ρ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    change |σ * x + μ| ≤ ρ
    rw [e, abs_mul, abs_of_pos hσ]
    nlinarith [abs_nonneg (x - c)]
  have hdens : ∀ x ∈ Set.Icc (c - ρ) (c + ρ), 1 / 8 * exp (-M ^ 2) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    have hx1 : |x| ≤ M + 1 := by
      have h2 : |x - c| ≤ ρ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      calc |x| = |c + (x - c)| := by ring_nf
        _ ≤ |c| + |x - c| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hx2 : x ^ 2 ≤ (M + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have h2 : exp (-1) * exp (-M ^ 2) ≤ exp (-x ^ 2 / 2) := by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      nlinarith [sq_nonneg (M - 1)]
    have h3 : √(2 * π) ≤ 2.51 := by
      rw [show (2.51 : ℝ) = √(2.51 ^ 2) by rw [sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by nlinarith [pi_lt_d2])
    have h4 : 0 < √(2 * π) := by positivity
    have h5 : 1 / 8 ≤ (√(2 * π))⁻¹ * exp (-1) := by
      rw [exp_neg, ← mul_inv, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have := exp_one_lt_d9
      nlinarith [exp_pos (1 : ℝ)]
    calc 1 / 8 * exp (-M ^ 2) ≤ (√(2 * π))⁻¹ * exp (-1) * exp (-M ^ 2) := by gcongr
      _ = (√(2 * π))⁻¹ * (exp (-1) * exp (-M ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have hle : ρ / 4 * exp (-M ^ 2) ≤ (gaussianReal 0 1).real (Set.Icc (c - ρ) (c + ρ)) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ =>
        gaussianPDFReal_nonneg 0 1 x)]
    calc ρ / 4 * exp (-M ^ 2) = ∫ _x in Set.Icc (c - ρ) (c + ρ), 1 / 8 * exp (-M ^ 2) := by
          rw [setIntegral_const, measureReal_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          ring
      _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hdens
  exact hle.trans (measureReal_mono hsub)

/-- One block of independent Gaussian columns with a shift of bounded total length keeps many
of the rows near zero. -/
lemma keep_block (K : Finset ℕ) (a : ℕ → ℝ) (S : Finset (Fin n)) (μ : Fin n → ℝ) {B p q ρ : ℝ}
    (ha : ∑ k ∈ K, a k ^ 2 ≤ 1) (hB : 0 < B) (hμ : ∑ i, μ i ^ 2 ≤ (∑ k ∈ K, a k ^ 2) * (B * n))
    (hp : 0 < p) (hS : n * p ≤ S.card) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hq : q ≤ p * (ρ / 32) * exp (-(2 * B / p))) :
    noise (Fin n) (Fin d) {ξ | ((S.filter fun i =>
        |(∑ k ∈ K, a k • (ξ k).2) i + μ i| ≤ ρ).card : ℝ) < n * q} ≤
      ENNReal.ofReal (exp (-(n * q))) := by
  classical
  set v := ∑ k ∈ K, a k ^ 2 with hv
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hqp : q ≤ p := by
    refine hq.trans ?_
    have h1 : exp (-(2 * B / p)) ≤ 1 := exp_le_one_iff.2 (by simp only [neg_nonpos]; positivity)
    calc p * (ρ / 32) * exp (-(2 * B / p)) ≤ p * 1 * 1 := by gcongr; linarith
      _ = p := by ring
  rcases hv0.eq_or_lt with h0 | hvp
  · -- no Gaussian part and no shift
    have ha0 : ∀ k ∈ K, a k = 0 := fun k hk => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (a k)).1 (hv.symm.trans h0.symm) k hk
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [← h0, zero_mul] at hμ
    have hμ0 : ∀ i, μ i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (μ i)).1
        (le_antisymm hμ (Finset.sum_nonneg fun _ _ => sq_nonneg _)) i (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    refine (le_of_eq ?_).trans zero_le
    convert measure_empty (μ := noise (Fin n) (Fin d))
    refine Set.eq_empty_iff_forall_notMem.2 fun ξ hξ => ?_
    have h2 : (S.filter fun i => |(∑ k ∈ K, a k • (ξ k).2) i + μ i| ≤ ρ) = S := by
      refine Finset.filter_true_of_mem fun i _ => ?_
      rw [Finset.sum_eq_zero fun k hk => by rw [ha0 k hk, zero_smul], hμ0]
      simpa using hρ.le
    have h3 : ((S.filter fun i => |(∑ k ∈ K, a k • (ξ k).2) i + μ i| ≤ ρ).card : ℝ) < n * q := hξ
    rw [h2] at h3
    nlinarith [mul_le_mul_of_nonneg_left hqp hn0]
  set σ := √v with hσ
  have hσ0 : 0 < σ := sqrt_pos.2 hvp
  have hσ1 : σ ≤ 1 := sqrt_le_one.2 ha
  have hσ2 : σ ^ 2 = v := sq_sqrt hv0
  set M := √(2 * B / p) with hM
  have hM2 : M ^ 2 = 2 * B / p := sq_sqrt (by positivity)
  set E : Fin n → Set ℝ := fun i => {x | |σ * x + μ i| ≤ ρ} with hE
  have hEm : ∀ i, MeasurableSet (E i) := fun i =>
    measurableSet_le (by fun_prop) measurable_const
  -- transfer to one Gaussian vector
  have hcount : ∀ (T : Finset (Fin n)) (x : Fin n → ℝ),
      ((T.filter fun i => |σ * x i + μ i| ≤ ρ).card : ℝ) =
        ∑ i ∈ T, (E i).indicator (fun _ => (1 : ℝ)) (x i) := by
    intro T x
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by simp [Set.indicator, E]
  have hmc : ∀ T : Finset (Fin n), Measurable fun x : Fin n → ℝ =>
      ∑ i ∈ T, (E i).indicator (fun _ => (1 : ℝ)) (x i) := fun T =>
    Finset.measurable_sum _ fun i _ => (measurable_const.indicator (hEm i)).comp (measurable_pi_apply i)
  have hset : MeasurableSet {y : Fin n → ℝ |
      ((S.filter fun i => |y i + μ i| ≤ ρ).card : ℝ) < n * q} := by
    refine measurableSet_lt ?_ measurable_const
    simp_rw [Finset.card_filter]
    push_cast
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
  have h1 : noise (Fin n) (Fin d) {ξ | ((S.filter fun i =>
      |(∑ k ∈ K, a k • (ξ k).2) i + μ i| ≤ ρ).card : ℝ) < n * q} =
      gv (Fin n) {x | ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) (x i) < n * q} := by
    have h2 := congrArg (fun m => m {y : Fin n → ℝ |
      ((S.filter fun i => |y i + μ i| ≤ ρ).card : ℝ) < n * q}) (law_sum (ι := Fin n) (κ := Fin d) K a)
    rw [Measure.map_apply (by fun_prop) hset, Measure.map_apply (by fun_prop) hset] at h2
    refine h2.trans (congrArg _ ?_)
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    rw [← hv, ← hσ, hcount]
  rw [h1]
  -- half of the rows have a moderate shift
  set S' := S.filter fun i => μ i ^ 2 ≤ v * (2 * B / p) with hS'
  have h2 : S.card ≤ 2 * S'.card := by
    refine many_light S (fun i => μ i ^ 2) (fun i => sq_nonneg _) (by positivity) ?_
    have h3 : ∑ i ∈ S, μ i ^ 2 ≤ v * (B * n) :=
      (Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _).trans hμ
    calc 2 * ∑ i ∈ S, μ i ^ 2 ≤ 2 * (v * (B * n)) := by linarith
      _ = n * p * (v * (2 * B / p)) := by field_simp
      _ ≤ _ := by gcongr
  have h3 : ∀ i ∈ S', ρ / 4 * exp (-(2 * B / p)) ≤ (gaussianReal 0 1).real (E i) := by
    intro i hi
    have h4 := (Finset.mem_filter.1 hi).2
    rw [← hM2]
    refine small_ball hσ0 hσ1 ?_ hρ hρ1
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hσ2, hM2]; exact h4
  refine (measure_mono fun x hx => ?_).trans ((count_tail S' hEm h3 (t := n * q)).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)))
  · have h4 : ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) (x i) < n * q := hx
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) h4
  · have h4 : (S.card : ℝ) ≤ 2 * S'.card := by exact_mod_cast h2
    have h5 : n * p / 2 ≤ (S'.card : ℝ) := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5
      (show 0 ≤ ρ / 4 * exp (-(2 * B / p)) / 2 by positivity)
    have h7 := mul_le_mul_of_nonneg_left hq hn0
    have e : n * p / 2 * (ρ / 4 * exp (-(2 * B / p)) / 2) =
        2 * (n * (p * (ρ / 32) * exp (-(2 * B / p)))) := by ring
    linarith

end Band
