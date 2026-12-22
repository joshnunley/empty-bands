import StepPrice
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! The increments of a price `K` with reciprocal `C + ∫ λ` over the remaining time have density
`λ K²`. So the cost for this price is an integral over time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace Band

variable {C : ℝ} (hC : 0 < C) {rate : ℝ → ℝ} (hm : Monotone rate) (h0 : ∀ s, 0 ≤ rate s)

/-- The density of the increments. -/
def speed (t : ℝ) : ℝ := rate t * (Price.ofRate hC hm h0).val t ^ 2

lemma speed_nonneg (t : ℝ) : 0 ≤ speed hC hm h0 t := mul_nonneg (h0 t) (sq_nonneg _)

lemma speed_int (a b : ℝ) : IntervalIntegrable (speed hC hm h0) volume a b :=
  (rate_int hm a b).mul_continuousOn ((Price.ofRate hC hm h0).cont.pow 2).continuousOn

lemma speed_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in a..b, speed hC hm h0 t =
      (Price.ofRate hC hm h0).val b - (Price.ofRate hC hm h0).val a := by
  refine integral_eq_of_hasDerivAt_off_countable_of_le _ _ hab hm.countable_not_continuousAt
    (Price.ofRate hC hm h0).cont.continuousOn (fun x hx => ?_) (speed_int hC hm h0 a b)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have hc : ContinuousAt rate x := by by_contra h; exact h3 h
  have d := intervalIntegral.integral_hasDerivAt_left (rate_int hm x 1)
    hm.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have pos : 0 < C + ∫ s in x..1, rate s := by
    linarith [remaining_nonneg h0 (h2.le.trans hb)]
  have d2 := (d.const_add C).fun_inv pos.ne'
  have e : (Price.ofRate hC hm h0).val =ᶠ[𝓝 x] fun t => (C + ∫ s in t..1, rate s)⁻¹ := by
    filter_upwards [Ioo_mem_nhds (ha.trans_lt h1) (h2.trans_le hb)] with t ht
    simp only [Price.ofRate, clamp_eq (Ioo_subset_Icc_self ht)]
  refine (d2.congr_of_eventuallyEq e).congr_deriv ?_
  rw [speed, e.eq_of_nhds]
  field_simp

/-- **The increments of the price have density `λ K²`.** -/
lemma clock_density : (Price.ofRate hC hm h0).clock.measure.restrict (Ioc 0 1) =
    (volume.restrict (Ioc 0 1)).withDensity fun t => ENNReal.ofReal (speed hC hm h0 t) := by
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) fun a b _ => ?_
  · refine ((Measure.restrict_apply_le _ _).trans_lt ?_).ne
    rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_lt_top
  rw [Measure.restrict_apply measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc]
  rcases le_total (a ⊔ 0) (b ⊓ 1) with h | h
  · rw [StieltjesFunction.measure_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (speed_int hC hm h0 _ _))
      (Eventually.of_forall fun t => speed_nonneg hC hm h0 t),
      ← intervalIntegral.integral_of_le h, speed_integral hC hm h0 le_sup_right h inf_le_right]
    rfl
  · rw [Ioc_eq_empty (not_lt.2 h)]; simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : Motion P)

/-- The cost for a price from a rate. -/
theorem Motion.cost_ofRate (D : Ω → ℝ) : M.cost (Price.ofRate hC hm h0) D =
    (Price.ofRate hC hm h0).val 0 * ∫ ω, D ω ^ 2 ∂P +
      ∫ t in (0 : ℝ)..1, speed hC hm h0 t * M.miss D t := by
  have hs : Measurable (speed hC hm h0) :=
    hm.measurable.mul ((Price.ofRate hC hm h0).cont.measurable.pow_const 2)
  rw [Motion.cost, intervalIntegral.integral_of_le zero_le_one, clock_density,
    integral_withDensity_eq_integral_toReal_smul₀ hs.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [ENNReal.toReal_ofReal (speed_nonneg hC hm h0 t), smul_eq_mul]

lemma speed_miss_int [IsProbabilityMeasure P] {D : Ω → ℝ} (hD : MemLp D 2 P) (a b : ℝ) :
    IntervalIntegrable (fun t => speed hC hm h0 t * M.miss D t) volume a b := by
  have hb : ∀ t, ‖M.miss D t‖ ≤ ∫ ω, D ω ^ 2 ∂P := fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (M.miss_nonneg t)]; exact M.miss_total hD t
  have hs := (M.miss_anti hD).measurable.aestronglyMeasurable (μ := volume)
  constructor
  · exact (speed_int hC hm h0 a b).1.mul_bdd hs.restrict (Eventually.of_forall hb)
  · exact (speed_int hC hm h0 a b).2.mul_bdd hs.restrict (Eventually.of_forall hb)

end Band
