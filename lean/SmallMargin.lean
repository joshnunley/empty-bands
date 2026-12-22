import Success
import PositiveMass

/-! The capacity for matrix products at a small margin. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace Band

lemma limitMass_pos : 0 < limitMass := lt_of_lt_of_le (by norm_num) limitMass_ge

/-- The Gaussian mass of a short interval. -/
lemma band_ratio : Tendsto (fun a => band a / a) (𝓝[>] 0) (𝓝 (2 / √(2 * Real.pi))) := by
  have hc : 0 < √(2 * Real.pi) := by positivity
  have h1 : Tendsto (fun a : ℝ => 2 * dens 1 a) (𝓝[>] 0) (𝓝 (2 / √(2 * Real.pi))) := by
    have h2 : Continuous fun a : ℝ => 2 * dens 1 a := by unfold dens; fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h4 : 2 * dens 1 0 = 2 / √(2 * Real.pi) := by simp [dens, div_eq_mul_inv]
    rwa [h4] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha0
    have ha : 0 < a := ha0
    rw [le_div_iff₀ ha, band, real_dens _ measurableSet_Ioo]
    refine le_trans (le_of_eq ?_) (setIntegral_mono_on (integrableOn_const (by simp))
      (dens_int one_pos).integrableOn measurableSet_Ioo fun x hx =>
        dens_anti one_pos (x := x) (y := a) ((abs_lt.2 hx).le.trans (le_abs_self a)))
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  · filter_upwards [self_mem_nhdsWithin] with a ha0
    have ha : 0 < a := ha0
    rw [div_le_iff₀ ha, band, real_dens _ measurableSet_Ioo]
    refine (setIntegral_mono_on (dens_int one_pos).integrableOn (integrableOn_const (by simp))
      measurableSet_Ioo fun x _ => dens_le one_pos x).trans (le_of_eq ?_)
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, mul_one]
    ring

lemma peak_ratio : Tendsto (fun a => peak (1 / a ^ 2) / a) (𝓝[>] 0)
    (𝓝 (limitMass / √(2 * Real.pi))) := by
  have h1 : Tendsto (fun a : ℝ => 1 / a ^ 2) (𝓝[>] 0) atTop := by
    have h2 : Tendsto (fun a : ℝ => (a⁻¹) ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
    exact h2.congr fun a => by rw [inv_pow, one_div]
  refine (peak_tendsto.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha0
  have ha : 0 < a := ha0
  simp only [Function.comp]
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq ha.le]
  ring

/-- **Equation (4) for matrix products.** The capacity times the mass of the band tends to
`2 / limitMass`. -/
theorem small_margin :
    Tendsto (fun a => band a * (1 / peak (1 / a ^ 2))) (𝓝[>] 0) (𝓝 (2 / limitMass)) := by
  have hc : 0 < √(2 * Real.pi) := by positivity
  have h1 := band_ratio.div peak_ratio (div_pos limitMass_pos hc).ne'
  have h2 : 2 / √(2 * Real.pi) / (limitMass / √(2 * Real.pi)) = 2 / limitMass := by
    have := limitMass_pos.ne'
    field_simp
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha0
  have ha : a ≠ 0 := ne_of_gt ha0
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ ha]
  ring

end Band
