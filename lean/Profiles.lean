import Drop
import Dyadic
import Mathlib.Tactic.GCongr

/-! Combine the actual half-line integrals and the dyadic bound. -/
noncomputable section
namespace Band
open Set MeasureTheory Finset

theorem drop_mass_antitone {f g : ℝ → ℝ} {d : ℝ}
    (h : Drop f g d) (hf : Integrable f) (hg : Integrable g) : Mass g ≤ Mass f := by
  unfold Mass
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hg.integrableOn hf.integrableOn
    measurableSet_Ioi fun x hx => drop_below h x (le_of_lt hx)) (by norm_num)

/-- The heat kernel estimates have been combined into the bound on
2 H d L. The incoming and outgoing profiles are actual functions. -/
structure Stage (f g : ℝ → ℝ) (a : ℝ) where
  d : ℝ
  H : ℝ
  L : ℝ
  hd : 0 < d
  hL : 0 ≤ L
  step : Drop f g d
  decreasing : AntitoneOn f (Ici 0)
  cf : Continuous f
  cg : Continuous g
  intf : Integrable f
  intg : Integrable g
  height : ∀ x, 0 ≤ x → f x ≤ H
  slope : ∀ x z, 0 ≤ x → 0 ≤ z → f x - f (x+z) ≤ L*z
  kernel : 2 * H * (d * L) ≤ Mass f ^ 2 * a / 3

/-- Heat between rows is used only through preservation of mass. -/
theorem positive_mass {r : ℝ} (hr : 0 ≤ r) (he : r^4 = 1/2)
    (f g : ℕ → ℝ → ℝ) (n : ℕ) (h0 : Mass (f 0) = 2/3)
    (step : ∀ i < n, Stage (f i) (g i) (r ^ i))
    (heat : ∀ i < n, Mass (f (i+1)) = Mass (g i))
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 + ∑ i ∈ range (n+1), r ^ i) :
    1/36 ≤ Mass (f n) / c := by
  apply normalized_mass hr he (fun i => Mass (f i)) n h0 _ _ hc hc'
  · intro i hi
    rw [heat i hi]
    let s := step i hi
    exact drop_mass_antitone s.step s.intf s.intg
  · intro i hi
    rw [heat i hi]
    let s := step i hi
    exact (drop_loss s.hd s.hL s.step s.decreasing s.cf s.cg s.intf s.intg
      s.height s.slope).trans s.kernel

/-- The height and slope of the heat convolution and size of the price jump
can be supplied separately, with all durations represented by b=t^(1/4).
Use h0 = 1/sqrt(2π), l0 = 1/sqrt(2πe), d0 = 2^(5/4)-1. -/
theorem kernel_bound {H L d M h0 l0 d0 b : ℝ}
    (hh : 0 ≤ H) (hl : 0 ≤ L) (hd : 0 ≤ d) (hb : 0 < b)
    (height : H ≤ h0*M / b^2) (lip : L ≤ l0*M / b^4)
    (jump : d ≤ d0*b^5) (coef : 2*h0*l0*d0 ≤ 1/3) :
    2*H*(d*L) ≤ M^2*b⁻¹/3 := by
  calc
    _ ≤ 2*(h0*M/b^2)*(d0*b^5*(l0*M/b^4)) := by
      have := hd.trans jump
      have := hh.trans height
      gcongr
    _ = (2*h0*l0*d0) * (M^2/b) := by field_simp
    _ ≤ 1/3 * (M^2/b) := mul_le_mul_of_nonneg_right coef (by positivity)
    _ = _ := by ring

/-- Finite truncation of the extension. Give each new drop its own height
bound. q stands for S^(-1/6) after choosing the budget increment. -/
theorem extension_loss {r q : ℝ} (hr : 0 ≤ r) (he : r^8 = 1/2) (hq : 0 ≤ q)
    (f g : ℕ → ℝ → ℝ) (H d : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, Drop (f i) (g i) (d i))
    (heat : ∀ i < n, Mass (f (i+1)) = Mass (g i))
    (hd : ∀ i < n, 0 < d i)
    (hm : ∀ i < n, AntitoneOn (f i) (Ici 0))
    (cf : ∀ i < n, Continuous (f i)) (cg : ∀ i < n, Continuous (g i))
    (fi : ∀ i < n, Integrable (f i)) (gi : ∀ i < n, Integrable (g i))
    (hH : ∀ i < n, ∀ x, 0 ≤ x → f i x ≤ H i)
    (hn : ∀ i < n, ∀ x, 0 ≤ f i x)
    (env : ∀ i < n, 2*H i*Real.sqrt (d i*H i) ≤ 46*q*r^i) :
    Mass (f 0) - Mass (f n) ≤ 598*q := by
  have sum : (∑ i ∈ range n, (Mass (f i) - Mass (f (i+1)))) ≤
      ∑ i ∈ range n, 46*q*r^i := by
    refine sum_le_sum fun i hi => ?_
    have h := mem_range.mp hi
    rw [heat i h]
    exact (drop_height_loss (hd i h) (step i h) (hm i h) (cf i h) (cg i h)
      (fi i h) (gi i h) (hH i h) (hn i h)).trans (env i h)
  rw [sum_range_sub', ← mul_sum] at sum
  linarith [mul_le_mul_of_nonneg_left (geometric_thirteen hr he n) hq]

end Band
