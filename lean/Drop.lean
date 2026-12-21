import Prices
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! On the positive half-line the drop can be minimized over nonnegative
shifts. The measure in this file is unnormalized Lebesgue measure. -/
noncomputable section
open Set MeasureTheory Filter
namespace Band

def Mass (f : ℝ → ℝ) : ℝ := 2 * ∫ x in Ioi (0:ℝ), f x

def Drop (f g : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∃ z : ℝ, 0 ≤ z ∧ g x = f (x+z) + z^2/d ∧
    ∀ y : ℝ, 0 ≤ y → g x ≤ f (x+y) + y^2/d

theorem drop_below {f g : ℝ → ℝ} {d : ℝ} (h : Drop f g d) (x : ℝ) (hx : 0 ≤ x) :
    g x ≤ f x := by
  obtain ⟨_,_,_,opt⟩ := h x hx
  simpa using opt 0 le_rfl

/-- Translation controls the loss, with no differentiability assumption. -/
theorem translate_loss {f g : ℝ → ℝ} {H b : ℝ} (hb : 0 ≤ b)
    (hf : Continuous f) (hg : Continuous g)
    (hif : Integrable f) (hig : Integrable g)
    (hH : ∀ x : ℝ, 0 ≤ x → f x ≤ H)
    (hl : ∀ x : ℝ, 0 ≤ x → f (x+b) ≤ g x) :
    Mass f - Mass g ≤ 2*H*b := by
  have hstart : (∫ x in (0:ℝ)..b, f x) ≤ b * H := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) hb (hf.intervalIntegrable 0 b)
      (intervalIntegrable_const (c := H)) (fun x hx => hH x hx.1)
    simpa using hh
  have h (t : ℝ) (ht : 0 ≤ t) :
      (∫ x in (0:ℝ)..t+b, f x) - (∫ x in (0:ℝ)..t, g x) ≤ b*H := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) ht
      ((hf.comp (continuous_id.add (continuous_const (y := b)))).intervalIntegrable 0 t)
      (hg.intervalIntegrable 0 t) (fun x hx => hl x hx.1)
    change (∫ x in (0:ℝ)..t, f (x+b)) ≤ _ at hh
    rw [intervalIntegral.integral_comp_add_right,zero_add] at hh
    have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b (t+b))
    linarith
  have t1 := intervalIntegral_tendsto_integral_Ioi 0 hif.integrableOn
    (show Tendsto (fun t : ℝ => t + b) atTop atTop from
      tendsto_atTop.2 fun a => eventually_atTop.2 ⟨a-b,fun x hx => by linarith⟩)
  have t2 := intervalIntegral_tendsto_integral_Ioi 0 hig.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have he := le_of_tendsto (t1.sub t2) (eventually_atTop.2 ⟨0,h⟩)
  unfold Mass
  linarith

theorem drop_loss {f g : ℝ → ℝ} {d H L : ℝ} (hd : 0 < d) (hL : 0 ≤ L)
    (h : Drop f g d) (hm : AntitoneOn f (Ici 0))
    (hf : Continuous f) (hg : Continuous g) (hif : Integrable f) (hig : Integrable g)
    (hH : ∀ x : ℝ, 0 ≤ x → f x ≤ H)
    (hlip : ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → f x - f (x+z) ≤ L*z) :
    Mass f - Mass g ≤ 2*H*(d*L) := by
  apply translate_loss (mul_nonneg hd.le hL) hf hg hif hig hH
  intro x hx
  obtain ⟨z,hz,eqn,_⟩ := h x hx
  have hcost : z^2/d ≤ L*z := by linarith [drop_below h x hx,hlip x z hx hz]
  have hshift : z ≤ d * L := by
    by_contra! bad
    have hp : 0 < z := lt_of_le_of_lt (mul_nonneg hd.le hL) bad
    linarith [mul_lt_mul_of_pos_left bad hp,(div_le_iff₀ hd).mp hcost]
  have hmono := hm (show x+z ∈ Ici 0 from add_nonneg hx hz)
    (show x+d*L ∈ Ici 0 from add_nonneg hx (mul_nonneg hd.le hL))
    (add_le_add_right hshift x)
  linarith [div_nonneg (sq_nonneg z) hd.le]

theorem drop_height_loss {f g : ℝ → ℝ} {d H : ℝ} (hd : 0 < d)
    (h : Drop f g d) (hm : AntitoneOn f (Ici 0))
    (hf : Continuous f) (hg : Continuous g) (hif : Integrable f) (hig : Integrable g)
    (hH : ∀ x : ℝ, 0 ≤ x → f x ≤ H) (hn : ∀ x, 0 ≤ f x) :
    Mass f - Mass g ≤ 2*H*Real.sqrt (d*H) := by
  apply translate_loss (Real.sqrt_nonneg _) hf hg hif hig hH
  intro x hx
  obtain ⟨z,hz,eqn,_⟩ := h x hx
  have hcost : z^2/d ≤ H := by linarith [drop_below h x hx,hH x hx,hn (x+z)]
  have hshift : z ≤ Real.sqrt (d*H) := by
    apply Real.le_sqrt_of_sq_le
    linarith [(div_le_iff₀ hd).mp hcost]
  have hmono := hm (show x+z ∈ Ici 0 from add_nonneg hx hz)
    (show x+Real.sqrt (d*H) ∈ Ici 0 from add_nonneg hx (Real.sqrt_nonneg _))
    (add_le_add_right hshift x)
  linarith [div_nonneg (sq_nonneg z) hd.le]

end Band
