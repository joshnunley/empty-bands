import Drop

/-! Propagate a one-sided comparison through the whole heat/drop recursion.
A stage in each recursion uses the same Brownian increment or the same
reciprocal-price jump. The incoming profiles may be different. -/
noncomputable section
open MeasureTheory
namespace Band

def Dominates (c e : ℝ) (f g : ℝ → ℝ) : Prop := ∀ x, f x ≤ c * g x + e

/-- For an even decreasing profile the manuscript uses nonnegative
shifts on the positive half-line and reflects the answer. -/
theorem propagate_drop {f g F G : ℝ → ℝ} {d c e : ℝ}
    (hd : 0 < d) (hc : 1 ≤ c) (h : Dominates c e f g)
    (hf : Drop f F d) (hg : Drop g G d)
    (hsF : ∀ x, F |x| = F x) (hsG : ∀ x, G |x| = G x) :
    Dominates c e F G := by
  intro x
  rw [← hsF, ← hsG]
  obtain ⟨z,hz,he,_⟩ := hg |x| (abs_nonneg x)
  obtain ⟨_,_,_,opt⟩ := hf |x| (abs_nonneg x)
  have hn := div_nonneg (sq_nonneg z) hd.le
  rw [he]
  linarith [opt z hz,h (|x|+z),mul_nonneg (sub_nonneg.mpr hc) hn]

def Heat (μ : Measure ℝ) (f F : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, Integrable (fun y => f (x + y)) μ ∧ F x = ∫ y, f (x+y) ∂μ

theorem propagate_heat {f g F G : ℝ → ℝ} {c e : ℝ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : Dominates c e f g)
    (hf : Heat μ f F) (hg : Heat μ g G) :
    Dominates c e F G := by
  intro x
  obtain ⟨hi,hx⟩ := hf x
  obtain ⟨hj,hy⟩ := hg x
  have hm : (∫ y, f (x+y) ∂μ) ≤ ∫ y, c*g (x+y)+e ∂μ :=
    integral_mono hi ((hj.const_mul c).add (integrable_const e)) (fun y => h (x+y))
  rw [integral_add (hj.const_mul c) (integrable_const e),integral_const_mul,
    integral_const] at hm
  rw [hx,hy]
  simpa using hm

inductive Evolution (f g : ℝ → ℝ) : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | start : Evolution f g f g
  | heat {u v U V} (prev : Evolution f g u v)
      (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : Heat μ u U) (hv : Heat μ v V) :
      Evolution f g U V
  | drop {u v U V d} (prev : Evolution f g u v) (hd : 0 < d)
      (hu : Drop u U d) (hv : Drop v V d)
      (eu : ∀ x, U |x| = U x) (ev : ∀ x, V |x| = V x) : Evolution f g U V

theorem propagate {c e : ℝ} {f g F G : ℝ → ℝ} (hc : 1 ≤ c)
    (h : Dominates c e f g) (runs : Evolution f g F G) :
    Dominates c e F G := by
  induction runs with
  | start => exact h
  | heat _ μ hu hv ih => exact propagate_heat μ ih hu hv
  | drop _ hd hu hv eu ev ih => exact propagate_drop hd hc ih hu hv eu ev

theorem initial_bound {x y ε B P : ℝ} (he : 0 < ε)
    (hx : x^2 ≤ B) (hy : y^2 ≤ 2*P) :
    (x+y)^2 ≤ (1+ε)*B + 2*(1+ε⁻¹)*P := by
  have h1 : 2*x*y ≤ ε*x^2 + ε⁻¹*y^2 := by
    field_simp
    nlinarith [sq_nonneg (ε*x-y)]
  linarith [mul_le_mul_of_nonneg_left hx he.le,
    mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr he.le)]

theorem cut_comparison {ε P : ℝ} {f g F G x y : ℝ → ℝ}
    (he : 0 < ε) (bound : ∀ t, f t ≤ (x t + y t)^2)
    (fixed : ∀ t, x t ^ 2 ≤ g t) (residual : ∀ t, y t ^ 2 ≤ 2*P)
    (runs : Evolution f g F G) : Dominates (1+ε) (2*(1+ε⁻¹)*P) F G := by
  apply propagate (by linarith) _ runs
  intro t
  exact (bound t).trans (initial_bound he (fixed t) (residual t))
end Band
