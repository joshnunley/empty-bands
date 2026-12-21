import Comparison
import Profiles

/-! One finite-grid upper bound and the comparison back to an arbitrary
horizon. All mass inequalities use the positive half of an even profile. -/
noncomputable section
open Set MeasureTheory Filter
namespace Band

theorem compare_masses {F G : ℝ → ℝ} {c e H B : ℝ} (hp : 0 < H)
    (hc : 0 ≤ c) (h : Dominates c e F G) (hg : ∀ x, 0 ≤ G x)
    (ig : Integrable G) (fint : Integrable F)
    (hT : 2 * (∫ x in Ioi H, F x) ≤ B) :
    Mass F ≤ c * Mass G + 2*H*e + B := by
  have hn : 0 ≤ ∫ x in Ioi H, G x := setIntegral_nonneg measurableSet_Ioi (fun x _ => hg x)
  have add (f : ℝ → ℝ) (hi : Integrable f) :
      (∫ x in Ioc (0:ℝ) H, f x) + (∫ x in Ioi H, f x) = ∫ x in Ioi (0:ℝ), f x := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hi.integrableOn hi.integrableOn, Ioc_union_Ioi_eq_Ioi hp.le]
  have ih : IntegrableOn (fun _ : ℝ => e) (Ioc (0:ℝ) H) :=
    integrableOn_const (by simp)
  have hle : (∫ x in Ioc (0:ℝ) H, F x) ≤ ∫ x in Ioc (0:ℝ) H, c * G x + e :=
    setIntegral_mono_on fint.integrableOn
      ((ig.integrableOn.const_mul c).add ih) measurableSet_Ioc (fun x _ => h x)
  rw [integral_add (ig.integrableOn.const_mul c) ih,integral_const_mul, setIntegral_const,
    Real.volume_real_Ioc_of_le hp.le,sub_zero,smul_eq_mul] at hle
  unfold Mass
  rw [← add F fint,← add G ig]
  linarith [mul_nonneg hc hn]

/-- The price, grid and physical scale remain visible rather than being
merged into an unspecified constant. -/
theorem grid_profile {ε P H M R D T : ℝ} {f g F G x y : ℝ → ℝ}
    (he : 0 < ε) (hp : 0 < H)
    (bound : ∀ t, f t ≤ (x t + y t)^2)
    (fixed : ∀ t, x t ^ 2 ≤ g t) (residual : ∀ t, y t ^ 2 ≤ 2*P)
    (runs : Evolution f g F G)
    (hg : ∀ z, 0 ≤ G z) (ig : Integrable G) (fint : Integrable F)
    (hT : 2 * (∫ t in Ioi H, F t) ≤ 32*(1+T)/H^2)
    (grid : Mass G ≤ R*D*M) :
    Mass F ≤ (1+ε)*R*D*M + 4*H*(1+ε⁻¹)*P + 32*(1+T)/H^2 := by
  have h := cut_comparison he bound fixed residual runs
  have hc : 0 ≤ 1+ε := by linarith
  have hcmp := compare_masses hp hc h hg ig fint hT
  linarith [mul_le_mul_of_nonneg_left grid hc]

/-- Pass the common bound to the supremum. No maximizing step price
is assumed to exist. -/
theorem grid_upper {ι : Type*} [Nonempty ι] {ε P H M R D T m : ℝ}
    (f g F G x y : ι → ℝ → ℝ)
    (he : 0 < ε) (hp : 0 < H)
    (bound : ∀ i t, f i t ≤ (x i t + y i t)^2)
    (fixed : ∀ i t, x i t ^ 2 ≤ g i t) (residual : ∀ i t, y i t ^ 2 ≤ 2*P)
    (runs : ∀ i, Evolution (f i) (g i) (F i) (G i))
    (hg : ∀ i z, 0 ≤ G i z) (ig : ∀ i, Integrable (G i)) (fint : ∀ i, Integrable (F i))
    (hT : ∀ i, 2 * (∫ t in Ioi H, F i t) ≤ 32*(1+T)/H^2)
    (grid : ∀ i, Mass (G i) ≤ R*D*M)
    (limit : m ≤ ⨆ i, Mass (F i)) :
    m ≤ (1+ε)*R*D*M + 4*H*(1+ε⁻¹)*P + 32*(1+T)/H^2 := by
  exact limit.trans (ciSup_le fun i => grid_profile he hp (bound i) (fixed i)
    (residual i) (runs i) (hg i) (ig i) (fint i) (hT i) (grid i))

/-- The infinite-horizon term is a limit of normalized extensions.
The index can be any sequence approaching that limit. -/
theorem horizon {q M m : ℝ} (hq : 0 ≤ q) (hm : m ≤ 8)
    (ext : ℕ → ℝ) (he : Tendsto ext atTop (nhds m))
    (loss : ∀ n, M - 598*q ≤ (1+8*q)*ext n) :
    M-m ≤ 664*q := by
  have h := ge_of_tendsto (he.const_mul (1+8*q)) (Eventually.of_forall loss)
  linarith [mul_le_mul_of_nonneg_left hm hq]

theorem rounded_budget {a b R h ζ S : ℝ} (hb : 0 < b) (hh : 0 ≤ h)
    (ha : a*b ≤ R^2) (w p z : ℝ)
    (base : w ≤ 1) (time : p-w ≤ h*a) (levels : z-p ≤ S*ζ) :
    z ≤ 1+h*R^2/b+S*ζ := by
  have ht : h*a ≤ h*R^2/b := by
    rw [le_div_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_left ha hh]
  linarith
end Band
