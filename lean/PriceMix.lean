import GridPrice
import Mathlib.Analysis.LocallyConvex.Separation

/-! Positive combinations of prices with concave reciprocals have concave reciprocals, since the
weighted harmonic mean is concave. A point outside an upward closed convex set is separated from it
by nonnegative weights. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Band

lemma harmonic_step {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (p + q)⁻¹ ≤ x ^ 2 / p + (1 - x) ^ 2 / q := by
  have h : x ^ 2 / p + (1 - x) ^ 2 / q - (p + q)⁻¹ = (x * (p + q) - p) ^ 2 / (p * q * (p + q)) := by
    field_simp; ring
  have h2 : 0 ≤ (x * (p + q) - p) ^ 2 / (p * q * (p + q)) := by positivity
  linarith

/-- The weighted harmonic mean is concave. -/
lemma harmonic_mean {ι : Type*} (s : Finset ι) {w a b : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∃ i ∈ s, 0 < w i) (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) {θ η : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) :
    θ * (∑ i ∈ s, w i * (a i)⁻¹)⁻¹ + η * (∑ i ∈ s, w i * (b i)⁻¹)⁻¹ ≤
      (∑ i ∈ s, w i * (θ * a i + η * b i)⁻¹)⁻¹ := by
  obtain ⟨i₀, hi₀, hw₀⟩ := h1
  have pos : ∀ c : ι → ℝ, (∀ i ∈ s, 0 < c i) → 0 < ∑ i ∈ s, w i * (c i)⁻¹ := fun c hc =>
    Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (inv_pos.2 (hc i hi)).le)
      ⟨i₀, hi₀, mul_pos hw₀ (inv_pos.2 (hc i₀ hi₀))⟩
  set A := ∑ i ∈ s, w i * (a i)⁻¹ with hA
  set B := ∑ i ∈ s, w i * (b i)⁻¹ with hB
  have hA0 : 0 < A := pos a ha
  have hB0 : 0 < B := pos b hb
  have hab : ∀ i ∈ s, 0 < θ * a i + η * b i := fun i hi => by
    have := ha i hi; have := hb i hi; positivity
  have hC0 := pos (fun i => θ * a i + η * b i) hab
  set T := θ * A⁻¹ + η * B⁻¹ with hT
  have hT0 : 0 < T := by positivity
  set x := θ * A⁻¹ / T with hx
  have hx1 : 1 - x = η * B⁻¹ / T := by
    rw [hx, eq_div_iff hT0.ne', sub_mul, div_mul_cancel₀ _ hT0.ne', hT]; ring
  have h2 : ∑ i ∈ s, w i * (θ * a i + η * b i)⁻¹ ≤ x ^ 2 / θ * A + (1 - x) ^ 2 / η * B := by
    rw [hA, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have h3 := harmonic_step (x := x) (mul_pos hθ (ha i hi)) (mul_pos hη (hb i hi))
    refine (mul_le_mul_of_nonneg_left h3 (hw i hi)).trans (le_of_eq ?_)
    have := (ha i hi).ne'; have := (hb i hi).ne'
    field_simp
  have h4 : x ^ 2 / θ * A + (1 - x) ^ 2 / η * B = T⁻¹ := by
    have e : x ^ 2 / θ * A + (1 - x) ^ 2 / η * B = (θ * A⁻¹ + η * B⁻¹) / T ^ 2 := by
      rw [hx1, hx]; field_simp
    rw [e, ← hT]; field_simp
  rw [h4] at h2
  exact (le_inv_comm₀ hT0 hC0).2 h2

/-- A positive combination of prices. -/
def Price.mix {ι : Type*} [Fintype ι] (w : ι → ℝ) (k : ι → Price) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∃ i, 0 < w i) : Price where
  val := fun t => ∑ i, w i * (k i).val t
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul (k i).cont
  mono := fun x y hxy => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((k i).mono hxy) (hw i)
  pos := fun t => by
    obtain ⟨i, hi⟩ := h1
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) ((k i).pos t).le)
      ⟨i, Finset.mem_univ i, mul_pos hi ((k i).pos t)⟩
  conc := by
    obtain ⟨i₀, hi₀⟩ := h1
    refine ⟨convex_Icc 0 1, fun x hx y hy θ η hθ hη hs => ?_⟩
    simp only [smul_eq_mul]
    rcases hθ.eq_or_lt with h | hθ
    · have : η = 1 := by linarith
      simp [← h, this]
    rcases hη.eq_or_lt with h | hη
    · have : θ = 1 := by linarith
      simp [← h, this]
    have h2 := harmonic_mean Finset.univ (w := w) (a := fun i => ((k i).val x)⁻¹)
      (b := fun i => ((k i).val y)⁻¹) (fun i _ => hw i) ⟨i₀, Finset.mem_univ _, hi₀⟩
      (fun i _ => inv_pos.2 ((k i).pos x)) (fun i _ => inv_pos.2 ((k i).pos y)) hθ hη
    simp only [inv_inv] at h2
    refine h2.trans (inv_anti₀ ?_ (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ?_ (hw i)))
    · exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) ((k i).pos _).le)
        ⟨i₀, Finset.mem_univ _, mul_pos hi₀ ((k i₀).pos _)⟩
    · have h3 := (k i).conc.2 hx hy hθ.le hη.le hs
      simp only [smul_eq_mul] at h3
      have h4 : 0 < θ * ((k i).val x)⁻¹ + η * ((k i).val y)⁻¹ := by
        have := (k i).pos x; have := (k i).pos y; positivity
      exact (le_inv_comm₀ h4 ((k i).pos _)).1 h3

lemma Price.budget_mix {ι : Type*} [Fintype ι] (w : ι → ℝ) (k : ι → Price) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∃ i, 0 < w i) : (Price.mix w k hw h1).budget = ∑ i, w i * (k i).budget := by
  simp only [Price.budget, Price.mix]
  have hi : ∀ i ∈ Finset.univ, IntervalIntegrable (fun t => w i * (k i).val t) volume 0 1 :=
    fun i _ => (continuous_const.mul (k i).cont).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hi]
  exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _

lemma Price.budget_le (k : Price) : k.budget ≤ k.val 1 := by
  have h := intervalIntegral.integral_mono_on zero_le_one (k.cont.intervalIntegrable 0 1)
    (intervalIntegrable_const (μ := volume) (c := k.val 1)) fun t ht => k.mono ht.2
  simpa [Price.budget] using h

lemma Price.le_budget (k : Price) : k.val 0 ≤ k.budget := by
  have h := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume) (c := k.val 0)) (k.cont.intervalIntegrable 0 1)
    fun t ht => k.mono ht.1
  simpa [Price.budget] using h

lemma Price.budget_pos (k : Price) : 0 < k.budget := (k.pos 0).trans_le k.le_budget

/-- A constant price. -/
def Price.flat (c : ℝ) (hc : 0 < c) : Price where
  val := fun _ => c
  cont := continuous_const
  mono := monotone_const
  pos := fun _ => hc
  conc := concaveOn_const _ (convex_Icc 0 1)

lemma Price.budget_flat (c : ℝ) (hc : 0 < c) : (Price.flat c hc).budget = c := by
  simp [Price.budget, Price.flat]

/-- Separation from an upward closed convex set by nonnegative weights. -/
lemma separated {ι : Type*} [Fintype ι] [Nonempty ι] {V : Set (ι → ℝ)} (hV : Convex ℝ V)
    (hup : ∀ x ∈ V, ∀ y : ι → ℝ, (∀ i, x i ≤ y i) → y ∈ V) {t : ι → ℝ} (ht : t ∉ V) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ ∀ x ∈ V, ∑ i, w i * t i ≤ ∑ i, w i * x i := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ => 1, fun _ => zero_le_one, ⟨Classical.arbitrary ι, one_pos⟩, by simp⟩
  let U : Set (ι → ℝ) := Set.univ.pi fun i => Iio (t i)
  have hU : IsOpen U := isOpen_set_pi finite_univ fun i _ => isOpen_Iio
  have hUc : Convex ℝ U := convex_pi fun i _ => convex_Iio _
  have hdis : Disjoint U V :=
    Set.disjoint_left.2 fun x hx hx' => ht (hup x hx' t fun i => (hx i (mem_univ i)).le)
  obtain ⟨f, c, f1, f2⟩ := geometric_hahn_banach_open hUc hU hV hdis
  set w : ι → ℝ := fun i => f (Pi.single i 1) with hw
  have hf : ∀ x, f x = ∑ i, w i * x i := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : ι → ℝ) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  set W := f fun _ => 1 with hW
  -- points below the target
  have hbelow : ∀ (i : ι) (η s : ℝ), 0 < η → 0 ≤ s → f t - η * W - s * w i < c := by
    intro i η s hη hs
    have h1 : t - η • (fun _ => (1 : ℝ)) - s • Pi.single i 1 ∈ U := fun k _ => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mem_Iio, mul_one]
      have : 0 ≤ s * (Pi.single i 1 : ι → ℝ) k :=
        mul_nonneg hs (by by_cases h : k = i <;> simp [h])
      linarith
    have h2 := f1 _ h1
    rwa [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    by_contra hneg
    have hneg := not_le.1 hneg
    set s := max 0 ((c - f t + W) / (-w i)) with hs
    have h1 := hbelow i 1 s one_pos (le_max_left _ _)
    have h2 : (c - f t + W) / (-w i) * (-w i) ≤ s * (-w i) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    rw [div_mul_cancel₀ _ (by linarith : (-w i) ≠ 0)] at h2
    linarith
  have hft : f t ≤ c := by
    by_contra h
    have h := not_le.1 h
    set η := (f t - c) / (|W| + 1) with hη
    have hη0 : 0 < η := div_pos (by linarith) (by positivity)
    have h1 := hbelow (Classical.arbitrary ι) η 0 hη0 le_rfl
    have h2 : η * (|W| + 1) = f t - c := div_mul_cancel₀ _ (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self W) hη0.le
    linarith
  refine ⟨w, hw0, ?_, fun x hx => ?_⟩
  · by_contra hno
    push Not at hno
    have h0 : ∀ x, f x = 0 := fun x => by
      rw [hf]; exact Finset.sum_eq_zero fun i _ => by rw [le_antisymm (hno i) (hw0 i), zero_mul]
    have h1 := hbelow (Classical.arbitrary ι) 1 0 one_pos le_rfl
    have h2 := f2 x₀ hx₀
    rw [h0] at h1 h2
    have h3 : W = 0 := h0 _
    rw [h3] at h1
    linarith
  · rw [← hf, ← hf]; exact hft.trans (f2 x hx)

end Band
