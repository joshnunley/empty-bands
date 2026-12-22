import Lists
import NoiseStable
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Partners of points. A coupling of two laws is the law of a point and a measurable function of
the point and an independent uniform variable. Long samples of points and uniform variables give
lists for which this function is almost continuous in mean square. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix unitInterval
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- One choice of points avoids countably many events of vanishing probability. -/
lemma exists_good {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] (P : ∀ n, Measure (E n))
    [∀ n, IsProbabilityMeasure (P n)] {B : ℕ → ∀ n, Set (E n)}
    (h : ∀ m, Tendsto (fun n => P n (B m n)) atTop (𝓝 0)) :
    ∃ x : ∀ n, E n, ∀ m, ∀ᶠ n in atTop, x n ∉ B m n := by
  classical
  let A : ℕ → ℕ → Prop := fun m n => ∃ x, ∀ i ≤ m, x ∉ B i n
  have hA : ∀ m, ∀ᶠ n in atTop, A m n := fun m => by
    have h1 : Tendsto (fun n => ∑ i ∈ Finset.range (m + 1), P n (B i n)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (m + 1)) fun i _ => h i
    filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with n hn
    by_contra hno
    have h2 : (Set.univ : Set (E n)) ⊆ ⋃ i ∈ Finset.range (m + 1), B i n := fun x _ => by
      by_contra hx
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists] at hx
      exact hno ⟨x, fun i hi => hx i (by omega)⟩
    have h3 := (measure_mono (μ := P n) h2).trans (measure_biUnion_finset_le _ _)
    rw [measure_univ] at h3
    exact absurd hn (not_lt.2 h3)
  have hne : ∀ n, Nonempty (E n) := fun n => nonempty_of_isProbabilityMeasure (P n)
  let g : ℕ → ℕ := fun n => Nat.findGreatest (fun m => A m n) n
  refine ⟨fun n => if hg : A (g n) n then hg.choose else (hne n).some, fun m => ?_⟩
  filter_upwards [hA m, eventually_ge_atTop m] with n h1 h2
  have h3 : A (g n) n := Nat.findGreatest_spec (P := fun m => A m n) h2 h1
  have h4 : m ≤ g n := Nat.le_findGreatest h2 h1
  rw [dif_pos h3]
  exact h3.choose_spec m h4

/-- A coupling is the law of a point and a function of the point and a uniform variable. -/
lemma exists_partner {r : ℕ} (γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))) [IsProbabilityMeasure γ] :
    ∃ F : (Fin r → ℝ) × I → Fin r → ℝ, Measurable F ∧
      ((γ.map Prod.fst).prod volume).map (fun p => (p.1, F p)) = γ := by
  obtain ⟨f, hf, h1⟩ := γ.condKernel.exists_measurable_map_eq_unitInterval
  refine ⟨Function.uncurry f, hf, ?_⟩
  have hP : IsProbabilityMeasure (γ.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have h2 : γ.fst ⊗ₘ γ.condKernel = γ := γ.disintegrate γ.condKernel
  conv_rhs => rw [← h2]
  have hm : Measurable fun p : (Fin r → ℝ) × I => (p.1, Function.uncurry f p) :=
    measurable_fst.prodMk hf
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  have h3 : Measurable (f a) := hf.comp measurable_prodMk_left
  rw [← h1 a, Measure.map_apply h3 (measurable_prodMk_left hs)]
  rfl

/-- A continuous function with compact support changes little between near points. -/
lemma exists_slope {E : Type*} [PseudoMetricSpace E] {r : ℕ} {g : E → Fin r → ℝ}
    (hc : Continuous g) (hs : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ a b, ‖g a - g b‖ ^ 2 ≤ ε + K * dist a b ^ 2 := by
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hc) √ε
    (Real.sqrt_pos.2 hε)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  refine ⟨(2 * C) ^ 2 / δ ^ 2, by positivity, fun a b => ?_⟩
  by_cases h : dist a b < δ
  · have h2 := (dist_eq_norm (g a) (g b)) ▸ (h1 h)
    have h3 : ‖g a - g b‖ ^ 2 ≤ ε := by
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h2.le 2
      rwa [Real.sq_sqrt hε.le] at h4
    have : 0 ≤ (2 * C) ^ 2 / δ ^ 2 * dist a b ^ 2 := by positivity
    linarith
  · have h2 : ‖g a - g b‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith [hC a, hC b])
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : (2 * C) ^ 2 ≤ (2 * C) ^ 2 / δ ^ 2 * dist a b ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (not_lt.1 h) 2) (sq_nonneg _)
    linarith

/-- The rows of `M` with one more entry each. -/
def tagged {n r : ℕ} (M : Mat n r) (U : Fin n → I) : Mat n (r + 1) :=
  fun i => vecCons (U i : ℝ) (M i)

/-- The law of a point of `μ` with an independent uniform entry. -/
def tagLaw {r : ℕ} (μ : Measure (Fin r → ℝ)) : Measure (Fin (r + 1) → ℝ) :=
  (μ.prod (volume : Measure I)).map fun p => vecCons (p.2 : ℝ) p.1

lemma tagged_dot {n r : ℕ} (M M' : Mat n r) (U U' : Fin n → I) (i : Fin n) :
    (tagged M U i - tagged M' U' i) ⬝ᵥ (tagged M U i - tagged M' U' i) =
      ((U i : ℝ) - U' i) ^ 2 + (M i - M' i) ⬝ᵥ (M i - M' i) := by
  simp [tagged, dotProduct, Fin.sum_univ_succ, sq]

lemma measurable_vecCons {r : ℕ} :
    Measurable fun p : (Fin r → ℝ) × I => (vecCons (p.2 : ℝ) p.1 : Fin (r + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · exact measurable_subtype_coe.comp measurable_snd
  · exact (measurable_pi_apply j).comp measurable_fst

lemma measurable_tagged {n r : ℕ} :
    Measurable fun x : Mat n r × (Fin n → I) => tagged x.1 x.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun x : Mat n r × (Fin n → I) => (x.1 i, x.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact measurable_vecCons.comp h1

/-- In mean square a square integrable function is close to a continuous one. -/
lemma exists_smooth {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    {F : (Fin r → ℝ) × I → Fin r → ℝ} (h2 : MemLp F 2 (μ.prod volume)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin r → ℝ) × I → Fin r → ℝ, Continuous g ∧ HasCompactSupport g ∧
      MemLp g 2 (μ.prod volume) ∧ ∫ p, ‖F p - g p‖ ^ 2 ∂(μ.prod volume) ≤ ε := by
  have e2 : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨g, h3, h4, h5, h6⟩ := MemLp.exists_hasCompactSupport_integral_rpow_sub_le
    (μ := μ.prod (volume : Measure I)) (p := 2) two_pos (f := F) (by rwa [e2]) hε
  refine ⟨g, h5, h3, by rwa [e2] at h6, ?_⟩
  simpa only [Real.rpow_two] using h4

lemma memLp_tagged {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    (h1 : MemLp (fun x => x) 2 μ) :
    MemLp (fun p : (Fin r → ℝ) × I => (vecCons (p.2 : ℝ) p.1 : Fin (r + 1) → ℝ)) 2
      (μ.prod (volume : Measure I)) := by
  refine memLp_pi_iff.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · refine MemLp.of_bound (C := 1)
      (measurable_subtype_coe.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    change ‖((p.2 : I) : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg p.2.2.1]
    exact p.2.2.2
  · exact ((memLp_pi_iff.1 h1) j).comp_measurePreserving measurePreserving_fst

/-- Copies of the uniform entries. For most samples of the points, new uniform entries have the
right joint law with these points with high probability. -/
lemma second_sample {r : ℕ} (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
    (h1 : MemLp (fun x => x) 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => μ.prod (volume : Measure I))
      {p | ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n => (volume : Measure I))
        {U | ENNReal.ofReal δ ≤ W2 (rowLaw (tagged (fun i => (p i).1) U)) (tagLaw μ)}})
      atTop (𝓝 0) := by
  have h2 := empirical_prob (μ.prod (volume : Measure I)) measurable_vecCons (memLp_tagged h1) hδ
  have h3 := ENNReal.Tendsto.div_const h2 (b := ENNReal.ofReal δ)
    (Or.inr (ENNReal.ofReal_pos.2 hδ).ne')
  rw [ENNReal.zero_div] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let S : Set ((Fin n → Fin r → ℝ) × (Fin n → I)) :=
    {q | ENNReal.ofReal δ ≤ W2 (rowLaw (tagged q.1 q.2)) (tagLaw μ)}
  have hS : MeasurableSet S := by
    have k1 := measurable_tagged (n := n) (r := r)
      (measurableSet_far hn {tagLaw μ} (ENNReal.ofReal δ))
    simp only [distW2, Set.mem_singleton_iff, iInf_iInf_eq_left] at k1
    exact k1
  have p1 := measurePreserving_arrowProdEquivProdArrow (Fin r → ℝ) I (Fin n) (fun _ => μ)
    fun _ => (volume : Measure I)
  have p2 := (measurePreserving_fst (μ := Measure.pi fun _ : Fin n => μ)
    (ν := Measure.pi fun _ : Fin n => (volume : Measure I))).comp p1
  have hβ := measurable_measure_prodMk_left (ν := Measure.pi fun _ : Fin n => (volume : Measure I)) hS
  have k3 : (Measure.pi fun _ : Fin n => μ)
      {x | ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n => (volume : Measure I)) (Prod.mk x ⁻¹' S)} ≤
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => (volume : Measure I))) S /
        ENNReal.ofReal δ := by
    rw [Measure.prod_apply hS]
    exact meas_ge_le_lintegral_div hβ.aemeasurable (ENNReal.ofReal_pos.2 hδ).ne'
      ENNReal.ofReal_ne_top
  have k4 := p1.measure_preimage hS.nullMeasurableSet
  rw [← k4] at k3
  refine le_trans ?_ k3
  exact preserved_le p2 {x | ENNReal.ofReal δ ≤
    (Measure.pi fun _ : Fin n => (volume : Measure I)) (Prod.mk x ⁻¹' S)}

end Band
