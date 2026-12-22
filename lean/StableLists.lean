import Seeded
import StableBand
import ListFail

/-! Theorem 3 for stable procedures. The two cited facts about stable procedures give both bounds for
the distance to prescribed lists. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

instance {n d : ℕ → ℕ} {r : ℕ} (S : Search n d r) (k : ℕ) : IsProbabilityMeasure (S.law k) := by
  unfold Search.law; infer_instance

/-- Bad events for a random point and an independent seed. -/
lemma seeded_bad {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P : Measure α}
    [IsProbabilityMeasure P] {V : Measure β} [IsProbabilityMeasure V] {E : Set (α × β)}
    (hE : MeasurableSet E) {B : Set α} {θ : ℝ≥0∞} (h : ∀ a ∉ B, V {b | (a, b) ∈ E} ≤ θ) :
    P.prod V E ≤ P B + θ := by
  rw [Measure.prod_apply hE]
  calc ∫⁻ a, V (Prod.mk a ⁻¹' E) ∂P ≤ ∫⁻ a, (B.indicator 1 a + θ) ∂P := by
        refine lintegral_mono fun a => ?_
        by_cases ha : a ∈ B
        · rw [Set.indicator_of_mem ha]
          exact prob_le_one.trans (by simp)
        · rw [Set.indicator_of_notMem ha, zero_add]
          exact h a ha
    _ = ∫⁻ a, B.indicator 1 a ∂P + θ := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ _ := add_le_add (lintegral_indicator_one_le _) le_rfl

lemma swap_last {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure α) (V : Measure β) (Q : Measure γ) [SFinite P] [SFinite V] [SFinite Q] :
    MeasurePreserving (fun x : (α × β) × γ => ((x.1.1, x.2), x.1.2)) ((P.prod V).prod Q)
      ((P.prod Q).prod V) := by
  have h1 := measurePreserving_prodAssoc P V Q
  have h2 := (MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ := V) (ν := Q))
  have h3 := (measurePreserving_prodAssoc P Q V).symm
  exact h3.comp (h2.comp h1)

variable {n d : ℕ → ℕ} {r : ℕ} {u : ℝ}

/-- The search with independent uniform entries for the rows as an additional seed. -/
def Search.padded (S : Search n d r) : Search n d r where
  Ω := fun k => S.Ω k × (Fin (n k) → unitInterval)
  μ := fun k => (S.μ k).prod (seeds (n k))
  run := fun k ω X => S.run k ω.1 X
  meas := fun k => (S.meas k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  frame := fun k ω X => S.frame k ω.1 X

lemma padded_stable (S : Search n d r) (h : Stable S.μ S.run) :
    Stable S.padded.μ S.padded.run := by
  refine stable_of_steady S.padded.frame fun ε hε θ hθ => ?_
  filter_upwards [steady_of_stable S.meas h ε hε θ hθ] with ρ h1
  filter_upwards [h1] with k h2
  refine le_trans ?_ h2
  exact preserved_le (measurePreserving_fst.comp (swap_last (S.μ k) (seeds (n k))
    ((gmat (Fin (n k)) (Fin (d k))).prod (gmat (Fin (n k)) (Fin (d k))))))
    {x | ε * 1 ≤ jolt S.run ρ k x}

lemma measurable_gap {E : Type*} [MeasurableSpace E] {m q : ℕ} {F G : E → Mat m q}
    (hF : Measurable F) (hG : Measurable G) : Measurable fun x => ‖F x - G x‖ := by
  have h3 : ∀ x, ‖F x - G x‖ = √(∑ i, ∑ j, (F x i j - G x i j) ^ 2) := fun x => by
    rw [← Real.sqrt_sq (norm_nonneg (F x - G x)), norm_sq]; rfl
  simp_rw [h3]
  refine (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    Measurable.pow_const (Measurable.sub ?_ ?_) 2).sqrt
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hF)
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hG)

/-- Targets that change little with the rows are stable for a stable search. -/
lemma targets_steady (hu : 0 < u) (h : Growing n d u) (S : Search n d r)
    (hst : Stable S.μ S.run) {ν' : Measure (Fin r → ℝ)} (hap : S.Approaches ν')
    {T : ∀ k, (Fin (n k) → unitInterval) → Mat (n k) r → Mat (n k) r}
    (hT : ∀ k, Measurable fun x : (Fin (n k) → unitInterval) × Mat (n k) r => T k x.1 x.2)
    (hstab : ∀ ε > 0, ∀ θ : ℝ≥0∞, 0 < θ → ∃ δ > 0, ∀ᶠ k in atTop, ∀ M M' : Mat (n k) r,
      W2 (rowLaw M) ν' < ENNReal.ofReal δ → ‖M - M'‖ ≤ δ * √(n k) →
        seeds (n k) {U | ε * √(n k) ≤ ‖T k U M - T k U M'‖} ≤ θ) :
    Steady S.padded.μ (fun k ω X => T k ω.2 (X * S.padded.run k ω X)) fun k => √(n k) := by
  intro ε hε θ hθ
  have hθ3 : 0 < θ / 3 := ENNReal.div_pos hθ.ne' (by norm_num)
  obtain ⟨δ, hδ, h1⟩ := hstab ε hε _ hθ3
  filter_upwards [rows_steady hu h S.frame (steady_of_stable S.meas hst) δ hδ _ hθ3] with ρ h2
  filter_upwards [h1, h2, (ENNReal.tendsto_nhds_zero.1 (hap δ hδ)) _ hθ3] with k k1 k2 k3
  let G := (gmat (Fin (n k)) (Fin (d k))).prod (gmat (Fin (n k)) (Fin (d k)))
  let M : S.Ω k × Mat (n k) (d k) × Mat (n k) (d k) → Mat (n k) r := fun x =>
    x.2.1 * S.run k x.1 x.2.1
  let M' : S.Ω k × Mat (n k) (d k) × Mat (n k) (d k) → Mat (n k) r := fun x =>
    blur ρ x.2.1 x.2.2 * S.run k x.1 (blur ρ x.2.1 x.2.2)
  have m1 : Measurable M := measurable_mmul (measurable_fst.comp measurable_snd)
    ((S.meas k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have m2 : Measurable M' := measurable_mmul ((measurable_blur ρ).comp measurable_snd)
    ((S.meas k).comp (measurable_fst.prodMk ((measurable_blur ρ).comp measurable_snd)))
  let E : Set ((S.Ω k × Mat (n k) (d k) × Mat (n k) (d k)) × (Fin (n k) → unitInterval)) :=
    {x | ε * √(n k) ≤ ‖T k x.2 (M x.1) - T k x.2 (M' x.1)‖}
  have hE : MeasurableSet E := measurableSet_le measurable_const (measurable_gap
    ((hT k).comp (measurable_snd.prodMk (m1.comp measurable_fst)))
    ((hT k).comp (measurable_snd.prodMk (m2.comp measurable_fst))))
  have h3 := seeded_bad (P := trial S.μ n d k) (V := seeds (n k)) hE
    (B := {x | δ * √(n k) ≤ jolt (fun k ω X => X * S.run k ω X) ρ k x} ∪
      (fun x => (x.1, x.2.1)) ⁻¹' {x | ENNReal.ofReal δ ≤ W2 (rowLaw (S.rows k x)) ν'})
    (θ := θ / 3) fun x hx => by
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le] at hx
      exact k1 (M x) (M' x) hx.2 (le_of_lt hx.1)
  refine le_trans (preserved_le (swap_last (S.μ k) (seeds (n k)) G) E) (h3.trans ?_)
  have h4 := (measure_union_le (μ := trial S.μ n d k)
    {x | δ * √(n k) ≤ jolt (fun k ω X => X * S.run k ω X) ρ k x}
    ((fun x => (x.1, x.2.1)) ⁻¹' {x | ENNReal.ofReal δ ≤ W2 (rowLaw (S.rows k x)) ν'})).trans
    (add_le_add k2 ((trial_fst k _).trans k3))
  exact (add_le_add h4 le_rfl).trans (ENNReal.add_thirds θ).le

/-- Targets near the rows for a stable search with row laws tending to `ν'`. -/
lemma targets_near (S : Search n d r) {ν' : Measure (Fin r → ℝ)}
    (hap : S.Approaches ν')
    {T : ∀ k, (Fin (n k) → unitInterval) → Mat (n k) r → Mat (n k) r}
    (hT : ∀ k, Measurable fun x : (Fin (n k) → unitInterval) × Mat (n k) r => T k x.1 x.2) {e : ℝ}
    (hnear : ∀ θ : ℝ≥0∞, 0 < θ → ∃ δ > 0, ∀ᶠ k in atTop, ∀ M : Mat (n k) r,
      W2 (rowLaw M) ν' < ENNReal.ofReal δ → seeds (n k) {U | ¬ ‖M - T k U M‖ ≤ e * √(n k)} ≤ θ) :
    Tendsto (fun k => S.padded.law k {x | ¬ ‖S.padded.rows k x - T k x.1.2 (S.padded.rows k x)‖ ≤
      e * √(n k)}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun θ hθ => ?_
  have hθ2 : 0 < θ / 2 := ENNReal.div_pos hθ.ne' (by norm_num)
  obtain ⟨δ, hδ, h1⟩ := hnear _ hθ2
  filter_upwards [h1, (ENNReal.tendsto_nhds_zero.1 (hap δ hδ)) _ hθ2] with k k1 k2
  have m1 : Measurable (S.rows k) := measurable_mmul measurable_snd (S.meas k)
  let E : Set ((S.Ω k × Mat (n k) (d k)) × (Fin (n k) → unitInterval)) :=
    {x | ¬ ‖S.rows k x.1 - T k x.2 (S.rows k x.1)‖ ≤ e * √(n k)}
  have hE : MeasurableSet E := (measurableSet_le (measurable_gap (m1.comp measurable_fst)
    ((hT k).comp (measurable_snd.prodMk (m1.comp measurable_fst)))) measurable_const).compl
  have h3 := seeded_bad (P := S.law k) (V := seeds (n k)) hE
    (B := {x | ENNReal.ofReal δ ≤ W2 (rowLaw (S.rows k x)) ν'}) (θ := θ / 2)
    fun x hx => k1 (S.rows k x) (not_le.1 hx)
  refine le_trans (preserved_le (swap_last (S.μ k) (seeds (n k))
    (gmat (Fin (n k)) (Fin (d k)))) E) (h3.trans ?_)
  exact (add_le_add k2 le_rfl).trans (ENNReal.add_halves θ).le

/-- **Theorem 3 for stable procedures, upper bound.** Assume the two cited facts. For lists `Y` with
laws tending to `ν` and every tolerance above the least distance `W∞` between `ν` and the region,
some stable search brings all rows within the tolerance of the list. -/
theorem stable_lists_fit (hu : 0 < u) (h : Growing n d u) (hS : StableRegion n d r u)
    {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc : ⨅ μ ∈ region r u, Winf μ ν < ENNReal.ofReal c) :
    ∃ S : Search n d r, Stable S.μ S.run ∧
      Tendsto (fun k => S.law k {x | ¬ Winf (rowLaw (S.rows k x)) (rowLaw (Y k)) ≤
        ENNReal.ofReal c}) atTop (𝓝 0) := by
  obtain ⟨c', hc'0, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  have hc0 : 0 < c := ENNReal.ofReal_pos.1 (bot_le.trans_lt hc2)
  have hcc : c' < c := (ENNReal.ofReal_lt_ofReal_iff hc0).1 hc2
  simp only [iInf_lt_iff] at hc1
  obtain ⟨μ, hμ, hd⟩ := hc1
  have hμP : IsProbabilityMeasure μ := hμ.1
  obtain ⟨π, h1, h2, h3⟩ := Winf_lt hd
  have hπ : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have h5 := measure_univ (μ := μ)
    rwa [← h1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h5
  have hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞ := by
    obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hY) (ENNReal.ofReal 1) (by simp)).exists
    exact moment_of_near (h.pos k) two_pos
      (hk.trans_lt ((ENNReal.ofReal_lt_ofReal_iff two_pos).2 (by norm_num)))
  have m1 : MemLp Prod.fst 2 π := memLp_of_len measurable_fst (by
    have h6 := region_moment hμ
    rwa [← h1, lintegral_map measurable_len.ennreal_ofReal measurable_fst] at h6)
  have m2 : MemLp Prod.snd 2 π := memLp_of_len measurable_snd (by
    rwa [← h2, lintegral_map measurable_len.ennreal_ofReal measurable_snd] at hν)
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 (growing_points h hu)
  obtain ⟨Z, hZ1, hZ2⟩ := exists_lists h3 m1 m2 h.pos hn (Y := Y) (by rwa [h2])
  rw [h1] at hZ2
  -- the stable search and its targets
  obtain ⟨ε, hε, hrows⟩ := stable_rows hu hμ (show 0 < (c - c') / 2 by linarith)
  obtain ⟨ν', hν'p, hνν', S, hSst, hSap⟩ := hS.fits μ hμ (ε / 2) (by positivity)
  have hν' : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν' ≠ ∞ := by
    obtain ⟨k, hk⟩ := ((hSap 1 one_pos).eventually (gt_mem_nhds one_pos)).exists
    obtain ⟨x, hx⟩ : ∃ x, ¬ ENNReal.ofReal 1 ≤ W2 (rowLaw (S.rows k x)) ν' := by
      by_contra hno
      push Not at hno
      have h7 : {x | ENNReal.ofReal 1 ≤ W2 (rowLaw (S.rows k x)) ν'} = Set.univ :=
        Set.eq_univ_of_forall hno
      rw [h7, measure_univ] at hk
      exact lt_irrefl _ hk
    exact moment_of_near (h.pos k) one_pos (not_le.1 hx)
  obtain ⟨T, hT, hTp, hT1, hT2⟩ := partner_targets hν' (region_moment hμ) hνν' h.pos hn hZ2
  obtain ⟨S', h4, h5⟩ := hrows n d h S.padded (fun k ω => T k ω.2)
    (fun k => (hT k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    (padded_stable S hSst) (targets_steady hu h S hSst hSap hT hT2) (by
      have h6 := vanish_union (P := S.padded.law) (targets_near S hSap hT hT1)
        (B := fun k => {x | ENNReal.ofReal (ε / 2) ≤ W2 (rowLaw (S.padded.rows k x)) ν'})
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hSap (ε / 2) (by positivity)) (fun _ => bot_le) fun k =>
          preserved_le (measurePreserving_fst.comp (swap_last (S.μ k) (seeds (n k))
            (gmat (Fin (n k)) (Fin (d k)))))
            {x | ENNReal.ofReal (ε / 2) ≤ W2 (rowLaw (S.rows k x)) ν'})
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6
        (fun _ => bot_le) fun k => measure_mono fun x hx => ?_
      by_contra hno
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hno
      refine hx ⟨?_, (not_lt.1 hno.1).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))⟩
      refine (W2_triangle _ ν' _).trans_lt ?_
      rw [← add_halves ε, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.add_lt_add hno.2 hνν')
  refine ⟨S', h4, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5
    (fun _ => bot_le) fun k => measure_mono fun x hx => ?_⟩
  rintro ⟨ω, M, hM⟩
  refine hx ?_
  obtain ⟨σ, hσ⟩ := hTp k ω.2 M
  refine Winf_rows σ fun i => ?_
  have e1 : S'.rows k x i - Y k (σ i) = (S'.rows k x i - T k ω.2 M i) + (Z k (σ i) - Y k (σ i)) := by
    rw [hσ]; simp only [reorder]; abel
  rw [e1]
  refine (len_add_le _ _).trans ?_
  have e2 : √((S'.rows k x i - T k ω.2 M i) ⬝ᵥ (S'.rows k x i - T k ω.2 M i)) ≤ c - c' := by
    refine le_trans (le_of_eq ?_) ((hM i).trans_eq (by ring))
    rw [← Real.sqrt_sq (norm_nonneg _), row_sq]
    simp only [dotProduct, sq]; rfl
  linarith [hZ1 k (σ i)]

/-- **Theorem 3 for stable procedures, lower bound.** Assume the two cited facts. Below the least
distance `W∞` between `ν` and the region, every stable search matches the lists with probability
tending to zero. -/
theorem stable_lists_fail (h : Growing n d u) (hS : StableRegion n d r u) (S : Search n d r)
    (hst : Stable S.μ S.run) {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν]
    {Y : ∀ k, Mat (n k) r} (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ENNReal.ofReal c < ⨅ μ ∈ region r u, Winf μ ν) :
    Tendsto (fun k => S.law k {x | Winf (rowLaw (S.rows k x)) (rowLaw (Y k)) ≤ ENNReal.ofReal c})
      atTop (𝓝 0) :=
  confined_lists h.pos (hS.confined S hst) hY hc0 hc

end Band
