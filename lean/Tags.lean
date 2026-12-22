import Seeded
import Sway

/-! Fixed uniform entries for the rows of a random array. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

local notation "I" => unitInterval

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

/-- One choice of the seeds suits all tolerances, when the bad events grow as the tolerance falls. -/
lemma choose_seeds {Ω E : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] [∀ k, MeasurableSpace (E k)]
    {V : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (V k)] {P : ∀ k, Measure (E k)}
    [∀ k, IsProbabilityMeasure (P k)] {B : ∀ k, ℝ → Set (E k × Ω k)}
    (hB : ∀ k δ, 0 < δ → MeasurableSet (B k δ)) (hmono : ∀ k δ δ', δ ≤ δ' → B k δ' ⊆ B k δ)
    (h : ∀ δ > 0, Tendsto (fun k => (P k).prod (V k) (B k δ)) atTop (𝓝 0)) :
    ∃ ω : ∀ k, Ω k, ∀ δ > 0, Tendsto (fun k => P k {x | (x, ω k) ∈ B k δ}) atTop (𝓝 0) := by
  let f : ∀ k, Ω k → ℝ≥0∞ := fun k ω => ⨅ i : ℕ,
    max (ENNReal.ofReal (1 / ((i : ℝ) + 1))) (P k {x | (x, ω) ∈ B k (1 / ((i : ℝ) + 1))})
  have hne : ∀ k, Nonempty (Ω k) := fun k => (V k).nonempty_of_neZero
  obtain ⟨ω, hω⟩ := choose_sequence (A := Ω) (f := f) (fun k => (hne k).some) fun η hη => by
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hη
      have hδ : 0 < 1 / ((i : ℝ) + 1) := by positivity
      filter_upwards [(h _ hδ).eventually_le_const (ENNReal.ofReal_pos.2 hη)] with k hk
      rw [Measure.prod_apply_symm (hB k _ hδ)] at hk
      obtain ⟨ω, hω⟩ := exists_le_lintegral (μ := V k)
        (measurable_measure_prodMk_right (μ := P k) (hB k _ hδ)).aemeasurable
      exact ⟨ω, (iInf_le _ i).trans (max_le (ENNReal.ofReal_le_ofReal hi.le) (hω.trans hk))⟩
  refine ⟨ω, fun δ hδ => ENNReal.tendsto_nhds_zero.2 fun η hη => ?_⟩
  filter_upwards [hω.eventually_lt_const (lt_min (ENNReal.ofReal_pos.2 hδ) hη)] with k hk
  obtain ⟨i, hi⟩ := iInf_lt_iff.1 hk
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hi
  have h3 : 1 / ((i : ℝ) + 1) < δ :=
    (ENNReal.ofReal_lt_ofReal_iff hδ).1 (h1.trans_le (min_le_left _ _))
  have h4 : {x | (x, ω k) ∈ B k δ} ⊆ {x | (x, ω k) ∈ B k (1 / ((i : ℝ) + 1))} :=
    fun x hx => hmono k _ _ h3.le hx
  exact (measure_mono h4).trans (h2.trans_le (min_le_right _ _)).le

lemma measurableSet_typical {r n : ℕ} (hn : 0 < n) (ν' : Measure (Fin r → ℝ)) (δ : ℝ) :
    MeasurableSet {x : Mat n r × (Fin n → I) | Typical x.2 ν' δ x.1} := by
  have h1 := measurableSet_far (r := r) hn {ν'} (ENNReal.ofReal δ)
  have h2 := measurableSet_far (r := r + 1) hn {tagLaw ν'} (ENNReal.ofReal δ)
  have e : {x : Mat n r × (Fin n → I) | Typical x.2 ν' δ x.1} =
      (Prod.fst ⁻¹' {Y : Fin n → Fin r → ℝ | ENNReal.ofReal δ ≤ distW2 (rowLaw Y) {ν'}})ᶜ ∩
        ((fun x : Mat n r × (Fin n → I) => tagged x.1 x.2) ⁻¹'
          {Y : Fin n → Fin (r + 1) → ℝ | ENNReal.ofReal δ ≤ distW2 (rowLaw Y) {tagLaw ν'}})ᶜ := by
    ext x
    simp only [Typical, distW2, iInf_singleton, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨not_le.2 h.1, not_le.2 h.2⟩, fun h => ⟨not_le.1 h.1, not_le.1 h.2⟩⟩
  rw [e]
  exact (measurable_fst h1).compl.inter (measurable_tagged h2).compl

/-- **Fixed entries.** If the row laws of random arrays tend to `ν'`, then for some fixed choice of
the uniform entries the arrays are typical with probability tending to one. -/
theorem fixed_typical {r : ℕ} {n d : ℕ → ℕ} (hn0 : ∀ k, 0 < n k) (hn : Tendsto n atTop atTop)
    {ν' : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν']
    (h1 : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν' ≠ ∞) {M : ∀ k, Mat (n k) (d k) → Mat (n k) r}
    (hM : ∀ k, Measurable (M k)) (hlim : ∀ e > 0, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ENNReal.ofReal e ≤ W2 (rowLaw (M k X)) ν'}) atTop (𝓝 0)) :
    ∃ U : ∀ k, Fin (n k) → I, ∀ δ > 0, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ¬ Typical (U k) ν' δ (M k X)}) atTop (𝓝 0) := by
  refine choose_seeds (V := fun k => seeds (n k)) (P := fun k => gmat (Fin (n k)) (Fin (d k)))
    (B := fun k δ => {x | ¬ Typical x.2 ν' δ (M k x.1)}) (fun k δ _ => ?_)
    (fun k δ δ' hd x hx hno => hx (hno.mono hd)) fun δ hδ => ?_
  · exact (((hM k).comp measurable_fst).prodMk measurable_snd
      (measurableSet_typical (hn0 k) ν' δ)).compl
  · refine ENNReal.tendsto_nhds_zero.2 fun θ hθ => ?_
    have hθ2 : 0 < θ / 2 := ENNReal.div_pos hθ.ne' (by norm_num)
    obtain ⟨ε, hε, h2⟩ := fresh_typical h1 hδ hθ2
    filter_upwards [hn.eventually h2, (ENNReal.tendsto_nhds_zero.1 (hlim ε hε)) _ hθ2]
      with k k1 k2
    refine (seeded_bad (((hM k).comp measurable_fst).prodMk measurable_snd
      (measurableSet_typical (hn0 k) ν' δ)).compl
      (B := {X | ENNReal.ofReal ε ≤ W2 (rowLaw (M k X)) ν'}) (θ := θ / 2)
      fun X hX => k1 (M k X) (not_le.1 hX)).trans ?_
    exact (add_le_add k2 le_rfl).trans (ENNReal.add_halves θ).le

/-- Limits of row laws have a finite second moment. -/
lemma limit_moment {r : ℕ} {n d : ℕ → ℕ} (hn0 : ∀ k, 0 < n k) {ν' : Measure (Fin r → ℝ)}
    {M : ∀ k, Mat (n k) (d k) → Mat (n k) r}
    (hlim : ∀ e > 0, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ENNReal.ofReal e ≤ W2 (rowLaw (M k X)) ν'}) atTop (𝓝 0)) :
    ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν' ≠ ∞ := by
  obtain ⟨k, hk⟩ := ((hlim 1 one_pos).eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨X, hX⟩ : ∃ X, ¬ ENNReal.ofReal 1 ≤ W2 (rowLaw (M k X)) ν' := by
    by_contra hno
    push Not at hno
    have h7 : {X | ENNReal.ofReal 1 ≤ W2 (rowLaw (M k X)) ν'} = Set.univ :=
      Set.eq_univ_of_forall hno
    rw [h7, measure_univ] at hk
    exact lt_irrefl _ hk
  exact moment_of_near (hn0 k) one_pos (not_le.1 hX)

end Band
