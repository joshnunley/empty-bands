import Compact
import RowCorrection
import Learn

/-! The steps of Theorem 3 for unrestricted search that hold for any set `𝓤` of laws with two
properties: every weak limit point of projections belongs to `𝓤` almost surely, and every law in
`𝓤` is approached in quadratic distance. `WideLists` applies them to the region of the paper. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

variable {r : ℕ}

/-- The law of the rows as a probability law. -/
def rowProb {n : ℕ} (hn : 0 < n) (Y : Mat n r) : ProbabilityMeasure (Fin r → ℝ) :=
  ⟨rowLaw Y, rowLaw_prob hn Y⟩

/-- **Theorem 3, lower bound for unrestricted search.** If every weak limit point of projections of
the data belongs to `𝓤` almost surely, then below the least distance `W∞` from `ν` to `𝓤`, almost
surely, no frame matches the lists for any large size. -/
theorem search_apart {𝓤 : Set (Measure (Fin r → ℝ))} {n d : ℕ → ℕ} (hn : ∀ k, 0 < n k)
    (hrd : ∀ k, r ≤ d k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ∀ k, Ω → Mat (n k) (d k)}
    (hlim : ∀ᵐ ω ∂P, ∀ Q : ∀ k, Mat (d k) r, (∀ k, Frame (Q k)) →
      ∀ μ : ProbabilityMeasure (Fin r → ℝ),
        MapClusterPt μ atTop (fun k => rowProb (hn k) (X k ω * Q k)) → (μ : Measure _) ∈ 𝓤)
    {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ENNReal.ofReal c < ⨅ μ ∈ 𝓤, Winf μ ν) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ Q : Mat (d k) r, Frame Q →
      ¬ Winf (rowLaw (X k ω * Q)) (rowLaw (Y k)) ≤ ENNReal.ofReal c := by
  have hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞ := by
    obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hY) (ENNReal.ofReal 1) (by simp)).exists
    exact moment_of_near (hn k) two_pos
      (hk.trans_lt ((ENNReal.ofReal_lt_ofReal_iff two_pos).2 (by norm_num)))
  filter_upwards [hlim] with ω hω
  by_contra hno
  have h1 : ∃ᶠ k in atTop, ∃ Q : Mat (d k) r, Frame Q ∧
      Winf (rowLaw (X k ω * Q)) (rowLaw (Y k)) ≤ ENNReal.ofReal c := by
    refine fun h => hno (h.mono fun k hk Q hQ hW => hk ⟨Q, hQ, hW⟩)
  have h2 : ∀ j : ℕ, ∃ᶠ k in atTop, (∃ Q : Mat (d k) r, Frame Q ∧
      Winf (rowLaw (X k ω * Q)) (rowLaw (Y k)) ≤ ENNReal.ofReal c) ∧
        W2 (rowLaw (Y k)) ν < ENNReal.ofReal (1 / ((j : ℝ) + 1)) := fun j =>
    h1.and_eventually (hY.eventually_lt_const (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨φ, hφ, h3⟩ := extraction_forall_of_frequently h2
  -- frames for all sizes
  classical
  let Q : ∀ k, Mat (d k) r := fun k =>
    if h : ∃ Q : Mat (d k) r, Frame Q ∧
      Winf (rowLaw (X k ω * Q)) (rowLaw (Y k)) ≤ ENNReal.ofReal c then h.choose
    else sel (Fin.castLE (hrd k))
  have hQ : ∀ k, Frame (Q k) := fun k => by
    by_cases h : ∃ Q : Mat (d k) r, Frame Q ∧
      Winf (rowLaw (X k ω * Q)) (rowLaw (Y k)) ≤ ENNReal.ofReal c
    · simp only [Q, dif_pos h]; exact h.choose_spec.1
    · simp only [Q, dif_neg h]; exact sel_gram (Fin.castLE_injective (hrd k))
  have hQ2 : ∀ j, Winf (rowLaw (X (φ j) ω * Q (φ j))) (rowLaw (Y (φ j))) ≤ ENNReal.ofReal c :=
    fun j => by simp only [Q, dif_pos (h3 j).1]; exact (h3 j).1.choose_spec.2
  have h4 : ∀ j : ℕ, ∃ γ : ProbabilityMeasure ((Fin r → ℝ) × (Fin r → ℝ)),
      (γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst =
        rowLaw (X (φ j) ω * Q (φ j)) ∧
      W2 ((γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.snd) ν <
        ENNReal.ofReal (1 / ((j : ℝ) + 1)) ∧
      ∀ᵐ p ∂(γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))),
        √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ c + 1 / ((j : ℝ) + 1) := by
    intro j
    have h5 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨γ, g1, g2, g3⟩ := Winf_lt ((hQ2 j).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by positivity : 0 < c + 1 / ((j : ℝ) + 1))).2 (by linarith)))
    exact ⟨⟨γ, coupling_prob (hn _) g1⟩, g1, by
      rw [ProbabilityMeasure.coe_mk, g2]; exact (h3 j).2, g3⟩
  choose γ g1 g2 g3 using h4
  obtain ⟨ρ, hρ, e2, e3, -⟩ := limit_coupling (ν := ⟨ν, inferInstance⟩) hν g2 g3
  have t1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous γ ρ hρ continuous_fst
  have hl : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have t2 : Tendsto ((fun k => rowProb (hn k) (X k ω * Q k)) ∘ φ) (hyperfilter ℕ)
      (𝓝 (ρ.map continuous_fst.aemeasurable)) :=
    t1.congr fun j => Subtype.ext (g1 j)
  have t3 := hω Q hQ _ (MapClusterPt.of_comp (hφ.tendsto_atTop.mono_left hl) t2.mapClusterPt)
  exact absurd (hc.trans_le (iInf₂_le _ t3)) (not_lt.2 (Winf_le rfl e2 e3))

/-- **Theorem 3, upper bound for unrestricted search.** If every law in `𝓤` is approached by
projections of the Gaussian data, then every tolerance above the least distance `W∞` from `ν` to
`𝓤` is reached by some frame, with probability tending to one. -/
theorem search_fit {𝓤 : Set (Measure (Fin r → ℝ))} {u : ℝ} (hu : 0 < u) {n d : ℕ → ℕ}
    (h : Growing n d u)
    (hatt : ∀ μ ∈ 𝓤, ∀ ε > 0, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ¬ ∃ Q : Mat (d k) r, Frame Q ∧ W2 (rowLaw (X * Q)) μ < ENNReal.ofReal ε}) atTop (𝓝 0))
    {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc : ⨅ μ ∈ 𝓤, Winf μ ν < ENNReal.ofReal c) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ ∃ Q : Mat (d k) r, Frame Q ∧
      Winf (rowLaw (X * Q)) (rowLaw (Y k)) ≤ ENNReal.ofReal c}) atTop (𝓝 0) := by
  obtain ⟨c', hc'0, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  have hc0 : 0 < c := ENNReal.ofReal_pos.1 (bot_le.trans_lt hc2)
  have hcc : c' < c := (ENNReal.ofReal_lt_ofReal_iff hc0).1 hc2
  simp only [iInf_lt_iff] at hc1
  obtain ⟨μ, hμ, hd⟩ := hc1
  -- the law `μ` is close to the law of some rows
  obtain ⟨k₀, M₀, hM₀⟩ : ∃ k, ∃ M : Mat (n k) r, W2 (rowLaw M) μ < ENNReal.ofReal 1 := by
    obtain ⟨k, hk⟩ := ((hatt μ hμ 1 one_pos).eventually_lt_const zero_lt_one).exists
    by_contra hno
    push Not at hno
    refine absurd hk (not_lt.2 ?_)
    have h1 : {X : Mat (n k) (d k) | ¬ ∃ Q : Mat (d k) r, Frame Q ∧
        W2 (rowLaw (X * Q)) μ < ENNReal.ofReal 1} = Set.univ :=
      Set.eq_univ_of_forall fun X ⟨Q, _, hQ⟩ => absurd hQ (not_lt.2 (hno k _))
    rw [h1, measure_univ]
  have hμm := moment_of_near (h.pos k₀) one_pos hM₀
  have hμP : IsProbabilityMeasure μ := by
    obtain ⟨γ, g1, g2, -⟩ := exists_cost hM₀
    have := coupling_prob (h.pos k₀) g1
    rw [← g2]
    exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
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
    rwa [← h1, lintegral_map measurable_len.ennreal_ofReal measurable_fst] at hμm)
  have m2 : MemLp Prod.snd 2 π := memLp_of_len measurable_snd (by
    rwa [← h2, lintegral_map measurable_len.ennreal_ofReal measurable_snd] at hν)
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 (growing_points h hu)
  obtain ⟨Z, hZ1, hZ2⟩ := exists_lists h3 m1 m2 h.pos hn (Y := Y) (by rwa [h2])
  rw [h1] at hZ2
  obtain ⟨T, -, hTp, hTc⟩ := exists_targets h.pos hZ2
  -- the correction of all rows
  set a := (c - c') / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  obtain ⟨c₀, C, κ, hc₀, hC, hκ, hcor⟩ := row_correction hu
  obtain ⟨η, hη, ε₀, hε₀, hen⟩ := energy_small hμm hc₀
  obtain ⟨δ, γ, K, hδ, hγ, hK, hprob⟩ := hcor a η ha0 hη
  obtain ⟨ε₁, hε₁, hcl⟩ := hTc (min δ ε₀) (lt_min hδ hε₀)
  have hbad := vanish_of_exp hu hκ h (B := fun n d => {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K})
    hprob
  have hsum := (hatt μ hμ (min ε₀ ε₁) (lt_min hε₀ hε₁)).add hbad
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hcl] with k hk
  refine (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  by_contra hno
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
  obtain ⟨⟨Q, hQ, hW⟩, h5⟩ := hno
  have h6 := hk _ (hW.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have hq : (0 : ℝ) ≤ √(n k) := Real.sqrt_nonneg _
  obtain ⟨h7, h8, -⟩ := h5 r (T k (X * Q)) Q hQ
    (hen (n k) (h.pos k) _ _ (hW.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
      (h6.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq)))
    (h6.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq))
    ⌈K * (Real.log (n k) + 1)⌉₊ (Nat.le_ceil _)
  refine hX ⟨_, h7, ?_⟩
  set A := X * correct X (T k (X * Q)) a γ Q ⌈K * (Real.log (n k) + 1)⌉₊ with hA
  obtain ⟨σ, hσ⟩ := hTp k (X * Q)
  refine Winf_rows σ fun i => ?_
  have e1 : A i - Y k (σ i) = (A i - T k (X * Q) i) + (Z k (σ i) - Y k (σ i)) := by
    rw [hσ i]; abel
  rw [e1]
  refine (len_add_le _ _).trans ?_
  have e2 : √((A i - T k (X * Q) i) ⬝ᵥ (A i - T k (X * Q) i)) ≤ c - c' := by
    have h9 := h8 i
    have h10 : (A i - T k (X * Q) i) ⬝ᵥ (A i - T k (X * Q) i) =
        ‖row (A - T k (X * Q)) i‖ ^ 2 := by
      rw [row_sq]; exact Finset.sum_congr rfl fun j _ => (sq _).symm
    rw [h10, Real.sqrt_sq (norm_nonneg _)]
    linarith
  linarith [hZ1 k (σ i)]

end Band
