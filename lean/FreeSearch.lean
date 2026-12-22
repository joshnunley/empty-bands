import FreeHeight
import Success
import Wide

/-! Unrestricted search on both sides of the height, from two facts about the projections of
Gaussian data: every law in the region is approached in quadratic distance, and every weak limit
point of projections belongs to the region. `FreeCapacity` applies this with proofs of both. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : Motion P)

omit [IsProbabilityMeasure P] in
/-- The region for unrestricted search, as a set of laws of rows with one entry. -/
def Motion.search (M : Motion P) (u : ℝ) : Set (Measure (Fin 1 → ℝ)) :=
  {μ | μ.map (fun x => x 0) ∈ M.free u}

/-- Some frame has all projections outside the band. -/
def Wins (a : ℝ) {n d : ℕ} (X : Mat n d) : Prop :=
  ∃ Q : Mat d 1, Frame Q ∧ Clears a (X * Q)

/-! ### Comparison with the first model -/

lemma feasible_closed (a : ℝ) (n d : ℕ) :
    IsClosed {X : Fin n → EuclideanSpace ℝ (Fin d) | Feasible a X} := by
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (Fin n → EuclideanSpace ℝ (Fin d))) :=
    {p | ∀ i, a ≤ |inner ℝ (p.2 i) (p.1 : EuclideanSpace ℝ (Fin d))|}
  have hS : IsClosed S := by
    have e : S = ⋂ i, {p | a ≤ |inner ℝ (p.2 i) (p.1 : EuclideanSpace ℝ (Fin d))|} := by
      ext p; simp [S]
    rw [e]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  have h := isClosedMap_snd_of_compactSpace S hS
  convert h using 1
  ext X
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨(⟨q, by simpa using hq⟩, X), h, rfl⟩
  · rintro ⟨⟨q, X'⟩, h, rfl⟩
    exact ⟨q, by simp, h⟩

/-- Rows as vectors of Euclidean space. -/
def rowsEquiv (n d : ℕ) : Mat n d ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin d)) :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin d → ℝ)

lemma sample_rows (n d : ℕ) : (gmat (Fin n) (Fin d)).map (rowsEquiv n d) = sample n d := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => gv (Fin d))
    (f := fun _ => (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
    (fun _ => by fun_prop)
  rw [sample, gmat, gm]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · congr 1; funext _; exact map_pi_eq_stdGaussian

lemma feasible_iff {a : ℝ} {n d : ℕ} (X : Mat n d) : Feasible a (rowsEquiv n d X) ↔ Wins a X := by
  have key : ∀ (q : EuclideanSpace ℝ (Fin d)) (i : Fin n),
      inner ℝ (rowsEquiv n d X i) q = (X * (Matrix.of fun j _ => q j : Mat d 1)) i 0 := fun q i => by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hf : ∀ q : EuclideanSpace ℝ (Fin d), Frame (Matrix.of fun j _ => q j : Mat d 1) ↔ ‖q‖ = 1 := fun q => by
    have h1 : ‖q‖ ^ 2 = ∑ j, q j * q j := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun j _ => sq _
    have h2 : ‖q‖ = 1 ↔ ‖q‖ ^ 2 = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg q) two_ne_zero).symm
    rw [h2, h1]
    unfold Frame gram
    rw [← Matrix.ext_iff]
    simp [Fin.forall_fin_one, Matrix.mul_apply]
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨_, (hf q).2 hq, fun i => by rw [← key]; exact h i⟩
  · rintro ⟨Q, hQ, h⟩
    have e : Q = Matrix.of fun j _ => (WithLp.toLp 2 fun j => Q j 0 : EuclideanSpace ℝ (Fin d)) j := by
      funext j i; rw [Subsingleton.elim i 0]; rfl
    refine ⟨WithLp.toLp 2 fun j => Q j 0, (hf _).1 (e ▸ hQ), fun i => ?_⟩
    rw [key, ← e]; exact h i

lemma wins_measurable (a : ℝ) (n d : ℕ) : MeasurableSet {X : Mat n d | Wins a X} := by
  have h := (rowsEquiv n d).measurable (feasible_closed a n d).measurableSet
  have e : {X : Mat n d | Wins a X} = rowsEquiv n d ⁻¹' {X | Feasible a X} := by
    ext X; exact (feasible_iff X).symm
  rw [e]; exact h

/-- The probability of success in terms of matrices. -/
lemma success_eq (a : ℝ) (n d : ℕ) :
    success a n d = (gmat (Fin n) (Fin d)).real {X | Wins a X} := by
  rw [success, ← sample_rows, measureReal_def, measureReal_def, MeasurableEquiv.map_apply]
  congr 2
  ext X; exact feasible_iff X

/-! ### Success above the height -/

theorem Motion.search_wins {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hh : M.height a < ENNReal.ofReal (u ^ 2)) {n d : ℕ → ℕ} (h : Growing n d u)
    (hatt : ∀ μ ∈ M.search u, ∀ ε > 0, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ¬ ∃ Q : Mat (d k) 1, Frame Q ∧ W2 (rowLaw (X * Q)) μ < ENNReal.ofReal ε}) atTop (𝓝 0)) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Wins a X}) atTop (𝓝 0) := by
  obtain ⟨θ, hθ, ν, hν, hout⟩ := M.free_wider hu hh
  set a' := (1 + θ) * a with ha'
  have hs : Measurable fun (x : ℝ) (_ : Fin 1) => x := by fun_prop
  set μ : Measure (Fin 1 → ℝ) := ν.map fun x _ => x with hμd
  have hμ : μ ∈ M.search u := by
    change μ.map _ ∈ M.free u
    rw [hμd, Measure.map_map (measurable_pi_apply 0) hs]
    have e : ((fun x : Fin 1 → ℝ => x 0) ∘ fun (x : ℝ) (_ : Fin 1) => x) = id := rfl
    rwa [e, Measure.map_id]
  have hout' : ∀ᵐ x ∂μ, a' ≤ |x 0| := by
    rw [hμd, ae_map_iff hs.aemeasurable (measurableSet_le measurable_const (by fun_prop))]
    exact hout
  obtain ⟨k₀, M₀, hM₀⟩ : ∃ k, ∃ M : Mat (n k) 1, W2 (rowLaw M) μ < ENNReal.ofReal 1 := by
    obtain ⟨k, hk⟩ := ((hatt μ hμ 1 one_pos).eventually_lt_const zero_lt_one).exists
    by_contra hno
    push Not at hno
    refine absurd hk (not_lt.2 ?_)
    have h1 : {X : Mat (n k) (d k) | ¬ ∃ Q : Mat (d k) 1, Frame Q ∧
        W2 (rowLaw (X * Q)) μ < ENNReal.ofReal 1} = Set.univ :=
      Set.eq_univ_of_forall fun X ⟨Q, _, hQ⟩ => absurd hQ (not_lt.2 (hno k _))
    rw [h1, measure_univ]
  have hμm := moment_of_near (h.pos k₀) one_pos hM₀
  have hb : 0 < θ * a / 2 := by positivity
  obtain ⟨c₀, C, κ, hc₀, hC, hκ, hcor⟩ := row_correction hu
  obtain ⟨η, hη, ε₀, hε₀, hen⟩ := energy_small hμm hc₀
  obtain ⟨δ, γ, K, hδ, hγ, hK, hprob⟩ := hcor _ η hb hη
  have hbad := vanish_of_exp hu hκ h
    (B := fun n d => {X | ¬ ∀ r, Corrects X r (θ * a / 2) η c₀ δ γ C K}) hprob
  have hε₁ : 0 < min δ ε₀ := lt_min hδ hε₀
  have hsum := (hatt μ hμ _ hε₁).add hbad
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) fun k => (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  by_contra hno
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
  obtain ⟨⟨Q, hQ, hW⟩, h5⟩ := hno
  have h6 := targets_close hε₁ (h.pos k) hout' hW
  have hq : (0 : ℝ) ≤ √(n k) := Real.sqrt_nonneg _
  obtain ⟨h7, h8, -⟩ := h5 1 (targets a' (X * Q)) Q hQ
    (hen (n k) (h.pos k) _ _ (hW.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      (h6.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq)))
    (h6.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq))
    ⌈K * (Real.log (n k) + 1)⌉₊ (Nat.le_ceil _)
  refine hX ⟨_, h7, fun i => ?_⟩
  set A := X * correct X (targets a' (X * Q)) (θ * a / 2) γ Q ⌈K * (Real.log (n k) + 1)⌉₊
  have h2 := h8 i
  have h3 : |A i 0 - targets a' (X * Q) i 0| ≤ θ * a := by
    have h4 : ‖row (A - targets a' (X * Q)) i‖ = |A i 0 - targets a' (X * Q) i 0| := by
      rw [row, EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [← h4]; linarith
  have h9 : a' ≤ |targets a' (X * Q) i 0| := clear_out a' _
  have h10 := abs_sub_abs_le_abs_sub (targets a' (X * Q) i 0) (A i 0)
  rw [abs_sub_comm] at h10
  have h11 : a' = a + θ * a := by rw [ha']; ring
  linarith

/-! ### Failure below the height -/

/-- Events that keep a probability happen infinitely often together, with any almost sure event. -/
lemma exists_often {Ω' : Type*} [MeasurableSpace Ω'] {R : Measure Ω'} [IsProbabilityMeasure R]
    {G : ℕ → Set Ω'} (hG : ∀ k, MeasurableSet (G k)) {δ : ℝ≥0∞} (hδ : 0 < δ)
    (h : ∃ᶠ k in atTop, δ ≤ R (G k)) {q : Ω' → Prop} (hq : ∀ᵐ ω ∂R, q ω) :
    ∃ ω, q ω ∧ ∃ᶠ k in atTop, ω ∈ G k := by
  let A : ℕ → Set Ω' := fun N => ⋃ k ≥ N, G k
  have hA : ∀ N, MeasurableSet (A N) := fun N =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hG k
  have hanti : Antitone A := fun N N' hN => iUnion_mono fun k =>
    iUnion_mono' fun hk => ⟨hN.trans hk, subset_rfl⟩
  have h1 := tendsto_measure_iInter_atTop (μ := R) (fun N => (hA N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h2 : δ ≤ R (⋂ N, A N) := ge_of_tendsto' h1 fun N => by
    obtain ⟨k, hk, hk'⟩ := frequently_atTop.1 h N
    exact hk'.trans (measure_mono (subset_iUnion₂_of_subset k hk subset_rfl))
  have h3 : R (⋂ N, A N) ≠ 0 := (hδ.trans_le h2).ne'
  obtain ⟨ω, h4, h5⟩ := ((frequently_ae_mem_iff.2 h3).and_eventually hq).exists
  refine ⟨ω, h5, frequently_atTop.2 fun N => ?_⟩
  have h6 := mem_iInter.1 h4 N
  simp only [A, mem_iUnion] at h6
  obtain ⟨k, hk, hk'⟩ := h6
  exact ⟨k, hk, hk'⟩

theorem Motion.search_loses {a u : ℝ} (hu : 0 < u) (hh : ENNReal.ofReal (u ^ 2) < M.height a)
    {n d : ℕ → ℕ} (h : Growing n d u) (hd : ∀ k, 0 < d k) {Ω' : Type*} [MeasurableSpace Ω']
    {R : Measure Ω'} [IsProbabilityMeasure R] {X : ∀ k, Ω' → Mat (n k) (d k)}
    (hX : ∀ k, Measurable (X k)) (hlaw : ∀ k, R.map (X k) = gmat (Fin (n k)) (Fin (d k)))
    (hlim : ∀ᵐ ω ∂R, ∀ Q : ∀ k, Mat (d k) 1, (∀ k, Frame (Q k)) →
      ∀ μ : ProbabilityMeasure (Fin 1 → ℝ),
        MapClusterPt μ atTop (fun k => rowProb (h.pos k) (X k ω * Q k)) →
          (μ : Measure _) ∈ M.search u) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | Wins a X}) atTop (𝓝 0) := by
  by_contra hno
  rw [ENNReal.tendsto_nhds_zero] at hno
  push Not at hno
  obtain ⟨δ, hδ, hf⟩ := hno
  obtain ⟨L, c, η, κ, hc, hcL, hη, hκ, hev⟩ := tame_event hu
  have hL : 0 < L := hc.trans_le hcL
  have hbad := vanish_of_exp hu hκ h
    (B := fun n d => {X | ¬ Tame ((√n)⁻¹ • X) L c (η * n)}) hev
  set δ' := min δ 1 with hδ'
  have hδ0 : 0 < δ' := lt_min hδ one_pos
  have hδt : δ' ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  let B : ∀ k, Set (Mat (n k) (d k)) := fun k =>
    toMeasurable (gmat (Fin (n k)) (Fin (d k))) {X | ¬ Tame ((√(n k))⁻¹ • X) L c (η * n k)}
  let G : ∀ k, Set (Mat (n k) (d k)) := fun k => {X | Wins a X} \ B k
  have hGm : ∀ k, MeasurableSet (G k) := fun k =>
    (wins_measurable a _ _).diff (measurableSet_toMeasurable _ _)
  have h1 : ∃ᶠ k in atTop, δ' / 2 ≤ R (X k ⁻¹' G k) := by
    refine (hf.and_eventually (hbad.eventually_lt_const (ENNReal.half_pos hδ0.ne'))).mono
      fun k ⟨h2, h3⟩ => ?_
    rw [← Measure.map_apply (hX k) (hGm k), hlaw]
    have h4 : δ' ≤ gmat (Fin (n k)) (Fin (d k)) (G k) + δ' / 2 := by
      calc δ' ≤ gmat (Fin (n k)) (Fin (d k)) {X | Wins a X} := (min_le_left _ _).trans h2.le
        _ ≤ gmat (Fin (n k)) (Fin (d k)) (G k ∪ B k) :=
            measure_mono fun x hx => by
              by_cases hB : x ∈ B k
              · exact Or.inr hB
              · exact Or.inl ⟨hx, hB⟩
        _ ≤ _ := (measure_union_le _ _).trans (add_le_add_right
            ((measure_toMeasurable _).trans_le h3.le) _)
    rw [← ENNReal.sub_half hδt]
    exact tsub_le_iff_right.2 h4
  obtain ⟨ω, hω, h2⟩ := exists_often (fun k => hX k (hGm k)) (ENNReal.half_pos hδ0.ne') h1 hlim
  obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop h2
  classical
  let Q : ∀ k, Mat (d k) 1 := fun k =>
    if h : Wins a (X k ω) then h.choose else sel (Fin.castLE (hd k))
  have hQ : ∀ k, Frame (Q k) := fun k => by
    by_cases h : Wins a (X k ω)
    · simp only [Q, dif_pos h]; exact h.choose_spec.1
    · simp only [Q, dif_neg h]; exact sel_gram (Fin.castLE_injective (hd k))
  have hQ2 : ∀ j, Clears a (X (φ j) ω * Q (φ j)) := fun j => by
    have h4 : Wins a (X (φ j) ω) := (h3 j).1
    simp only [Q, dif_pos h4]; exact h4.choose_spec.2
  have hT : ∀ j, Tame ((√(n (φ j)))⁻¹ • X (φ j) ω) L c (η * n (φ j)) := fun j => by
    by_contra h4
    exact (h3 j).2 (subset_toMeasurable _ _ h4)
  let γ : ℕ → ProbabilityMeasure (Fin 1 → ℝ) := fun j =>
    rowProb (h.pos (φ j)) (X (φ j) ω * Q (φ j))
  have hint : ∀ j (f : (Fin 1 → ℝ) → ℝ), Integrable f (γ j : Measure (Fin 1 → ℝ)) := fun j f => by
    have := unif_prob (h.pos (φ j))
    change Integrable f ((unif (n (φ j))).map fun i => (X (φ j) ω * Q (φ j)) i)
    have hfin : ((unif (n (φ j))).map fun i => (X (φ j) ω * Q (φ j)) i)
        (range fun i => (X (φ j) ω * Q (φ j)) i)ᶜ = 0 := by
      rw [Measure.map_apply (measurable_of_countable _) (finite_range _).measurableSet.compl]
      convert measure_empty (μ := unif (n (φ j)))
      ext i; simp
    have h5 : IntegrableOn f (range fun i => (X (φ j) ω * Q (φ j)) i)
        ((unif (n (φ j))).map fun i => (X (φ j) ω * Q (φ j)) i) :=
      IntegrableOn.of_finite (finite_range _)
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (by exact mem_ae_iff.2 hfin)] at h5
    exact h5
  have hbound : ∀ j, ∫ x, ‖x‖ ^ 2 ∂(γ j : Measure (Fin 1 → ℝ)) ≤ L ^ 2 := by
    intro j
    have hn : (0 : ℝ) < n (φ j) := by exact_mod_cast h.pos (φ j)
    change ∫ x, ‖x‖ ^ 2 ∂((unif (n (φ j))).map fun i => (X (φ j) ω * Q (φ j)) i) ≤ _
    rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop), integral_unif]
    have h4 := (hT j).upper fun l => Q (φ j) l 0
    have h5 : ∑ l, Q (φ j) l 0 ^ 2 = 1 := by
      have h6 := congrFun (congrFun (hQ (φ j)) 0) 0
      rw [gram, Matrix.mul_apply, Matrix.one_apply_eq] at h6
      rw [← h6]; exact Finset.sum_congr rfl fun l _ => sq _
    rw [h5, mul_one] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h7 : ‖(X (φ j) ω * Q (φ j)) i‖ ^ 2 = (X (φ j) ω * Q (φ j)) i 0 ^ 2 := by
      rw [Pi.norm_def]; simp
    have h8 : (((√(n (φ j)))⁻¹ • X (φ j) ω) *ᵥ fun l => Q (φ j) l 0) i =
        (√(n (φ j)))⁻¹ * (X (φ j) ω * Q (φ j)) i 0 := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; rfl
    rw [h7, h8, mul_pow, inv_pow, Real.sq_sqrt hn.le]
  have hl : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨ρ, hρ⟩ := limit_exists (hyperfilter ℕ) (κ := γ) (fun j => hint j _) hbound
  have h4 := hω Q hQ ρ (MapClusterPt.of_comp (hφ.tendsto_atTop.mono_left hl)
    (Tendsto.mapClusterPt (by exact hρ)))
  have hopen : IsOpen {x : Fin 1 → ℝ | |x 0| < a} := isOpen_lt (by fun_prop) continuous_const
  have h5 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ hopen
  have h6 : ∀ j, (γ j : Measure (Fin 1 → ℝ)) {x | |x 0| < a} = 0 := fun j => by
    have h7 := (hQ2 j).law
    rw [ae_iff] at h7
    simp only [not_le] at h7
    exact h7
  simp only [h6, liminf_const] at h5
  have h8 : ∀ᵐ x ∂(ρ : Measure (Fin 1 → ℝ)), a ≤ |x 0| := by
    rw [ae_iff]; simp only [not_le]; exact le_antisymm h5 bot_le
  refine absurd ((M.free_price hu).1 ⟨_, h4, ?_⟩) (not_le.2 hh)
  exact (ae_map_iff (measurable_pi_apply 0).aemeasurable
    (measurableSet_le measurable_const (by fun_prop))).2 h8

end Band
