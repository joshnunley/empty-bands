import Caught

/-! Every law that passes the tests of all schedules is approached in quadratic distance by
projections of Gaussian data, with probability tending to one. Weak limits come from Theorem 7 of the
projection pursuit paper, and trimming a few rows gives convergence of the second moments. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix WithLp
open Projection.Law (Sched System Systems Joint gaussMatrix emp empP gau)
open scoped ENNReal
namespace Band
open Access (Growing rowLaw W2)
open Access.Exposure (gmat)

/-! ### Two facts about sequences of events -/

/-- Events that occur almost surely for all large indices have probability tending to one. No
measurability of the events is needed. -/
lemma sure_prob {E : Type*} [MeasurableSpace E] {R : Measure E} [IsProbabilityMeasure R]
    {T : ℕ → Type*} [∀ k, MeasurableSpace (T k)] {X : ∀ k, E → T k} (hX : ∀ k, Measurable (X k))
    {A : ∀ k, Set (T k)} (h : ∀ᵐ e ∂R, ∀ᶠ k in atTop, X k e ∈ A k) :
    Tendsto (fun k => R.map (X k) (A k)) atTop (𝓝 1) := by
  let G : ℕ → Set E := fun N => {e | ∀ k ≥ N, X k e ∈ A k}
  have hG : Monotone G := fun N N' hN e he k hk => he k (hN.trans hk)
  have h1 : R (⋃ N, G N) = 1 := by
    refine le_antisymm prob_le_one ?_
    have h2 : (⋃ N, G N) =ᵐ[R] univ := by
      refine eventuallyEq_univ.2 ?_
      filter_upwards [h] with e he
      obtain ⟨N, hN⟩ := eventually_atTop.1 he
      exact mem_iUnion.2 ⟨N, hN⟩
    rw [measure_congr h2, measure_univ]
  have h2 := tendsto_measure_iUnion_atTop (μ := R) hG
  rw [h1] at h2
  have hle : ∀ k, R.map (X k) (A k) ≤ 1 := fun k => by
    have := Measure.isProbabilityMeasure_map (μ := R) (hX k).aemeasurable
    exact prob_le_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun k => ?_) hle
  exact (measure_mono fun e he => he k le_rfl : R (G k) ≤ R (X k ⁻¹' A k)).trans
    (Measure.le_map_apply (hX k).aemeasurable _)

/-- The matrices with a frame that brings the row law near a given law form an open set. -/
lemma near_open {n d r : ℕ} (hn : 0 < n) (μ : Measure (Fin r → ℝ)) (ε : ℝ≥0∞) :
    IsOpen {X : Fin n → Fin d → ℝ | ∃ Q : Mat d r, Frame Q ∧ W2 (rowLaw (of X * Q)) μ < ε} := by
  refine isOpen_iff_mem_nhds.2 fun X₀ ⟨Q, hQ, h₀⟩ => ?_
  obtain ⟨δ, hδ, h2⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 h₀
  have hc : Continuous fun X : Fin n → Fin d → ℝ =>
      √((n : ℝ)⁻¹ * ∑ i, ((of X * Q) i - (of X₀ * Q) i) ⬝ᵥ ((of X * Q) i - (of X₀ * Q) i)) := by
    simp only [dotProduct, Pi.sub_apply, mul_apply, of_apply]
    fun_prop
  have h3 : ∀ᶠ X in 𝓝 X₀,
      √((n : ℝ)⁻¹ * ∑ i, ((of X * Q) i - (of X₀ * Q) i) ⬝ᵥ ((of X * Q) i - (of X₀ * Q) i)) < δ := by
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    simpa using hδ
  filter_upwards [h3] with X hX
  have := Access.rowLaw_prob hn (of X₀ * Q)
  refine ⟨Q, hQ, (Access.W2_triangle _ (rowLaw (of X₀ * Q)) μ).trans_lt (lt_of_le_of_lt ?_ h2)⟩
  rw [add_comm]
  refine add_le_add le_rfl ((Access.W2_rowLaw _ _ hn).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hX.le

/-! ### Laws that pass all tests -/

variable {r : ℕ}

/-- One segment with constant price one. -/
def flat (r : ℕ) : Sched r where
  m := 1
  a _ := 1
  lam _ := 0
  final := 1
  psd _ := PosSemidef.one
  sum := by simp
  nonneg _ := le_rfl
  mono := monotone_const
  pos := PosDef.one

variable (Z : Systems r (Measure.dirac (0 : ℝ)))

lemma flat_memLp : MemLp ((Z.sys (flat r)).B (flat r).m) 2 (Z.μ (flat r)) := by
  set Y := Z.sys (flat r)
  have hm : Measurable (Y.B (flat r).m) :=
    (Y.adapted _ (Nat.cast_nonneg _) le_rfl).mono (Y.F.le _) le_rfl
  have l := Y.law 0 (flat r).m le_rfl (Nat.cast_nonneg _) le_rfl
  rw [Y.start, sub_zero] at l
  have g : MemLp id 2 (gau ((flat r).cov (flat r).m - (flat r).cov 0)) := IsGaussian.memLp_two_id
  rw [← l] at g
  exact (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).1 g

include Z in
/-- A law that passes the test of the constant price is a probability measure with finite second
moment. -/
lemma pass_moment {u : ℝ} {κ : Measure (Joint ℝ r)}
    (h : (Z.sys (flat r)).least u κ ≤ ENNReal.ofReal (flat r).budget) :
    IsProbabilityMeasure κ ∧ ∫⁻ y, edist y 0 ^ 2 ∂κ ≠ ⊤ := by
  have h1 : (Z.sys (flat r)).least u κ < ⊤ := h.trans_lt ENNReal.ofReal_lt_top
  simp only [System.least, iInf_lt_iff] at h1
  obtain ⟨D, ⟨h2, h3, h4⟩, -⟩ := h1
  set Y := Z.sys (flat r)
  have hmark : MemLp Y.mark 2 (Z.μ (flat r)) := by
    have hm : Measurable Y.mark := Y.mark_meas.mono (Y.F.le _) le_rfl
    have g : MemLp id 2 (Measure.dirac (0 : ℝ)) := by
      refine MemLp.of_bound aestronglyMeasurable_id 0 ?_
      rw [ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)]; simp
    rw [← Y.mark_law] at g
    exact (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).1 g
  have hV : MemLp (fun ω => (toLp 2 (Y.mark ω, Y.B (flat r).m ω + u • D ω) : Joint ℝ r)) 2
      (Z.μ (flat r)) := memLp_prodLp_iff.2 ⟨hmark, (flat_memLp Z).add (h3.const_smul u)⟩
  have hκ : IsProbabilityMeasure κ := by
    rw [← h4]; exact Measure.isProbabilityMeasure_map hV.1.aemeasurable
  refine ⟨hκ, ?_⟩
  have g : MemLp id 2 κ := by
    rw [← h4]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hV.1.aemeasurable).2 hV
  have g2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).1 g.2
  refine (lt_of_le_of_lt (le_of_eq ?_) g2).ne
  refine lintegral_congr fun y => ?_
  rw [edist_zero_right]
  simp

include Z in
/-- **Every law that passes the tests of all schedules is approached.** -/
theorem approached [NeZero r] {u : ℝ} (hu : 0 < u) {n d : ℕ → ℕ} (h : Growing n d u)
    (hk : ∀ k, k ≤ n k) {μ : Measure (Fin r → ℝ)}
    (hμ : ∀ S, (Z.sys S).least u (μ.map asJoint) ≤ ENNReal.ofReal S.budget) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ ∃ Q : Mat (d k) r,
      Frame Q ∧ W2 (rowLaw (X * Q)) μ < ENNReal.ofReal ε}) atTop (𝓝 0) := by
  obtain ⟨hP, hmom⟩ := pass_moment Z (hμ (flat r))
  -- pass to sizes with room for a frame
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h.large.eventually_ge_atTop r)
  refine (tendsto_add_atTop_iff_nat K).1 ?_
  set n' : ℕ → ℕ := fun k => n (k + K) with hn'
  set d' : ℕ → ℕ := fun k => d (k + K) with hd'
  have hr : ∀ k, r ≤ d' k := fun k => hK _ (Nat.le_add_left K k)
  have hpos : ∀ k, 0 < n' k := fun k => h.pos _
  have hge : ∀ k, k ≤ n' k := fun k => (Nat.le_add_right k K).trans (hk _)
  have hg : Growing n' d' u := ⟨hpos, h.large.comp (tendsto_add_atTop_nat K),
    h.ratio.comp (tendsto_add_atTop_nat K)⟩
  have hne : ∀ k, NeZero (n' k) := fun k => ⟨(hpos k).ne'⟩
  -- the data on one space
  let R : Measure (∀ k, Fin (n' k) → Fin (d' k) → ℝ) :=
    Measure.infinitePi fun k => gaussMatrix (n' k) (d' k)
  let X : ∀ k, (∀ k, Fin (n' k) → Fin (d' k) → ℝ) → Fin (n' k) → Fin (d' k) → ℝ := fun k ω => ω k
  have hX : ∀ k, Measurable (X k) := fun k => measurable_pi_apply k
  have hlaw : ∀ k, R.map (X k) = gaussMatrix (n' k) (d' k) := fun k => Measure.infinitePi_map_eval _ k
  let ν : ProbabilityMeasure (Joint ℝ r) := ⟨μ.map asJoint, hP⟩
  have hn1 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) * k ≤ n' k :=
    Eventually.of_forall fun k => by rw [one_mul]; exact_mod_cast hge k
  have poss := laws_sure Z hu hg hge hr hX hlaw
  -- fits in every neighborhood, with high probability
  have fits : ∀ N ∈ 𝓝 ν, Tendsto (fun k => gaussMatrix (n' k) (d' k)
      {X | ∃ U : Matrix (Fin (d' k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ ∃ Q ∈ N,
        (Q : Measure (Joint ℝ r)) = emp (Projection.Law.sample (fun _ => (0 : ℝ)) U X)}) atTop (𝓝 1) := by
    intro N hN
    have h1 := sure_prob (R := R) hX (A := fun k => {X | ∃ U : Matrix (Fin (d' k)) (Fin r) ℝ,
      Uᵀ * U = 1 ∧ ∃ Q ∈ N, (Q : Measure (Joint ℝ r)) = emp (Projection.Law.sample (fun _ => (0 : ℝ)) U X)}) (by
        filter_upwards [poss] with ω hω
        obtain ⟨U, hU, hlim⟩ := ((hω ν).out 0 1).1 hμ
        filter_upwards [hlim hN] with k hk
        exact ⟨U k, hU k, _, hk, rfl⟩)
    simpa only [hlaw] using h1
  have hzero : ∀ {m : ℕ} [NeZero m], emp (fun _ : Fin m => (0 : ℝ)) = Measure.dirac 0 := by
    intro m _
    rw [emp, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      Projection.Law.card_inv_mul inferInstance, one_smul]
  have hself : Projection.Law.W2 (Measure.dirac (0 : ℝ)) (Measure.dirac 0) = 0 := by
    have h1 : Projection.Law.W2sq (Measure.dirac (0 : ℝ)) (Measure.dirac 0) ≤ 0 := by
      refine (Projection.Law.W2sq_le (π := Measure.dirac ((0 : ℝ), (0 : ℝ))) ⟨?_, ?_⟩).trans ?_
      · rw [Measure.map_dirac' measurable_fst]
      · rw [Measure.map_dirac' measurable_snd]
      · rw [lintegral_dirac]; simp
    rw [Projection.Law.W2, nonpos_iff_eq_zero.1 h1, ENNReal.zero_rpow_of_pos (by norm_num)]
  have trim := Projection.Law.trimming_frames (c := 1) one_pos hn1 (θ := fun k _ => (0 : ℝ))
    (ρ := Measure.dirac 0) (by rw [lintegral_dirac]; simp)
    (by simp only [hzero, hself]; exact tendsto_const_nhds) (ν := ν) hmom fits
    (fun k => (hX k).aemeasurable) hlaw
  -- the event has probability tending to one
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  have good := sure_prob (R := R) hX (A := fun k => {X | ∃ Q : Mat (d' k) r,
    Frame Q ∧ W2 (rowLaw (of X * Q)) μ < ENNReal.ofReal ε}) (by
      filter_upwards [trim] with ω hω
      filter_upwards [hω.eventually (gt_mem_nhds hε')] with k hk
      simp only [iInf_lt_iff] at hk
      obtain ⟨Q, hQ, hd⟩ := hk
      refine ⟨Q, hQ, (W2_joint _ _).trans_lt ?_⟩
      rwa [sample_joint] at hd)
  simp only [hlaw] at good
  have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) good
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at h1
  refine h1.congr fun k => ?_
  have h2 := prob_compl_eq_one_sub (μ := gaussMatrix (n' k) (d' k))
    (near_open (d := d' k) (hpos k) μ (ENNReal.ofReal ε)).measurableSet
  exact h2.symm

end Band
