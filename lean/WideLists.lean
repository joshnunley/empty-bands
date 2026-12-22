import Approached
import ListFail
import PursuitFrameUnique

/-! Theorem 3 for unrestricted search with a frame of any width. The region is the one of Section 2
of the paper: a law belongs to it when it passes the test of every schedule and every price of the
projection pursuit paper. Both bounds of the theorem are proved. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open Projection.Law (Sched Systems Joint)
open scoped ENNReal
namespace Band
open Access (Growing rowLaw W2)
open Access.Exposure (gmat)

variable {r : ℕ}

/-- **The region for unrestricted search** with `r` columns. A system carries the Gaussian process
of a schedule, a filtration and a seed, and `Z` is a choice of one system for every schedule. -/
def wideRegion (Z : Systems r (Measure.dirac (0 : ℝ))) (u : ℝ) : Set (Measure (Fin r → ℝ)) :=
  {μ | ∀ S : Sched r, (Z.sys S).least u (μ.map asJoint) ≤ ENNReal.ofReal S.budget}

variable (Z : Systems r (Measure.dirac (0 : ℝ))) {u : ℝ}

/-- The region is closed under weak convergence. -/
theorem wide_closed (hu : u ≠ 0) :
    IsClosed {μ : ProbabilityMeasure (Fin r → ℝ) | (μ : Measure (Fin r → ℝ)) ∈ wideRegion Z u} := by
  have e : {μ : ProbabilityMeasure (Fin r → ℝ) | (μ : Measure (Fin r → ℝ)) ∈ wideRegion Z u} =
      ⋂ (S : Sched r) (L : ℝ) (B : ℝ) (H : Joint ℝ r → ℝ) (_ : Projection.Law.BL L B H),
        {μ : ProbabilityMeasure (Fin r → ℝ) | ∫ x, H (asJoint x) ∂(μ : Measure (Fin r → ℝ)) ≤
          ⨆ D : (Z.sys S).Adm, ((Z.sys S).mean u H D.1 -
            u ^ 2 / 2 * ((Z.sys S).cost D.1 - S.budget))} := by
    ext μ
    simp only [mem_iInter, mem_ofPred_eq, wideRegion]
    refine forall_congr' fun S => ?_
    have h := (Z.sys S).single_law hu S.budget_nonneg (μ.map asJoint_cont.measurable.aemeasurable)
    rw [ProbabilityMeasure.toMeasure_map] at h
    refine h.trans (forall_congr' fun L => forall_congr' fun B => forall_congr' fun H =>
      forall_congr' fun hH => ?_)
    rw [integral_map asJoint_cont.measurable.aemeasurable
      hH.lipschitz.continuous.aestronglyMeasurable]
  rw [e]
  refine isClosed_iInter fun S => isClosed_iInter fun L => isClosed_iInter fun B =>
    isClosed_iInter fun H => isClosed_iInter fun hH => ?_
  let g : BoundedContinuousFunction (Fin r → ℝ) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => H (asJoint x)) (hH.lipschitz.continuous.comp asJoint_cont) B fun x => hH.bdd _
  exact isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g)
    continuous_const

/-- **The least distance to the region is attained.** -/
theorem wide_nearest (hu : u ≠ 0) {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν]
    (hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞) (hfin : ⨅ μ ∈ wideRegion Z u, Winf μ ν ≠ ∞) :
    ∃ μ ∈ wideRegion Z u, Winf μ ν = ⨅ μ ∈ wideRegion Z u, Winf μ ν := by
  set b := ⨅ μ ∈ wideRegion Z u, Winf μ ν with hb
  have h1 : ∀ k : ℕ, ∃ γ : ProbabilityMeasure ((Fin r → ℝ) × (Fin r → ℝ)),
      (γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst ∈ wideRegion Z u ∧
      (γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.snd = ν ∧
      ∀ᵐ p ∂(γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))),
        √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ b.toReal + 1 / ((k : ℝ) + 1) := by
    intro k
    have h2 : b < ENNReal.ofReal (b.toReal + 1 / ((k : ℝ) + 1)) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hfin]
      exact ENNReal.lt_add_right hfin (ofReal_step k).ne'
    rw [hb] at h2
    simp only [iInf_lt_iff] at h2
    obtain ⟨μ, hμ, h3⟩ := h2
    obtain ⟨γ, g1, g2, g3⟩ := Winf_lt h3
    have hγ : IsProbabilityMeasure γ := by
      refine ⟨?_⟩
      have h5 := measure_univ (μ := ν)
      rwa [← g2, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ] at h5
    exact ⟨⟨γ, hγ⟩, by rw [ProbabilityMeasure.coe_mk, g1]; exact hμ, g2, g3⟩
  choose γ g1 g2 g3 using h1
  obtain ⟨ρ, hρ, e2, e3, -⟩ := limit_coupling (ν := ⟨ν, inferInstance⟩) hν (γ := γ)
    (c := b.toReal)
    (fun k => by rw [g2 k, ProbabilityMeasure.coe_mk, Access.W2_self]; exact ofReal_step k) g3
  have t1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous γ ρ hρ continuous_fst
  have hmem : (ρ.map continuous_fst.aemeasurable : Measure (Fin r → ℝ)) ∈ wideRegion Z u :=
    (wide_closed Z hu).mem_of_tendsto t1 (Eventually.of_forall fun k => g1 k)
  refine ⟨_, hmem, le_antisymm ((Winf_le rfl e2 e3).trans (ENNReal.ofReal_toReal hfin).le) ?_⟩
  exact iInf₂_le _ hmem

/-- **Theorem 3 for unrestricted search, lower bound.** Below the least distance `W∞` from `ν` to
the region, almost surely no frame matches the lists for any large size. -/
theorem wide_apart [NeZero r] (hu : 0 < u) {n d : ℕ → ℕ} (h : Growing n d u) (hk : ∀ k, k ≤ n k)
    (hrd : ∀ k, r ≤ d k) {E : Type*} [MeasurableSpace E] {R : Measure E}
    {X : ∀ k, E → Mat (n k) (d k)} (hX : ∀ k, Measurable (X k))
    (hlaw : ∀ k, R.map (X k) = gmat (Fin (n k)) (Fin (d k))) {ν : Measure (Fin r → ℝ)}
    [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ENNReal.ofReal c < ⨅ μ ∈ wideRegion Z u, Winf μ ν) :
    ∀ᵐ e ∂R, ∀ᶠ k in atTop, ∀ Q : Mat (d k) r, Frame Q →
      ¬ Winf (rowLaw (X k e * Q)) (rowLaw (Y k)) ≤ ENNReal.ofReal c :=
  search_apart h.pos hrd (caught Z hu h hk hX hlaw) hY hc0 hc

/-- Convergence along sizes with at least linear growth and room for a frame is enough. -/
lemma growing_thin (r : ℕ) {n d : ℕ → ℕ} (hu : 0 < u) (h : Growing n d u) {f : ℕ → ℝ≥0∞} {y : ℝ≥0∞}
    (key : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ j, j ≤ n (φ j)) → (∀ j, r ≤ d (φ j)) →
      Tendsto (fun j => f (φ j)) atTop (𝓝 y)) : Tendsto f atTop (𝓝 y) := by
  have hn : Tendsto n atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    have h1 : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 (u ^ 2)⁻¹) := by
      refine ((h.ratio.pow 2).inv₀ (by positivity)).congr fun k => ?_
      rw [Real.sq_sqrt (by positivity), inv_div]
    have hd : Tendsto (fun k => (d k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.large
    refine (h1.pos_mul_atTop (by positivity) hd).congr' ?_
    filter_upwards [hd.eventually_gt_atTop 0] with k hk
    rw [div_mul_cancel₀ _ hk.ne']
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : ∀ j : ℕ, ∃ i, j ≤ i ∧ j ≤ n (ns i) ∧ r ≤ d (ns i) := fun j =>
    ((eventually_ge_atTop j).and (((hn.comp hns).eventually_ge_atTop j).and
      ((h.large.comp hns).eventually_ge_atTop r))).exists
  choose ms h2 h3 h4 using h1
  exact ⟨ms, key (fun j => ns (ms j)) (hns.comp (tendsto_atTop_mono h2 tendsto_id)) h3 h4⟩

lemma growing_comp {n d : ℕ → ℕ} (h : Growing n d u) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Growing (fun j => n (φ j)) (fun j => d (φ j)) u :=
  ⟨fun _ => h.pos _, h.large.comp hφ, h.ratio.comp hφ⟩

/-- **Theorem 3 for unrestricted search, upper bound.** Every tolerance above the least
distance `W∞` from `ν` to the region is reached by some frame, with probability tending to one. -/
theorem wide_fit [NeZero r] (hu : 0 < u) {n d : ℕ → ℕ} (h : Growing n d u)
    {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc : ⨅ μ ∈ wideRegion Z u, Winf μ ν < ENNReal.ofReal c) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ ∃ Q : Mat (d k) r, Frame Q ∧
      Winf (rowLaw (X * Q)) (rowLaw (Y k)) ≤ ENNReal.ofReal c}) atTop (𝓝 0) :=
  growing_thin r hu h fun _ hφ hk _ => search_fit (𝓤 := wideRegion Z u) hu (growing_comp h hφ)
    (fun _ hμ _ hε => approached Z hu (growing_comp h hφ) hk hμ hε)
    (hY.comp hφ) hc

/-- The matrices with a frame that matches a list within `c` form a closed set. -/
lemma match_closed {n d : ℕ} (hn : 0 < n) (Y : Mat n r) {c : ℝ} (hc : 0 ≤ c) :
    IsClosed {X : Fin n → Fin d → ℝ | ∃ Q : Mat d r, Frame Q ∧
      Winf (rowLaw (of X * Q)) (rowLaw Y) ≤ ENNReal.ofReal c} := by
  let K : Set (Matrix (Fin d) (Fin r) ℝ) := {Q | Qᵀ * Q = 1}
  have hK : CompactSpace K := isCompact_iff_compactSpace.1 Projection.Rotation.frames_compact
  let C : Set ((Fin n → Fin d → ℝ) × K) := {p | ∃ σ : Equiv.Perm (Fin n), ∀ i,
    √(((of p.1 * p.2.1) i - Y (σ i)) ⬝ᵥ ((of p.1 * p.2.1) i - Y (σ i))) ≤ c}
  have hC : IsClosed C := by
    simp only [C, ofPred_exists]
    refine isClosed_iUnion_of_finite fun σ => ?_
    simp only [ofPred_forall]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    have e : ∀ j l, Continuous fun p : (Fin n → Fin d → ℝ) × K => p.2.1 j l := fun j l =>
      (continuous_subtype_val.comp continuous_snd).matrix_elem j l
    have q : ∀ l, Continuous fun p : (Fin n → Fin d → ℝ) × K =>
        ∑ j, p.1 i j * p.2.1 j l - Y (σ i) l := fun l =>
      (continuous_finsetSum _ fun j _ =>
        (by fun_prop : Continuous fun p : (Fin n → Fin d → ℝ) × K => p.1 i j).mul (e j l)).sub
        continuous_const
    simp only [dotProduct, Pi.sub_apply, mul_apply, of_apply]
    exact (continuous_finsetSum _ fun l _ => (q l).mul (q l)).sqrt
  have h := isClosedMap_fst_of_compactSpace C hC
  convert h using 1
  ext X
  constructor
  · rintro ⟨Q, hQ, hW⟩
    exact ⟨(X, ⟨Q, hQ⟩), (Winf_rows_iff hn hc).1 hW, rfl⟩
  · rintro ⟨⟨X', Q⟩, hW, rfl⟩
    exact ⟨Q.1, Q.2, (Winf_rows_iff hn hc).2 hW⟩

/-- **Theorem 3 for unrestricted search, lower bound in probability.** Every tolerance below the
least distance `W∞` from `ν` to the region fails with probability tending to one. -/
theorem wide_fail [NeZero r] (hu : 0 < u) {n d : ℕ → ℕ} (h : Growing n d u)
    {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ENNReal.ofReal c < ⨅ μ ∈ wideRegion Z u, Winf μ ν) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ Q : Mat (d k) r, Frame Q ∧
      Winf (rowLaw (X * Q)) (rowLaw (Y k)) ≤ ENNReal.ofReal c}) atTop (𝓝 0) := by
  refine growing_thin r hu h fun φ hφ hk hr => ?_
  let R := Measure.infinitePi fun j => gmat (Fin (n (φ j))) (Fin (d (φ j)))
  have hX : ∀ j, Measurable fun e : (∀ j, Mat (n (φ j)) (d (φ j))) => e j :=
    fun j => measurable_pi_apply j
  have hlaw : ∀ j, R.map (fun e => e j) = gmat (Fin (n (φ j))) (Fin (d (φ j))) :=
    fun j => Measure.infinitePi_map_eval _ j
  have good := sure_prob hX (R := R) (A := fun j => {X | ∀ Q : Mat (d (φ j)) r, Frame Q →
    ¬ Winf (rowLaw (X * Q)) (rowLaw (Y (φ j))) ≤ ENNReal.ofReal c}) (wide_apart Z hu (growing_comp h hφ) hk hr hX hlaw
    (hY.comp hφ) hc0 hc)
  simp only [hlaw] at good
  have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) good
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at h1
  refine h1.congr fun j => ?_
  set A : Set (Mat (n (φ j)) (d (φ j))) := {X | ∃ Q : Mat (d (φ j)) r, Frame Q ∧
    Winf (rowLaw (X * Q)) (rowLaw (Y (φ j))) ≤ ENNReal.ofReal c} with hA
  have hm : MeasurableSet A := (match_closed (h.pos (φ j)) (Y (φ j)) hc0).measurableSet
  have e : {X : Mat (n (φ j)) (d (φ j)) | ∀ Q : Mat (d (φ j)) r, Frame Q →
      ¬ Winf (rowLaw (X * Q)) (rowLaw (Y (φ j))) ≤ ENNReal.ofReal c} = Aᶜ := by
    ext X
    simp only [hA, mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
  rw [e, prob_compl_eq_one_sub hm, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

end Band
