import Guide
import Bounded
import Rows

/-! Stable targets. The rows of an array `M` whose law is near a fixed law `ν'` are matched to a list
`Z` with a nearby limit law. With independent uniform entries for the rows, a small change of `M`
changes the matched rows little in mean square. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

local notation "I" => unitInterval

instance {r : ℕ} (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (tagLaw μ) :=
  Measure.isProbabilityMeasure_map measurable_vecCons.aemeasurable

/-- A new order of the uniform entries has the same law. -/
lemma seeds_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun (U : Fin n → I) i => U (τ i)) (seeds n) (seeds n) := by
  have hm : Measurable fun (U : Fin n → I) i => U (τ i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun (U : Fin n → I) i => U (τ i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => s (τ.symm i) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · have := h (τ.symm i); rwa [Equiv.apply_symm_apply] at this
    · have := h (τ i); rwa [Equiv.symm_apply_apply] at this
  rw [h, seeds, Measure.pi_pi, Equiv.prod_comp τ.symm fun i => (volume : Measure I) (s i)]

/-- The rows of `A` in another order. -/
def reorder {n r : ℕ} (A : Mat n r) (σ : Equiv.Perm (Fin n)) : Mat n r := fun i => A (σ i)

lemma sum_dot {n r : ℕ} (A B : Mat n r) :
    ∑ i, (A i - B i) ⬝ᵥ (A i - B i) = ‖A - B‖ ^ 2 := by
  rw [norm_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, sq]
  rfl

lemma sum_dot_le {n r : ℕ} {A B : Mat n r} {e : ℝ} (he : 0 ≤ e) :
    ∑ i, (A i - B i) ⬝ᵥ (A i - B i) ≤ n * e ^ 2 ↔ ‖A - B‖ ≤ e * √n := by
  rw [sum_dot]
  have h : (n : ℝ) * e ^ 2 = (e * √n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [h]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero

lemma norm_perm {n r : ℕ} (A : Mat n r) (σ : Equiv.Perm (Fin n)) :
    ‖reorder A σ‖ = ‖A‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq, norm_sq]
  exact Equiv.sum_comp σ fun i => ∑ j, A i j ^ 2

lemma tagged_sub {n r : ℕ} (M M' : Mat n r) (U : Fin n → I) :
    ‖tagged M U - tagged M' U‖ = ‖M - M'‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← sum_dot, ← sum_dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tagged_dot]; ring

lemma tagged_le {n r : ℕ} (M M' : Mat n r) (U U' : Fin n → I) :
    ‖M - M'‖ ≤ ‖tagged M U - tagged M' U'‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← sum_dot, ← sum_dot]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [tagged_dot]
  linarith [sq_nonneg ((U i : ℝ) - U' i)]

/-- New uniform entries for an array with nearly the right row law give nearly the right joint law
with high probability, uniformly in the array. -/
lemma fresh_law {n r : ℕ} (hn : 0 < n) {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    {x M : Mat n r} {δ : ℝ} (hδ : 0 < δ) (h1 : W2 (rowLaw x) μ < ENNReal.ofReal δ)
    (h2 : W2 (rowLaw M) μ < ENNReal.ofReal δ) {θ : ℝ≥0∞}
    (h3 : seeds n {U | ENNReal.ofReal δ ≤ W2 (rowLaw (tagged x U)) (tagLaw μ)} ≤ θ) :
    seeds n {U | ENNReal.ofReal (3 * δ) ≤ W2 (rowLaw (tagged M U)) (tagLaw μ)} ≤ θ := by
  have hx := rowLaw_prob hn x
  have hM := rowLaw_prob hn M
  have h4 : W2 (rowLaw M) (rowLaw x) < ENNReal.ofReal (2 * δ) := by
    refine (W2_triangle _ μ _).trans_lt ?_
    rw [W2_symm μ, two_mul, ENNReal.ofReal_add hδ.le hδ.le]
    exact ENNReal.add_lt_add h2 h1
  obtain ⟨τ, hτ⟩ := exists_perm hn M x h4
  have hτ' : ‖M - (reorder x τ)‖ ≤ 2 * δ * √n := (sum_dot_le (by positivity)).1 hτ
  refine le_trans (le_trans (measure_mono fun U hU => ?_)
    (preserved_le (seeds_perm τ.symm) _)) h3
  change ENNReal.ofReal δ ≤ W2 (rowLaw (tagged x fun i => U (τ.symm i))) (tagLaw μ)
  by_contra hno
  have h5 : rowLaw (tagged x fun i => U (τ.symm i)) =
      rowLaw (tagged (reorder x τ) U) := by
    rw [← rowLaw_perm _ τ]
    congr 1
    funext i
    simp [tagged, reorder]
  have hP := rowLaw_prob hn (tagged (reorder x τ) U)
  have h6 : W2 (rowLaw (tagged M U)) (rowLaw (tagged (reorder x τ) U)) ≤
      ENNReal.ofReal (2 * δ) := by
    refine W2_rows hn (by positivity) ((sum_dot_le (by positivity)).2 ?_)
    rwa [tagged_sub]
  have hU : ENNReal.ofReal (3 * δ) ≤ W2 (rowLaw (tagged M U)) (tagLaw μ) := hU
  refine absurd hU (not_le.2 ?_)
  refine (W2_triangle _ (rowLaw (tagged (reorder x τ) U)) _).trans_lt ?_
  rw [← h5, show 3 * δ = 2 * δ + δ by ring, ENNReal.ofReal_add (by positivity) hδ.le]
  rw [← h5] at h6
  exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h6) h6
    (not_le.1 hno)

/-- A best match of two lists with nearby laws. -/
lemma match_near {n r : ℕ} (hn : 0 < n) {A B : Mat n r} {μ : Measure (Fin r → ℝ)}
    [IsProbabilityMeasure μ] {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ τ : Equiv.Perm (Fin n), ∑ i, (A i - B (σ i)) ⬝ᵥ (A i - B (σ i)) ≤
      ∑ i, (A i - B (τ i)) ⬝ᵥ (A i - B (τ i))) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h1 : W2 (rowLaw A) μ < ENNReal.ofReal s) (h2 : W2 (rowLaw B) μ < ENNReal.ofReal t) :
    ‖A - reorder B σ‖ ≤ (s + t) * √n := by
  have hA := rowLaw_prob hn A
  have hB := rowLaw_prob hn B
  have h4 : W2 (rowLaw A) (rowLaw B) < ENNReal.ofReal (s + t) := by
    refine (W2_triangle _ μ _).trans_lt ?_
    rw [W2_symm μ, ENNReal.ofReal_add hs.le ht.le]
    exact ENNReal.add_lt_add h1 h2
  obtain ⟨τ, hτ⟩ := exists_perm hn A B h4
  exact (sum_dot_le (by positivity)).1 ((hσ τ).trans hτ)

/-- **Stable targets.** Let `ν'` and `ν` be laws at distance below `e` and `Z` lists with laws
tending to `ν`. There are rearrangements of `Z`, chosen from an array `M` and uniform entries, that
are within `e` of `M` in mean square when the row law of `M` is near `ν'`, and that change little
when `M` changes little. -/
theorem partner_targets {r : ℕ} {ν' ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν']
    [IsProbabilityMeasure ν] (h1 : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν' ≠ ∞)
    (h2 : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞) {e : ℝ} (he : W2 ν' ν < ENNReal.ofReal e)
    {n : ℕ → ℕ} (hn0 : ∀ k, 0 < n k) (hn : Tendsto n atTop atTop) {Z : ∀ k, Mat (n k) r}
    (hZ : Tendsto (fun k => W2 (rowLaw (Z k)) ν) atTop (𝓝 0)) :
    ∃ T : ∀ k, (Fin (n k) → I) → Mat (n k) r → Mat (n k) r,
      (∀ k, Measurable fun x : (Fin (n k) → I) × Mat (n k) r => T k x.1 x.2) ∧
      (∀ k U M, ∃ σ : Equiv.Perm (Fin (n k)), T k U M = reorder (Z k) σ) ∧
      (∀ θ : ℝ≥0∞, 0 < θ → ∃ δ > 0, ∀ᶠ k in atTop, ∀ M : Mat (n k) r,
        W2 (rowLaw M) ν' < ENNReal.ofReal δ →
          seeds (n k) {U | ¬ ‖M - T k U M‖ ≤ e * √(n k)} ≤ θ) ∧
      (∀ ε > 0, ∀ θ : ℝ≥0∞, 0 < θ → ∃ δ > 0, ∀ᶠ k in atTop, ∀ M M' : Mat (n k) r,
        W2 (rowLaw M) ν' < ENNReal.ofReal δ → ‖M - M'‖ ≤ δ * √(n k) →
          seeds (n k) {U | ε * √(n k) ≤ ‖T k U M - T k U M'‖} ≤ θ) := by
  -- the coupling and the partner function
  obtain ⟨e₀, he₀, hW, he₁⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  have he0 : 0 < e₀ := ENNReal.ofReal_pos.1 (bot_le.trans_lt hW)
  have hee : e₀ < e := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg he₀).1 he₁
  obtain ⟨γ, g1, g2, g3⟩ := exists_cost hW
  have hγ : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    have h5 := measure_univ (μ := ν')
    rwa [← g1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h5
  obtain ⟨F, hF, hFγ⟩ := exists_partner γ
  rw [g1] at hFγ
  have hpm : Measurable fun p : (Fin r → ℝ) × I => (p.1, F p) := measurable_fst.prodMk hF
  have hFν : (ν'.prod volume).map F = ν := by
    rw [← g2, ← hFγ, Measure.map_map measurable_snd hpm]; rfl
  have m1 : MemLp (fun x => x) 2 ν' := memLp_of_len measurable_id h1
  have m2 : MemLp F 2 (ν'.prod volume) := memLp_of_len hF (by
    rwa [← hFν, lintegral_map measurable_len.ennreal_ofReal hF] at h2)
  have hcost : ∫ p, (p.1 - F p) ⬝ᵥ (p.1 - F p) ∂(ν'.prod volume) < e₀ ^ 2 := by
    have k1 : ∫ p, (p.1 - F p) ⬝ᵥ (p.1 - F p) ∂(ν'.prod volume) =
        ∫ q, (q.1 - q.2) ⬝ᵥ (q.1 - q.2) ∂γ := by
      rw [← hFγ, integral_map hpm.aemeasurable (by
        exact (by unfold dotProduct; fun_prop : Measurable fun q : (Fin r → ℝ) × (Fin r → ℝ) =>
          (q.1 - q.2) ⬝ᵥ (q.1 - q.2)).aestronglyMeasurable)]
    have k2 : Integrable (fun p : (Fin r → ℝ) × I => (p.1 - F p) ⬝ᵥ (p.1 - F p))
        (ν'.prod volume) :=
      integrable_len ((m1.comp_measurePreserving measurePreserving_fst).sub m2)
    have k3 : ∫⁻ q, ENNReal.ofReal ((q.1 - q.2) ⬝ᵥ (q.1 - q.2)) ∂γ < ENNReal.ofReal (e₀ ^ 2) := by
      have h5 := ENNReal.rpow_lt_rpow g3 (z := 2) (by norm_num)
      rw [Access.cost, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg he0.le (by norm_num), Real.rpow_two] at h5
      simpa only [elen_sq] using h5
    rw [← hFγ, lintegral_map (by unfold dotProduct; fun_prop) hpm,
      ← ofReal_integral_eq_lintegral_ofReal k2 (Eventually.of_forall fun p => dot_nonneg' _)] at k3
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 k3
  obtain ⟨z, z1, z2, z3, z4, z5, z6⟩ := exists_guides hF m1 m2 hcost
  let x : ∀ m, Mat m r := fun m i => (z m i).1
  let v : ∀ m, Fin m → I := fun m i => (z m i).2
  let y : ∀ m, Mat m r := fun m i => F (z m i)
  let B : ∀ m, Mat m (r + 1) := fun m => tagged (x m) (v m)
  choose σ hσm hσ using fun m => exists_match (B m)
  choose ζ _ hζ using fun k => exists_match (Z k)
  let α : ∀ k, Equiv.Perm (Fin (n k)) := fun k => ζ k (y (n k))
  let T : ∀ k, (Fin (n k) → I) → Mat (n k) r → Mat (n k) r := fun k U M =>
    reorder (reorder (Z k) (α k)) (σ (n k) (tagged M U))
  have hzy : ∀ δ > 0, ∀ᶠ k in atTop, ‖y (n k) - reorder (Z k) (α k)‖ ≤ 2 * δ * √(n k) := by
    intro δ hδ
    filter_upwards [hn.eventually (z3 δ hδ), hZ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))]
      with k k1 k2
    rw [hFν] at k1
    rw [two_mul]
    exact match_near (hn0 k) (hζ k (y (n k))) hδ hδ k1 k2
  have hTy : ∀ k U M, ‖reorder (y (n k)) (σ (n k) (tagged M U)) - T k U M‖ =
      ‖y (n k) - reorder (Z k) (α k)‖ := fun k U M => norm_perm (y (n k) - reorder (Z k) (α k)) _
  have hgood : ∀ δ > 0, ∀ᶠ k in atTop, ∀ M : Mat (n k) r, W2 (rowLaw M) ν' < ENNReal.ofReal δ →
      seeds (n k) {U | ¬ ‖tagged M U - reorder (B (n k)) (σ (n k) (tagged M U))‖ ≤
        4 * δ * √(n k)} ≤ ENNReal.ofReal δ := by
    intro δ hδ
    filter_upwards [hn.eventually (z1 δ hδ), hn.eventually (z2 δ hδ), hn.eventually (z6 δ hδ)]
      with k k1 k2 k3 M hM
    refine (measure_mono fun U hU => ?_).trans (fresh_law (hn0 k) hδ k1 hM k3)
    by_contra hno
    refine hU ?_
    rw [show 4 * δ = 3 * δ + δ by ring]
    exact match_near (hn0 k) (hσ (n k) (tagged M U)) (by positivity) hδ (not_le.1 hno) k2
  refine ⟨T, fun k => ?_, fun k U M => ⟨(σ (n k) (tagged M U)).trans (α k), rfl⟩,
    fun θ hθ => ?_, fun ε hε θ hθ => ?_⟩
  · exact (hσm (n k) r (reorder (Z k) (α k))).comp (measurable_tagged.comp measurable_swap)
  · obtain ⟨t, -, ht0, htθ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hθ
    have ht : 0 < t := ENNReal.ofReal_pos.1 ht0
    have hd : 0 < min t ((e - e₀) / 6) := lt_min ht (by linarith)
    refine ⟨_, hd, ?_⟩
    filter_upwards [hgood _ hd, hzy _ hd, hn.eventually z4] with k k1 k2 k3 M hM
    refine le_trans (measure_mono fun U hU => ?_) ((k1 M hM).trans
      ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans htθ.le))
    intro k4
    refine hU ?_
    have k5 : ‖M - reorder (x (n k)) (σ (n k) (tagged M U))‖ ≤ _ :=
      (tagged_le M _ U fun i => v (n k) (σ (n k) (tagged M U) i)).trans k4
    have k6 : ‖reorder (x (n k)) (σ (n k) (tagged M U)) -
        reorder (y (n k)) (σ (n k) (tagged M U))‖ ≤ e₀ * √(n k) :=
      (norm_perm (x (n k) - y (n k)) _).trans_le ((sum_dot_le he₀).1 k3)
    have k7 := (hTy k U M).trans_le k2
    have k8 : M - T k U M = (M - reorder (x (n k)) (σ (n k) (tagged M U))) +
        (reorder (x (n k)) (σ (n k) (tagged M U)) - reorder (y (n k)) (σ (n k) (tagged M U))) +
        (reorder (y (n k)) (σ (n k) (tagged M U)) - T k U M) := by abel
    rw [k8]
    have k9 : min t ((e - e₀) / 6) * √(n k) ≤ (e - e₀) / 6 * √(n k) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith
  · obtain ⟨t, -, ht0, htθ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hθ
    have ht : 0 < t := ENNReal.ofReal_pos.1 ht0
    obtain ⟨K, hK, hz5⟩ := z5 (ε ^ 2 / 8) (by positivity)
    obtain ⟨δ, hδ, d1, d2, d3⟩ : ∃ δ > 0, 4 * δ ≤ t ∧ 16 * δ ≤ ε ∧ K * (17 * δ) ^ 2 ≤ ε ^ 2 / 8 := by
      refine ⟨min (t / 4) (min (ε / 16) (min 1 (ε ^ 2 / (2312 * (K + 1))))), by positivity, ?_, ?_, ?_⟩
      · have := min_le_left (t / 4) (min (ε / 16) (min 1 (ε ^ 2 / (2312 * (K + 1)))))
        linarith
      · have := (min_le_right (t / 4) (min (ε / 16) (min 1 (ε ^ 2 / (2312 * (K + 1)))))).trans
          (min_le_left _ _)
        linarith
      · set δ := min (t / 4) (min (ε / 16) (min 1 (ε ^ 2 / (2312 * (K + 1))))) with hδ
        have k0 : 0 ≤ δ := by positivity
        have k1 : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have k2 : δ ≤ ε ^ 2 / (2312 * (K + 1)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        rw [le_div_iff₀ (by positivity)] at k2
        nlinarith [mul_nonneg hK k0, mul_nonneg (mul_nonneg hK k0) (sub_nonneg.2 k1)]
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hgood (2 * δ) (by positivity), hzy δ hδ, hn.eventually hz5]
      with k k1 k2 k3 M M' hM hMM
    have hq : 0 < √(n k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0 k)
    have hMp := rowLaw_prob (hn0 k) M
    have hM1 : W2 (rowLaw M) ν' < ENNReal.ofReal (2 * δ) :=
      hM.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have hM2 : W2 (rowLaw M') ν' < ENNReal.ofReal (2 * δ) := by
      refine (W2_triangle _ (rowLaw M) _).trans_lt ?_
      rw [two_mul, ENNReal.ofReal_add hδ.le hδ.le, W2_symm]
      have k4 := W2_rows (hn0 k) hδ.le ((sum_dot_le hδ.le).2 hMM)
      exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top k4) k4 hM
    have k5 := (measure_union_le _ _).trans (add_le_add (k1 M hM1) (k1 M' hM2))
    refine le_trans (measure_mono fun U hU => ?_) (k5.trans ?_)
    · by_contra hno
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
      obtain ⟨j1, j2⟩ := hno
      set p := σ (n k) (tagged M U) with hp
      set q := σ (n k) (tagged M' U) with hq'
      have j3 : ‖reorder (B (n k)) p - reorder (B (n k)) q‖ ≤ 17 * δ * √(n k) := by
        have j4 : reorder (B (n k)) p - reorder (B (n k)) q =
            (tagged M U - tagged M' U) - (tagged M U - reorder (B (n k)) p) +
              (tagged M' U - reorder (B (n k)) q) := by abel
        rw [j4]
        refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        rw [tagged_sub]
        linarith
      have j5 : ‖reorder (y (n k)) p - reorder (y (n k)) q‖ ^ 2 ≤
          n k * (ε ^ 2 / 8) + K * ‖reorder (B (n k)) p - reorder (B (n k)) q‖ ^ 2 := by
        rw [← sum_dot, ← sum_dot]
        exact k3 p q
      have j6 : ‖reorder (y (n k)) p - reorder (y (n k)) q‖ ≤ ε / 2 * √(n k) := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (j5.trans ?_)
        have j7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) j3 2) hK
        have j8 : √(n k : ℝ) ^ 2 = n k := Real.sq_sqrt (Nat.cast_nonneg _)
        rw [mul_pow, j8] at j7
        rw [mul_pow, j8]
        have j9 := mul_le_mul_of_nonneg_right d3 (Nat.cast_nonneg (α := ℝ) (n k))
        linarith
      have j7 := (hTy k U M).trans_le k2
      have j8 := (hTy k U M').trans_le k2
      have j9 : T k U M - T k U M' = (reorder (y (n k)) p - reorder (y (n k)) q) -
          (reorder (y (n k)) p - T k U M) + (reorder (y (n k)) q - T k U M') := by abel
      have hU : ε * √(n k) ≤ ‖T k U M - T k U M'‖ := hU
      rw [j9] at hU
      have h7 := hU.trans ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
      have h8 := mul_le_mul_of_nonneg_right d2 hq.le
      have h9 := mul_pos hε hq
      linarith
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans htθ.le

end Band
