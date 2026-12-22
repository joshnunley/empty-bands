import Cut

/-! Theorem 1 for noise-stable procedures, from two facts of the projection-access paper: stable
procedures approach every law in the region, and the row laws of all stable procedures approach the
region. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- A sequence of measurable procedures that see all of the data and an independent seed, and
return a frame. -/
structure Search (n d : ℕ → ℕ) (r : ℕ) where
  /-- the space of the seed -/
  Ω : ℕ → Type
  [space : ∀ k, MeasurableSpace (Ω k)]
  /-- the law of the seed -/
  μ : ∀ k, Measure (Ω k)
  [prob : ∀ k, IsProbabilityMeasure (μ k)]
  /-- the returned frame -/
  run : ∀ k, Ω k → Mat (n k) (d k) → Mat (d k) r
  meas : ∀ k, Measurable fun x : Ω k × Mat (n k) (d k) => run k x.1 x.2
  frame : ∀ k ω X, Frame (run k ω X)

attribute [instance] Search.space Search.prob

section search
variable {n d : ℕ → ℕ} {r : ℕ}

/-- The joint law of the seed and the data. -/
def Search.law (S : Search n d r) (k : ℕ) : Measure (S.Ω k × Mat (n k) (d k)) :=
  (S.μ k).prod (gmat (Fin (n k)) (Fin (d k)))

/-- The projected rows. -/
def Search.rows (S : Search n d r) (k : ℕ) (x : S.Ω k × Mat (n k) (d k)) : Mat (n k) r :=
  x.2 * S.run k x.1 x.2

/-- The row laws of the search approach `ν` in probability. -/
def Search.Approaches (S : Search n d r) (ν : Measure (Fin r → ℝ)) : Prop :=
  ∀ ε > 0, Tendsto (fun k => S.law k {x | ENNReal.ofReal ε ≤ W2 (rowLaw (S.rows k x)) ν})
    atTop (𝓝 0)

end search

section steady
variable {r : ℕ} {n d : ℕ → ℕ} {u : ℝ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]

lemma eventually_corr : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ ∧ ρ < 1 := by
  have h1 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with ρ h1 h2 using ⟨h1, h2⟩

lemma trial_fst (k : ℕ) (S : Set (Ω k × Mat (n k) (d k))) :
    trial μ n d k ((fun x => (x.1, x.2.1)) ⁻¹' S) ≤
      (μ k).prod (gmat (Fin (n k)) (Fin (d k))) S :=
  preserved_le ((MeasurePreserving.id (μ k)).prod measurePreserving_fst) S

/-- The projected rows of a stable frame are stable in mean square. -/
theorem rows_steady (hu : 0 < u) (h : Growing n d u)
    {Q : ∀ k, Ω k → Mat (n k) (d k) → Mat (d k) r} (hframe : ∀ k ω X, Frame (Q k ω X))
    (hQ : Steady μ Q fun _ => 1) :
    Steady μ (fun k ω X => X * Q k ω X) fun k => √(n k) := by
  obtain ⟨L, c, η, κ, hc, hcL, hη, hκ, hev⟩ := tame_event hu
  have hL : 0 < L := hc.trans_le hcL
  intro ε hε θ hθ
  have hθ2 : 0 < θ / 2 := ENNReal.div_pos hθ.ne' (by norm_num)
  have hbad := vanish_of_exp hu hκ h
    (B := fun n d => {X | ¬ Tame ((√n)⁻¹ • X) L c (η * n)}) hev
  have hdr : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), drift ρ * L * √r < ε / 2 := by
    have h1 := (drift_tendsto.mul_const L).mul_const √r
    rw [zero_mul, zero_mul] at h1
    exact h1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hQ (ε / (2 * L)) (by positivity) _ hθ2, hdr, eventually_corr] with ρ h1 h2 hρ
  have hlim := hbad.add hbad
  rw [add_zero] at hlim
  filter_upwards [h1, (ENNReal.tendsto_nhds_zero.1 hlim) _ hθ2] with k k1 k2
  have hn' : (0 : ℝ) < n k := by exact_mod_cast h.pos k
  have hsn : 0 < √(n k : ℝ) := Real.sqrt_pos.2 hn'
  have m1 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2)
      (trial μ n d k) _ := measurePreserving_snd
  have m2 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2.1)
      (trial μ n d k) _ := measurePreserving_fst.comp m1
  have m3 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2.2)
      (trial μ n d k) _ := measurePreserving_snd.comp m1
  have key : {x | ε * √(n k) ≤ jolt (fun k ω X => X * Q k ω X) ρ k x} ⊆
      {x | ε / (2 * L) * 1 ≤ jolt Q ρ k x} ∪
      ((fun x => x.2.1) ⁻¹' {X | ¬ Tame ((√(n k))⁻¹ • X) L c (η * n k)} ∪
        (fun x => x.2.2) ⁻¹' {X | ¬ Tame ((√(n k))⁻¹ • X) L c (η * n k)}) := by
    intro x hx
    by_contra hno
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not, not_le,
      mul_one] at hno hx
    obtain ⟨g1, g2, g3⟩ := hno
    set q := Q k x.1 x.2.1 with hq
    set q' := Q k x.1 (blur ρ x.2.1 x.2.2) with hq'
    have g1 : ‖q - q'‖ < ε / (2 * L) := g1
    have hx : ε * √(n k) ≤ ‖x.2.1 * q - blur ρ x.2.1 x.2.2 * q'‖ := hx
    set t := (√(n k : ℝ))⁻¹ with ht
    have h3 : t • (x.2.1 * q - blur ρ x.2.1 x.2.2 * q') =
        (t • x.2.1) * (q - q') + (t • x.2.1 - t • blur ρ x.2.1 x.2.2) * q' := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        smul_sub]; abel
    have h4 : ‖t • (x.2.1 * q - blur ρ x.2.1 x.2.2 * q')‖ < ε := by
      rw [h3]
      refine (norm_add_le _ _).trans_lt ?_
      have h5 := g2.mul_le hL.le (q - q')
      have h6 := drift_mul hL.le hρ.2.le g2 g3 q'
      rw [frame_norm (hframe _ _ _)] at h6
      have h7 : L * ‖q - q'‖ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left g1 hL
      have h8 : L * (ε / (2 * L)) = ε / 2 := by field_simp
      linarith
    rw [norm_smul, ht, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, inv_mul_lt_iff₀ hsn,
      mul_comm] at h4
    linarith
  refine (measure_mono key).trans ((measure_union_le _ _).trans ?_)
  rw [← ENNReal.add_halves θ]
  refine add_le_add k1 (le_trans ?_ k2)
  exact (measure_union_le _ _).trans (add_le_add (preserved_le m2 _) (preserved_le m3 _))

/-- The targets outside the band are stable. -/
theorem evades_steady {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a / 2)
    (hn : ∀ k, 0 < n k) {M : ∀ k, Ω k → Mat (n k) (d k) → Mat (n k) 1}
    (hM : Steady μ M fun k => √(n k)) {ν : Measure (Fin 1 → ℝ)} [IsFiniteMeasure ν]
    (hν : ν {x | x 0 = t} = 0)
    (hlim : ∀ ε > 0, Tendsto (fun k => (μ k).prod (gmat (Fin (n k)) (Fin (d k)))
      {x | ENNReal.ofReal ε ≤ W2 (rowLaw (M k x.1 x.2)) ν}) atTop (𝓝 0)) :
    Steady μ (fun k ω X => evades a t (M k ω X)) fun k => √(n k) := by
  intro ε hε θ hθ
  obtain ⟨s, hs, ε₁, hε₁, hfew⟩ := few_hits hν
    (show 0 < ε ^ 2 / (72 * a ^ 2) by positivity)
  set B := 2 + 18 * a ^ 2 / s ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have hθ2 : 0 < θ / 2 := ENNReal.div_pos hθ.ne' (by norm_num)
  filter_upwards [hM (ε / (2 * √B)) (by positivity) _ hθ2] with ρ h1
  filter_upwards [h1, (ENNReal.tendsto_nhds_zero.1 (hlim ε₁ hε₁)) _ hθ2] with k k1 k2
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
  have key : {x | ε * √(n k) ≤ jolt (fun k ω X => evades a t (M k ω X)) ρ k x} ⊆
      {x | ε / (2 * √B) * √(n k) ≤ jolt M ρ k x} ∪
      (fun x => (x.1, x.2.1)) ⁻¹' {x | ENNReal.ofReal ε₁ ≤ W2 (rowLaw (M k x.1 x.2)) ν} := by
    intro x hx
    by_contra hno
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le] at hno hx
    obtain ⟨g1, g2⟩ := hno
    have h2 := hfew (n k) (hn k) _ g2
    have h3 := evades_dist ha.le ht hta hs (M k x.1 x.2.1) (M k x.1 (blur ρ x.2.1 x.2.2))
    have h4 : ‖M k x.1 x.2.1 - M k x.1 (blur ρ x.2.1 x.2.2)‖ ^ 2 ≤
        (ε / (2 * √B) * √(n k)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt g1) 2
    have h5 : (ε * √(n k)) ^ 2 ≤ ‖evades a t (M k x.1 x.2.1) -
        evades a t (M k x.1 (blur ρ x.2.1 x.2.2))‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    have h6 : B * (ε / (2 * √B) * √(n k)) ^ 2 = ε ^ 2 * n k / 4 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hB0.le, Real.sq_sqrt hn'.le]; field_simp; norm_num
    have h7 : 18 * a ^ 2 * (ε ^ 2 / (72 * a ^ 2) * n k) = ε ^ 2 * n k / 4 := by
      field_simp; norm_num
    have h8 := mul_le_mul_of_nonneg_left h4 hB0.le
    have h9 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 18 * a ^ 2 by positivity)
    rw [mul_pow, Real.sq_sqrt hn'.le] at h5
    have : 0 < ε ^ 2 * n k := by positivity
    linarith
  refine (measure_mono key).trans ((measure_union_le _ _).trans ?_)
  rw [← ENNReal.add_halves θ]
  exact add_le_add k1 ((trial_fst k _).trans k2)

end steady

lemma measurable_correct {α : Type*} [MeasurableSpace α] {n d r : ℕ} {X : α → Mat n d}
    {Y : α → Mat n r} {Q : α → Mat d r} (hX : Measurable X) (hY : Measurable Y)
    (hQ : Measurable Q) (a γ : ℝ) (k : ℕ) :
    Measurable fun x => correct (X x) (Y x) a γ (Q x) k := by
  induction k with
  | zero => exact hQ
  | succ k ih =>
    refine measurable_fix ih (measurable_mmul (measurable_mtrans (measurable_smulm hX _))
      (measurable_resid (measurable_msub (measurable_mmul (measurable_smulm hX _) ih)
        (measurable_smulm hY _)) _)) γ

/-- The two facts about noise-stable procedures that the paper takes from the projection-access
paper, for frames with `r` columns at the ratio `u`. Every law in the region is approached by the
row laws of stable procedures up to any error, and the row laws of all stable procedures approach
the region. -/
structure StableRegion (n d : ℕ → ℕ) (r : ℕ) (u : ℝ) : Prop where
  fits : ∀ ν ∈ region r u, ∀ ε > 0, ∃ ν' : Measure (Fin r → ℝ), IsProbabilityMeasure ν' ∧
    W2 ν' ν < ENNReal.ofReal ε ∧ ∃ S : Search n d r, Stable S.μ S.run ∧ S.Approaches ν'
  confined : ∀ S : Search n d r, Stable S.μ S.run → Confined S.law S.rows u

/-- The search followed by the corrections of Lemma 4 toward the targets `T`. -/
def Search.corrected {n d : ℕ → ℕ} {r : ℕ} (S : Search n d r)
    {T : ∀ k, S.Ω k → Mat (n k) r → Mat (n k) r}
    (hT : ∀ k, Measurable fun x : S.Ω k × Mat (n k) r => T k x.1 x.2) (b γ : ℝ) (m : ℕ → ℕ) :
    Search n d r where
  Ω := S.Ω
  μ := S.μ
  run := fun k ω X => correct X (T k ω (X * S.run k ω X)) b γ (S.run k ω X) (m k)
  meas := fun k => measurable_correct measurable_snd
    ((hT k).comp (measurable_fst.prodMk (measurable_mmul measurable_snd (S.meas k)))) (S.meas k) b γ (m k)
  frame := fun k ω X => patch_frame (S.frame k ω X) (m k)

/-- The corrected search reaches its targets when Lemma 4 applies with probability tending to
one. -/
lemma corrected_rows {n d : ℕ → ℕ} {r : ℕ} {η c₀ δ C K b γ : ℝ} (S : Search n d r)
    {T : ∀ k, S.Ω k → Mat (n k) r → Mat (n k) r}
    (hT : ∀ k, Measurable fun x : S.Ω k × Mat (n k) r => T k x.1 x.2) {m : ℕ → ℕ}
    (hm : ∀ k, K * (Real.log (n k) + 1) ≤ m k)
    (hadm : Tendsto (fun k => S.law k
      {x | ¬ Admits η c₀ δ x.2 (T k x.1 (S.rows k x)) (S.run k x.1 x.2)}) atTop (𝓝 0))
    (hbad : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ¬ ∀ r, Corrects X r b η c₀ δ γ C K}) atTop (𝓝 0)) :
    Tendsto (fun k => (S.corrected hT b γ m).law k
      {x | ¬ ∃ ω M, ∀ i, ‖row ((S.corrected hT b γ m).rows k x - T k ω M) i‖ ≤ 2 * b})
      atTop (𝓝 0) := by
  have hlim := hadm.add hbad
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun k => ?_
  have m1 : MeasurePreserving (fun x : S.Ω k × Mat (n k) (d k) => x.2) (S.law k)
      (gmat (Fin (n k)) (Fin (d k))) := measurePreserving_snd
  have key : {x | ¬ ∃ ω M, ∀ i, ‖row ((S.corrected hT b γ m).rows k x - T k ω M) i‖ ≤ 2 * b} ⊆
      {x | ¬ Admits η c₀ δ x.2 (T k x.1 (S.rows k x)) (S.run k x.1 x.2)} ∪
      (fun x => x.2) ⁻¹' {X | ¬ ∀ r, Corrects X r b η c₀ δ γ C K} := by
    intro x hx
    by_contra hno
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not] at hno
    obtain ⟨g1, g2⟩ := hno
    exact hx ⟨x.1, S.rows k x, (g2 r _ _ (S.frame k x.1 x.2) g1.1 g1.2 (m k) (hm k)).2.1⟩
  exact (measure_mono key).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (preserved_le m1 _)))

/-- **Stable fits in every row.** Let `ν` be a law in the region. If the rows of a stable search are
close to `ν` and to stable targets in mean square, then some stable search brings all rows within
`2 b` of such targets, with probability tending to one. -/
theorem stable_rows {r : ℕ} {u b : ℝ} (hu : 0 < u) {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u)
    (hb : 0 < b) : ∃ ε > 0, ∀ (n d : ℕ → ℕ), Growing n d u → ∀ (S : Search n d r)
      (T : ∀ k, S.Ω k → Mat (n k) r → Mat (n k) r),
      (∀ k, Measurable fun x : S.Ω k × Mat (n k) r => T k x.1 x.2) → Stable S.μ S.run →
      (Steady S.μ (fun k ω X => T k ω (X * S.run k ω X)) fun k => √(n k)) →
      Tendsto (fun k => S.law k {x | ¬ (W2 (rowLaw (S.rows k x)) ν < ENNReal.ofReal ε ∧
        ‖S.rows k x - T k x.1 (S.rows k x)‖ ≤ ε * √(n k))}) atTop (𝓝 0) →
      ∃ S' : Search n d r, Stable S'.μ S'.run ∧
        Tendsto (fun k => S'.law k {x | ¬ ∃ ω M, ∀ i, ‖row (S'.rows k x - T k ω M) i‖ ≤ 2 * b})
          atTop (𝓝 0) := by
  obtain ⟨c₀, C, κ, hc₀, hC, hκ, hcor⟩ := stable_correction.{0} hu
  obtain ⟨η, hη, ε₀, hε₀, hen⟩ := energy_small (region_moment hν) hc₀
  obtain ⟨δ, γ, K, hδ, hγ, hK, hprob, hst⟩ := hcor b η hb hη
  refine ⟨min δ ε₀, lt_min hδ hε₀, fun n d h S T hT hSst hY hnear => ?_⟩
  have hadm : Tendsto (fun k => S.law k
      {x | ¬ Admits η c₀ δ x.2 (T k x.1 (S.rows k x)) (S.run k x.1 x.2)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnear
      (fun _ => bot_le) fun k => measure_mono fun x hx hno => hx ?_
    have hq : (0 : ℝ) ≤ √(n k) := Real.sqrt_nonneg _
    exact ⟨hen (n k) (h.pos k) _ _ (hno.1.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      (hno.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq)),
      hno.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq)⟩
  have hbad := vanish_of_exp hu hκ h
    (B := fun n d => {X | ¬ ∀ r, Corrects X r b η c₀ δ γ C K}) hprob
  have hstable := hst r n d h S.Ω S.μ S.run (fun k ω X => T k ω (X * S.run k ω X)) S.frame hadm
    (steady_of_stable S.meas hSst) hY fun k => ⌈K * (Real.log (n k) + 1)⌉₊
  exact ⟨S.corrected hT b γ fun k => ⌈K * (Real.log (n k) + 1)⌉₊, hstable,
    corrected_rows S hT (fun k => Nat.le_ceil _) hadm hbad⟩

lemma clears_of_near {a b : ℝ} {n : ℕ} {A Y : Mat n 1} (hY : ∀ i, a + 2 * b ≤ |Y i 0|)
    (h : ∀ i, ‖row (A - Y) i‖ ≤ 2 * b) : Clears a A := by
  intro i
  have h3 : |A i 0 - Y i 0| ≤ 2 * b := by
    refine le_trans (le_of_eq ?_) (h i)
    rw [row, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  have h6 := abs_sub_abs_le_abs_sub (Y i 0) (A i 0)
  rw [abs_sub_comm] at h6
  linarith [hY i]

/-- Below the capacity the region has a law outside a larger band. -/
lemma larger_band {a u : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu : peak (1 / a ^ 2) < u ^ 2) :
    ∃ b > 0, ∃ ν ∈ region 1 u, ∀ᵐ x ∂ν, a + 2 * b ≤ |x 0| := by
  have h1 : √(peak (1 / a ^ 2)) < u := (Real.sqrt_lt' hu0).2 hu
  set s := (√(peak (1 / a ^ 2)) + u) / 2 with hs
  have hs0 : 0 < s := by have := Real.sqrt_nonneg (peak (1 / a ^ 2)); positivity
  have hsu : s < u := by linarith
  have hbs : least a ≤ s ^ 2 := by
    rw [least]
    exact (Real.sqrt_le_left hs0.le).1 (by linarith)
  set θ := (u - s) / (1 + s) with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθu : θ + (1 + θ) * s = u := by
    have : (1 + s) ≠ 0 := by linarith
    rw [hθ]; field_simp; ring
  obtain ⟨ν, hν, hout⟩ := attained ha hu0 hθ0.le hs0 hbs hθu
  refine ⟨θ * a / 2, by positivity, ν, hν, ?_⟩
  filter_upwards [hout] with x hx
  linarith

/-- **Stable success below the capacity.** -/
theorem stable_succeed {a u : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu : peak (1 / a ^ 2) < u ^ 2)
    {n d : ℕ → ℕ} (h : Growing n d u) (hS : StableRegion n d 1 u) :
    ∃ S : Search n d 1, Stable S.μ S.run ∧
      Tendsto (fun k => S.law k {x | ¬ Clears a (S.rows k x)}) atTop (𝓝 0) := by
  obtain ⟨b, hb, ν, hν, hout⟩ := larger_band ha hu0 hu
  have ha' : 0 < a + 2 * b := by positivity
  obtain ⟨ε, hε, hrows⟩ := stable_rows hu0 hν hb
  obtain ⟨ν', hν'p, hνν', S, hSst, hSap⟩ := hS.fits ν hν (ε / 6) (by positivity)
  obtain ⟨t, ht, hta, hνt⟩ := exists_cut ν' ha'
  have hM := rows_steady hu0 h S.frame (steady_of_stable S.meas hSst)
  have hY := evades_steady ha' ht hta h.pos hM hνt hSap
  obtain ⟨S', h1, h2⟩ := hrows n d h S (fun k _ => evades (a + 2 * b) t)
    (fun k => (measurable_evades _ t (n k)).comp measurable_snd) hSst hY (by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hSap (ε / 6) (by positivity)) (fun _ => bot_le) fun k => measure_mono fun x hx => ?_
      by_contra hno
      have h2 : W2 (rowLaw (S.rows k x)) ν < ENNReal.ofReal (ε / 3) := by
        refine (W2_triangle _ ν' _).trans_lt ?_
        rw [show ε / 3 = ε / 6 + ε / 6 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.add_lt_add (not_le.1 hno) hνν'
      have h3 := evades_close ht hta (by positivity) (h.pos k) hout h2
      refine hx ⟨h2.trans_le (ENNReal.ofReal_le_ofReal (by linarith)), h3.trans (le_of_eq ?_)⟩
      ring)
  refine ⟨S', h1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => bot_le) fun k => measure_mono fun x hx => ?_⟩
  rintro ⟨-, M, hM⟩
  exact hx (clears_of_near (fun i => evade_out t _) hM)

/-- **No stable success above the capacity.** -/
theorem stable_fail {a u : ℝ} (ha : 0 < a) (hu : u ^ 2 < peak (1 / a ^ 2)) {n d : ℕ → ℕ}
    (h : Growing n d u) (hS : StableRegion n d 1 u) (S : Search n d 1) (hst : Stable S.μ S.run) :
    Tendsto (fun k => S.law k {x | Clears a (S.rows k x)}) atTop (𝓝 0) :=
  confined_fail ha hu h.pos (hS.confined S hst)

/-- A number `c` separates the aspect ratios `n / d` at which some noise-stable procedures clear
the band from those at which all of them fail. -/
def IsStableCapacity (a c : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ n d : ℕ → ℕ, (∀ k, 0 < n k ∧ 0 < d k) → Proportional atTop n d α →
    (α < c → ∃ S : Search n d 1, Stable S.μ S.run ∧
      Tendsto (fun k => S.law k {x | ¬ Clears a (S.rows k x)}) atTop (𝓝 0)) ∧
    (c < α → ∀ S : Search n d 1, Stable S.μ S.run →
      Tendsto (fun k => S.law k {x | Clears a (S.rows k x)}) atTop (𝓝 0))

/-- **Theorem 1, equation (4), for noise-stable procedures.** -/
theorem stable_capacity {a : ℝ} (ha : 0 < a)
    (hS : ∀ (n d : ℕ → ℕ) (u : ℝ), 0 < u → (∀ k, 0 < d k) → Growing n d u →
      StableRegion n d 1 u) :
    IsStableCapacity a (1 / peak (1 / a ^ 2)) := by
  intro α hα n d hp h
  have hg := h.growing hα hp
  have hu : 0 < √(1 / α) := by positivity
  have hu2 : √(1 / α) ^ 2 = 1 / α := Real.sq_sqrt (by positivity)
  have hpk : 0 < peak (1 / a ^ 2) := peak_pos (by positivity)
  refine ⟨fun h1 => stable_succeed ha hu ?_ hg (hS n d _ hu (fun k => (hp k).2) hg),
    fun h1 => stable_fail ha ?_ hg (hS n d _ hu (fun k => (hp k).2) hg)⟩
  · rw [hu2]
    rwa [lt_div_iff₀ hα, mul_comm, ← lt_div_iff₀ hpk]
  · rw [hu2]
    rwa [div_lt_iff₀ hα, mul_comm, ← div_lt_iff₀ hpk]

end Band
