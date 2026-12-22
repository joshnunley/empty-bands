import ManyPrices

/-! The price formula for unrestricted search. A law belongs to the region when for every price it
is the output law of displacements with cost close to the mean of the price; different prices may
need different displacements. The region contains a law outside the band exactly when `u²` is at
least the height, the supremum over normalized prices of the least cost of leaving the band. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal unitInterval
namespace Band
open Access (Input inputs before Schedule)

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Least cost of a law `ν`, over the displacements `D` for which `B₁ + u D` has this law. -/
def Motion.least (M : Motion P) (k : Price) (u : ℝ) (ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (D : Ω → ℝ) (_ : M.Admits D ∧ P.map (fun ω => M.path 1 ω + u * D ω) = ν),
    ENNReal.ofReal (M.cost k D)

/-- The region for unrestricted search in one dimension: the laws that pass the test of every
price. -/
def Motion.free (M : Motion P) (u : ℝ) : Set (Measure ℝ) :=
  {ν | ∀ k : Price, M.least k u ν ≤ ENNReal.ofReal k.budget}

/-- The right side of the price formula. -/
def Motion.height (M : Motion P) (a : ℝ) : ℝ≥0∞ :=
  ⨆ (k : Price) (_ : k.budget = 1), ⨅ (Y : Ω → ℝ) (_ : M.Admits Y ∧ ∀ᵐ ω ∂P, a ≤ |Y ω|),
    ENNReal.ofReal (M.cost k fun ω => Y ω - M.path 1 ω)

lemma Motion.mem_free {M : Motion P} {u : ℝ} {ν : Measure ℝ} : ν ∈ M.free u ↔
    ∀ k : Price, ∀ ε > 0, ∃ D, M.Admits D ∧ P.map (fun ω => M.path 1 ω + u * D ω) = ν ∧
      M.cost k D ≤ k.budget + ε := by
  refine forall_congr' fun k => ⟨fun h ε hε => ?_, fun h => ?_⟩
  · have h1 : M.least k u ν < ENNReal.ofReal (k.budget + ε) :=
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [k.budget_pos])).2 (by linarith))
    simp only [Motion.least, iInf_lt_iff] at h1
    obtain ⟨D, ⟨d1, d2⟩, d3⟩ := h1
    exact ⟨D, d1, d2, (ENNReal.ofReal_lt_ofReal_iff (by linarith [k.budget_pos])).1 d3 |>.le⟩
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨D, d1, d2, d3⟩ := h ε (NNReal.coe_pos.2 hε)
    refine (iInf₂_le D ⟨d1, d2⟩).trans ((ENNReal.ofReal_le_ofReal d3).trans ?_)
    rw [ENNReal.ofReal_add k.budget_pos.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

variable [IsProbabilityMeasure P] (M : Motion P)

omit [IsProbabilityMeasure P] in
lemma Motion.cost_scale (k p : Price) {w : ℝ} (hw : 0 ≤ w) (h : ∀ t, p.val t = w * k.val t)
    (D : Ω → ℝ) : M.cost p D = w * M.cost k D := by
  have h1 : p.clock = w.toNNReal • k.clock := StieltjesFunction.ext fun t => by
    change p.val t = (w.toNNReal : ℝ) * k.val t
    rw [Real.coe_toNNReal _ hw, h]
  have h2 : p.clock.measure = (w.toNNReal : ℝ≥0∞) • k.clock.measure := by
    rw [h1, StieltjesFunction.measure_smul]; rfl
  simp only [Motion.cost, h2, h 0]
  rw [intervalIntegral.integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
    Real.coe_toNNReal _ hw]
  ring

omit [IsProbabilityMeasure P] in
/-- The height bounds the costs for all prices, also those that are not normalized. -/
lemma Motion.height_le_iff {a c : ℝ} (hc : 0 ≤ c) : M.height a ≤ ENNReal.ofReal c ↔
    ∀ k : Price, ∀ ε > 0, ∃ D, M.Admits D ∧ (∀ᵐ ω ∂P, a ≤ |M.path 1 ω + D ω|) ∧
      M.cost k D ≤ c * k.budget + ε := by
  constructor
  · intro h k ε hε
    have hb := k.budget_pos
    set p := Price.mix (fun _ : Unit => k.budget⁻¹) (fun _ => k) (fun _ => (inv_pos.2 hb).le)
      ⟨(), inv_pos.2 hb⟩ with hp
    have hp1 : p.budget = 1 := by
      rw [hp, Price.budget_mix]; simp [hb.ne']
    have hη : 0 < ε / k.budget := by positivity
    have h1 := ((iSup₂_le_iff.1 h) p hp1).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < c + ε / k.budget)).2 (by linarith))
    simp only [iInf_lt_iff] at h1
    obtain ⟨Y, ⟨y1, y2⟩, y3⟩ := h1
    have y3 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 y3
    refine ⟨fun ω => Y ω - M.path 1 ω, y1.sub M.path_admits, y2.mono fun ω hω => ?_, ?_⟩
    · rwa [add_sub_cancel]
    · rw [M.cost_scale k p (inv_pos.2 hb).le (fun t => by simp [hp, Price.mix])] at y3
      have h2 := mul_le_mul_of_nonneg_left y3.le hb.le
      rw [mul_inv_cancel_left₀ hb.ne'] at h2
      refine h2.trans (le_of_eq ?_)
      field_simp
  · intro h
    refine iSup₂_le fun k hk => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨D, d1, d2, d3⟩ := h k ε (NNReal.coe_pos.2 hε)
    refine (iInf₂_le (fun ω => M.path 1 ω + D ω) ⟨M.path_admits.add d1, d2⟩).trans ?_
    simp only [add_sub_cancel_left]
    refine (ENNReal.ofReal_le_ofReal d3).trans ?_
    rw [hk, mul_one, ENNReal.ofReal_add hc ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lower semicontinuity of the costs.** Displacements with bounded second moments have a limiting
joint law with the endpoint. For each price this law belongs to displacements, possibly of another
Brownian motion, whose costs are close to the limiting cost. -/
theorem Motion.follow (M' : Motion P') {α : Type*} (l : Ultrafilter α) {D : α → Ω → ℝ}
    (hD : ∀ i, M.Admits (D i)) {R : ℝ} (hR : ∀ i, ∫ ω, D i ω ^ 2 ∂P ≤ R) :
    ∃ ρ : ProbabilityMeasure (ℝ × ℝ), Tendsto (fun i => M.joint (D i) (hD i)) l (𝓝 ρ) ∧
      ∀ (k : Price) (c : ℝ), (∀ᶠ i in l, M.cost k (D i) ≤ c) → ∀ ε > 0, ∃ D' : Ω' → ℝ,
        M'.Admits D' ∧ P'.map (fun ω => (M'.path 1 ω, D' ω)) = ρ ∧ M'.cost k D' ≤ c + ε := by
  have hlast : ∀ n, even n (n + 1) = 1 := fun n => by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, even_tick le_rfl, tick_last]; simp
  have hgrid := fun n => M.grid_limit (even_schedule n) (hlast n) l hD hR
  obtain ⟨-, -, -, ⟨ρ, -, hρ⟩, -⟩ := hgrid 0
  refine ⟨ρ, hρ, fun k c hc ε hε => ?_⟩
  have hR0 : 0 ≤ R := by
    obtain ⟨i, -⟩ := hc.exists
    exact (integral_nonneg fun _ => sq_nonneg _).trans (hR i)
  set δ := ε / (R + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδR : δ * R ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨n, hn⟩ := (k.fine hδ0).exists
  obtain ⟨Y, h1, h2, ⟨ρ', h3, h4⟩, h5, h6⟩ := hgrid n
  have h7 : ρ' = ρ := tendsto_nhds_unique h4 hρ
  have hle := Access.before_le 1 (n + 1 + 1)
  have hwm : Measurable fun p : Input 1 (n + 1 + 1) => (walk (n + 1) p, Y p) :=
    (walk_before.mono (hle _) le_rfl).prodMk (h1.mono (hle _) le_rfl)
  -- limits of the errors
  have hlim : ∀ f : α → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ R) → ∃ L, Tendsto f l (𝓝 L) := by
    intro f f0 f1
    obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).ultrafilter_le_nhds (l.map f)
      (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact mem_map.2 (univ_mem' fun i => ⟨f0 i, f1 i⟩))
    exact ⟨L, hL⟩
  obtain ⟨L, hL⟩ := hlim (fun i => ∫ ω, D i ω ^ 2 ∂P) (fun i => integral_nonneg fun _ => sq_nonneg _)
    hR
  choose L' hL' using fun j => hlim (fun i => M.miss (D i) (tick n j)) (fun i => M.miss_nonneg _)
    fun i => (M.miss_total (hD i).sq _).trans (hR i)
  refine ⟨_, M'.pull_admits h1 h2, ?_, ?_⟩
  · have hS := even_schedule n
    rw [← h7, h3, ← M'.sample_law hS, Measure.map_map hwm (M'.sample_meas hS)]
    congr 1
    funext ω
    simp only [Function.comp, M'.pull_walk]
  · refine (M'.cost_le k (M'.pull_admits h1 h2).sq n).trans ?_
    have b1 : ∫ ω, Y (M'.sample (n + 1 + 1) (even n) ω) ^ 2 ∂P' ≤ L := by
      rw [M'.pull_integral (f := fun p => Y p ^ 2) ((h1.mono (hle _) le_rfl).pow_const 2)]
      exact le_of_forall_pos_le_add fun η hη =>
        h5 _ (hL.eventually_le_const (by linarith))
    have b2 : ∀ j ≤ n, M'.miss (fun ω => Y (M'.sample (n + 1 + 1) (even n) ω)) (tick n j) ≤
        L' j := by
      intro j hj
      obtain ⟨G, g1, g2, g3⟩ := h6 j (by omega)
      refine (M'.pull_miss (by omega) h1 h2 g1 g2).trans (le_of_forall_pos_le_add fun η hη => ?_)
      refine g3 _ ?_
      rw [even_tick (by omega)]
      exact (hL' j).eventually_le_const (by linarith)
    refine (add_le_add (mul_le_mul_of_nonneg_left b1 (k.pos 0).le) (Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (b2 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
        (k.rise_nonneg n j))).trans ?_
    have t1 := (hL.const_mul (k.val 0)).add
      (tendsto_finsetSum (Finset.range (n + 1)) fun j _ => (hL' j).const_mul (k.rise n j))
    refine le_of_tendsto t1 (hc.mono fun i hi => ?_)
    refine (M.upper_le k (hD i).sq hδ0.le hn).trans (add_le_add hi ?_)
    exact (mul_le_mul_of_nonneg_left (hR i) hδ0.le).trans hδR

/-- **One law for all prices.** -/
theorem Motion.free_attained {a u : ℝ} (hu : 0 < u)
    (h : ∀ (k : Price), ∀ ε > 0, ∃ D, M.Admits D ∧ (∀ᵐ ω ∂P, a ≤ |M.path 1 ω + D ω|) ∧
      M.cost k D ≤ u ^ 2 * k.budget + ε) :
    ∃ ν ∈ M.free u, ∀ᵐ x ∂ν, a ≤ |x| := by
  classical
  have hu2 : 0 < u ^ 2 := by positivity
  let one : Price := Price.flat 1 one_pos
  have hpick := fun i : Finset Price × ℕ => by
    have : Nonempty {k // k ∈ insert one i.1} := ⟨⟨one, Finset.mem_insert_self _ _⟩⟩
    exact M.many_prices hu2.le h (fun k : {k // k ∈ insert one i.1} => k.1)
      (show 0 < 1 / ((i.2 : ℝ) + 1) by positivity)
  choose E e1 e2 e3 using hpick
  let D : Finset Price × ℕ → Ω → ℝ := fun i ω => u⁻¹ * E i ω
  have hD : ∀ i, M.Admits (D i) := fun i => (e1 i).mul _
  have hcost : ∀ i, ∀ k ∈ insert one i.1,
      M.cost k (D i) ≤ k.budget + (u ^ 2)⁻¹ * (1 / ((i.2 : ℝ) + 1)) := by
    intro i k hk
    have h1 := e3 i ⟨k, hk⟩
    change M.cost k (fun ω => u⁻¹ * E i ω) ≤ _
    rw [M.cost_mul, inv_pow]
    refine (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hu2).le).trans (le_of_eq ?_)
    simp only
    rw [mul_add, inv_mul_cancel_left₀ hu2.ne']
  have hR : ∀ i, ∫ ω, D i ω ^ 2 ∂P ≤ 1 + (u ^ 2)⁻¹ := by
    intro i
    have h1 := (M.total_le one (hD i).sq).trans (hcost i one (Finset.mem_insert_self _ _))
    rw [Price.budget_flat] at h1
    simp only [one, Price.flat, one_mul] at h1
    refine h1.trans (add_le_add_right ?_ _)
    refine mul_le_of_le_one_right (inv_pos.2 hu2).le ?_
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg i.2 : (0 : ℝ) ≤ i.2)]
  let l : Ultrafilter (Finset Price × ℕ) := Ultrafilter.of atTop
  have hl : (l : Filter (Finset Price × ℕ)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ρ, hρ, hfit⟩ := M.follow M l hD hR
  have hc : Continuous fun q : ℝ × ℝ => q.1 + u * q.2 := by fun_prop
  refine ⟨(ρ : Measure (ℝ × ℝ)).map fun q => q.1 + u * q.2, M.mem_free.2 fun k ε hε => ?_, ?_⟩
  · have hev : ∀ᶠ i in l, M.cost k (D i) ≤ k.budget + ε / 2 := by
      have h1 : Tendsto (fun m : ℕ => (u ^ 2)⁻¹ * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (u ^ 2)⁻¹
      obtain ⟨m, hm⟩ := eventually_atTop.1 (h1.eventually_le_const (half_pos hε))
      refine hl ((eventually_ge_atTop (({k} : Finset Price), m)).mono fun i hi => ?_)
      refine (hcost i k (Finset.mem_insert_of_mem (hi.1 (Finset.mem_singleton_self k)))).trans ?_
      exact add_le_add_right (hm i.2 hi.2) _
    obtain ⟨D', d1, d2, d3⟩ := hfit k _ hev (ε / 2) (half_pos hε)
    refine ⟨D', d1, ?_, by linarith⟩
    rw [← d2, Measure.map_map hc.measurable (M.path_admits.meas.prodMk d1.meas)]
    rfl
  · -- the band stays empty
    have hF : IsClosed {q : ℝ × ℝ | a ≤ |q.1 + u * q.2|} :=
      isClosed_le continuous_const (by fun_prop)
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hF
    have h2 : ∀ i, (M.joint (D i) (hD i) : Measure (ℝ × ℝ)) {q | a ≤ |q.1 + u * q.2|} = 1 := by
      intro i
      change (P.map fun ω => (M.path 1 ω, D i ω)) {q | a ≤ |q.1 + u * q.2|} = 1
      rw [Measure.map_apply (M.path_admits.meas.prodMk (hD i).meas) hF.measurableSet]
      have : (fun ω => (M.path 1 ω, D i ω)) ⁻¹' {q : ℝ × ℝ | a ≤ |q.1 + u * q.2|} = univ := by
        refine eq_univ_of_forall fun ω => ?_
        change a ≤ |M.path 1 ω + u * (u⁻¹ * E i ω)|
        rw [mul_inv_cancel_left₀ hu.ne']; exact e2 i ω
      rw [this, measure_univ]
    simp_rw [h2] at h1
    rw [limsup_const] at h1
    have h3 := (prob_compl_eq_zero_iff hF.measurableSet).2 (le_antisymm prob_le_one h1)
    exact (ae_map_iff hc.aemeasurable (measurableSet_le measurable_const (by fun_prop))).2 h3

omit [IsProbabilityMeasure P] in
/-- A law in the region outside the band bounds the height. -/
theorem Motion.free_bound {a u : ℝ} (hu : 0 < u) {ν : Measure ℝ} (hν : ν ∈ M.free u)
    (ha : ∀ᵐ x ∂ν, a ≤ |x|) (k : Price) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, M.Admits D ∧ (∀ᵐ ω ∂P, a ≤ |M.path 1 ω + D ω|) ∧
      M.cost k D ≤ u ^ 2 * k.budget + ε := by
  have hu2 : 0 < u ^ 2 := by positivity
  obtain ⟨D, d1, d2, d3⟩ := M.mem_free.1 hν k (ε / u ^ 2) (by positivity)
  refine ⟨_, d1.mul u, ?_, ?_⟩
  · rw [← d2] at ha
    exact (ae_map_iff (M.path_admits.meas.add (d1.meas.const_mul u)).aemeasurable
      (measurableSet_le measurable_const (by fun_prop))).1 ha
  · rw [M.cost_mul]
    refine (mul_le_mul_of_nonneg_left d3 hu2.le).trans (le_of_eq ?_)
    field_simp

/-- **The price formula for unrestricted search.** The region contains a law outside the band
exactly when `u²` is at least the height. -/
theorem Motion.free_price {a u : ℝ} (hu : 0 < u) :
    (∃ ν ∈ M.free u, ∀ᵐ x ∂ν, a ≤ |x|) ↔ M.height a ≤ ENNReal.ofReal (u ^ 2) := by
  rw [M.height_le_iff (sq_nonneg u)]
  exact ⟨fun ⟨ν, h1, h2⟩ k ε hε => M.free_bound hu h1 h2 k hε, fun h => M.free_attained hu h⟩

/-- Displacements can be moved to any other Brownian motion. -/
theorem Motion.transport (M' : Motion P') {D : Ω → ℝ} (hD : M.Admits D) (k : Price) {ε : ℝ}
    (hε : 0 < ε) : ∃ D', M'.Admits D' ∧
      P'.map (fun ω => (M'.path 1 ω, D' ω)) = P.map (fun ω => (M.path 1 ω, D ω)) ∧
      M'.cost k D' ≤ M.cost k D + ε := by
  obtain ⟨ρ, h1, h2⟩ := M.follow M' (pure () : Ultrafilter Unit) (D := fun _ => D) (fun _ => hD)
    (R := ∫ ω, D ω ^ 2 ∂P) (fun _ => le_rfl)
  have h3 : ρ = M.joint D hD := tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨D', d1, d2, d3⟩ := h2 k _ (Eventually.of_forall fun _ => le_rfl) ε hε
  exact ⟨D', d1, by rw [d2, h3]; rfl, d3⟩

lemma Motion.free_sub (M' : Motion P') (u : ℝ) : M.free u ⊆ M'.free u := by
  refine fun ν hν => M'.mem_free.2 fun k ε hε => ?_
  obtain ⟨D, d1, d2, d3⟩ := M.mem_free.1 hν k (ε / 2) (half_pos hε)
  obtain ⟨D', e1, e2, e3⟩ := M.transport M' d1 k (half_pos hε)
  refine ⟨D', e1, ?_, by linarith⟩
  have hc : Measurable fun q : ℝ × ℝ => q.1 + u * q.2 := by fun_prop
  have h1 := congrArg (Measure.map fun q : ℝ × ℝ => q.1 + u * q.2) e2
  rw [Measure.map_map hc (M'.path_admits.meas.prodMk e1.meas),
    Measure.map_map hc (M.path_admits.meas.prodMk d1.meas)] at h1
  exact h1.trans d2

/-- The region does not depend on the Brownian motion. -/
theorem Motion.free_eq (M' : Motion P') (u : ℝ) : M.free u = M'.free u :=
  Subset.antisymm (M.free_sub M' u) (M'.free_sub M u)

lemma Motion.height_sub (M' : Motion P') (a : ℝ) : M'.height a ≤ M.height a := by
  rcases eq_or_ne (M.height a) ⊤ with h | h
  · rw [h]; exact le_top
  have h1 := (M.height_le_iff (a := a) ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal h).ge
  rw [← ENNReal.ofReal_toReal h]
  refine (M'.height_le_iff ENNReal.toReal_nonneg).2 fun k ε hε => ?_
  obtain ⟨D, d1, d2, d3⟩ := h1 k (ε / 2) (half_pos hε)
  obtain ⟨D', e1, e2, e3⟩ := M.transport M' d1 k (half_pos hε)
  refine ⟨D', e1, ?_, by linarith⟩
  have hs : MeasurableSet {q : ℝ × ℝ | a ≤ |q.1 + q.2|} :=
    measurableSet_le measurable_const (by fun_prop)
  have h2 := (ae_map_iff (M.path_admits.meas.prodMk d1.meas).aemeasurable hs).2 d2
  rw [← e2] at h2
  exact (ae_map_iff (M'.path_admits.meas.prodMk e1.meas).aemeasurable hs).1 h2

/-- The height does not depend on the Brownian motion. -/
theorem Motion.height_eq (M' : Motion P') (a : ℝ) : M.height a = M'.height a :=
  le_antisymm (M'.height_sub M a) (M.height_sub M' a)

end

end Band
