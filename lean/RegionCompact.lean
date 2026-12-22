import CoarseRows
import WideCompact

/-! The region of noise-stable procedures is weakly compact, as stated in Section 2. A weak limit of
output laws is seen on coarse grids whose size does not depend on the fine grids. The rows on such a
grid have a weak limit with independent blocks and the residual bounds of a limiting schedule, so
the limit of the output laws is close to the output law of a delayed displacement. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access (Input inputs before Schedule Delayed probe W2 region outputs outputLaw)

variable {r : ℕ} {u : ℝ}

/-- Matrices between zero and the identity have a limit along an ultrafilter. -/
lemma matrix_limit {α : Type*} (l : Ultrafilter α) {A : α → Matrix (Fin r) (Fin r) ℝ}
    (h0 : ∀ k, (A k).PosSemidef) (h1 : ∀ k, (1 - A k).PosSemidef) :
    ∃ B, Tendsto A l (𝓝 B) := by
  have h : ∀ i j, ∃ b, Tendsto (fun k => A k i j) l (𝓝 b) := fun i j => by
    obtain ⟨b, -, hb⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      (l.map fun k => A k i j) (by
        rw [le_principal_iff]
        exact mem_map.2 (Eventually.of_forall fun k =>
          abs_le.1 (Access.entry_le (h0 k) (h1 k) i j)))
    exact ⟨b, hb⟩
  choose B hB using h
  exact ⟨B, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hB i j⟩

lemma form_tendsto {α : Type*} {l : Filter α} {A : α → Matrix (Fin r) (Fin r) ℝ}
    {B : Matrix (Fin r) (Fin r) ℝ} (h : Tendsto A l (𝓝 B)) (a : Fin r → ℝ) :
    Tendsto (fun k => a ⬝ᵥ A k *ᵥ a) l (𝓝 (a ⬝ᵥ B *ᵥ a)) := by
  have hc : Continuous fun M : Matrix (Fin r) (Fin r) ℝ => a ⬝ᵥ M *ᵥ a :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact (hc.tendsto B).comp h

lemma psd_limit {α : Type*} {l : Filter α} [NeBot l] {A : α → Matrix (Fin r) (Fin r) ℝ}
    {B : Matrix (Fin r) (Fin r) ℝ} (h : Tendsto A l (𝓝 B)) (h0 : ∀ k, (A k).PosSemidef) :
    B.PosSemidef := by
  refine Access.Gauge.psd_of_form ?_ fun a =>
    ge_of_tendsto (form_tendsto h a) (Eventually.of_forall fun k => form_nonneg (h0 k) a)
  have h1 : Tendsto (fun k => (A k)ᵀ) l (𝓝 Bᵀ) := (continuous_id.matrix_transpose.tendsto B).comp h
  refine tendsto_nhds_unique (h1.congr fun k => ?_) h
  have h2 : (A k)ᴴ = A k := (h0 k).isHermitian
  rwa [conjTranspose_eq_transpose_of_trivial] at h2

/-- Rows with bounded second moments, whose outputs converge weakly, have a weak limit with the
limiting output. Means of cosines converge, and bounds on second moments are kept. -/
lemma rows_converge {α : Type*} (l : Ultrafilter α) {n : ℕ} {Ω : α → Type}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {R : ∀ k, Ω k → Access.Rows r n} (hR : ∀ k, Measurable (R k)) (h2 : ∀ k, MemLp (R k) 2 (P k))
    {M : ℝ} (hM : ∀ k, ∫ p, ‖R k p‖ ^ 2 ∂(P k) ≤ M) {μ : α → ProbabilityMeasure (Fin r → ℝ)}
    {ν : ProbabilityMeasure (Fin r → ℝ)} (h : Tendsto μ l (𝓝 ν))
    (hout : ∀ k, (μ k : Measure (Fin r → ℝ)) = (P k).map fun p => Access.out u (R k p)) :
    ∃ ρ : ProbabilityMeasure (Access.Rows r n),
      MemLp (fun x => x) 2 (ρ : Measure (Access.Rows r n)) ∧
      (ρ : Measure (Access.Rows r n)).map (Access.out u) = ν ∧
      (∀ f : Access.Rows r n → ℝ, Continuous f →
        Tendsto (fun k => ∫ p, Real.cos (f (R k p)) ∂(P k)) l
          (𝓝 (∫ x, Real.cos (f x) ∂(ρ : Measure (Access.Rows r n))))) ∧
      ∀ F : Access.Rows r n → Fin r → ℝ, Continuous F →
        (∀ k, MemLp (fun p => F (R k p)) 2 (P k)) → ∀ (a : Fin r → ℝ) (A : ℝ),
        (∀ᶠ k in l, ∫ p, (a ⬝ᵥ F (R k p)) ^ 2 ∂(P k) ≤ A) →
        ∫ x, (a ⬝ᵥ F x) ^ 2 ∂(ρ : Measure (Access.Rows r n)) ≤ A := by
  let κ : α → ProbabilityMeasure (Access.Rows r n) := fun k =>
    ⟨(P k).map (R k), Measure.isProbabilityMeasure_map (hR k).aemeasurable⟩
  have hint : ∀ k {F : Access.Rows r n → ℝ}, Continuous F →
      ∫ x, F x ∂(κ k : Measure (Access.Rows r n)) = ∫ p, F (R k p) ∂(P k) :=
    fun k F hF => integral_map (hR k).aemeasurable hF.aestronglyMeasurable
  have hi : ∀ k, Integrable (fun x : Access.Rows r n => ‖x‖ ^ 2) (κ k : Measure _) := fun k =>
    (integrable_map_measure (by fun_prop) (hR k).aemeasurable).2
      ((h2 k).integrable_norm_pow two_ne_zero)
  have hM' : ∀ k, ∫ x, ‖x‖ ^ 2 ∂(κ k : Measure (Access.Rows r n)) ≤ M := fun k =>
    (hint k (by fun_prop)).trans_le (hM k)
  obtain ⟨ρ, hρ⟩ := Access.limit_exists l hi hM'
  refine ⟨ρ, ?_, ?_, fun f hf => ?_, fun F hF hF2 a A hA => ?_⟩
  · have h1 := (Access.weak_le hρ (F := fun x => ‖x‖ ^ 2) (by fun_prop) (fun x => sq_nonneg _) hi
      (Eventually.of_forall hM')).1
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 h1
  · have hco : Continuous (Access.out u : Access.Rows r n → Fin r → ℝ) := by
      unfold Access.out Access.incr Access.disp; fun_prop
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous κ ρ hρ hco
    have h3 : ∀ k, (κ k).map hco.aemeasurable = μ k := fun k => by
      refine Subtype.ext ?_
      change ((P k).map (R k)).map (Access.out u) = μ k
      rw [Measure.map_map hco.measurable (hR k), hout k]
      rfl
    have h4 : ρ.map hco.aemeasurable = ν := tendsto_nhds_unique (h1.congr h3) h
    rw [← h4]
    rfl
  · let F : BoundedContinuousFunction (Access.Rows r n) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.cos (f x))
        (Real.continuous_cos.comp hf) 1 fun x => by simpa using Real.abs_cos_le_one _
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ F).congr fun k => ?_
    exact hint k (Real.continuous_cos.comp hf)
  · have hc : Continuous fun x => (a ⬝ᵥ F x) ^ 2 := by unfold dotProduct; fun_prop
    refine (Access.weak_le hρ hc (fun x => sq_nonneg _) (fun k => ?_)
      (hA.mono fun k hk => (hint k hc).trans_le hk)).2
    exact (integrable_map_measure hc.aestronglyMeasurable (hR k).aemeasurable).2
      (Access.memLp_dotProduct (hF2 k) a).integrable_sq

/-- Rows with independent blocks and the bounds of a schedule, up to `e`, have an output close to
that of a delayed displacement. -/
lemma near_of_rows {m : ℕ} {T : ℕ → Matrix (Fin r) (Fin r) ℝ} (hT : Schedule (m + 1) T) {e : ℝ}
    (he0 : 0 < e) (he1 : e < 1) {ρ : Measure (Access.Rows r (m + 1))} [IsProbabilityMeasure ρ]
    (h2 : MemLp (fun x => x) 2 ρ)
    (htest : ∀ (j : Fin (m + 1)) (s t : Fin (m + 1) → Fin r → ℝ) (v : Fin r → ℝ) (θ : ℝ),
      ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂ρ =
        Real.exp (-(v ⬝ᵥ (T (j + 1) - T j) *ᵥ v) / 2) * ∫ x, Real.cos (θ + probe j s t x) ∂ρ)
    (hZ : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ Access.incr x) ^ 2 ∂ρ ≤ a ⬝ᵥ a)
    (hD : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ Access.disp x) ^ 2 ∂ρ ≤ a ⬝ᵥ a + e / 2 * (a ⬝ᵥ a))
    (hres : ∀ i < m, ∀ a : Fin r → ℝ,
      ∫ x, (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂ρ ≤
        a ⬝ᵥ (1 - T (i + 1)) *ᵥ a + e * (a ⬝ᵥ a)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν ∈ outputs r u, W2 (ρ.map (Access.out u)) ν ≤
      ENNReal.ofReal (δ + √(e * (r * (6 + 8 * u ^ 2)))) := by
  have h0 := fun a : Fin r → ℝ => mul_nonneg he0.le (Access.Exposure.dot_self_nonneg a)
  have h := Access.limit_loose hT (c := 0) (e := e) u le_rfl he0 (Ultrafilter.of (atTop : Filter ℕ))
    (fun _ => ρ) (M := ∫ x, ‖x‖ ^ 2 ∂ρ) (fun _ => h2) (fun _ => le_rfl)
    (fun j s t v θ _ => by rw [htest, sub_self]; exact tendsto_const_nhds)
    (fun ε hε => Eventually.of_forall fun _ a => by
      have := mul_nonneg hε.le (Access.Exposure.dot_self_nonneg a)
      linarith [hZ a])
    (Eventually.of_forall fun _ a => by
      rw [zero_smul, sub_zero, one_mulVec]
      linarith [hD a])
    (fun i hi => Eventually.of_forall fun _ a => hres i hi a) hδ
  obtain ⟨-, D₁, hD₁, hn⟩ := h.exists
  obtain ⟨T', D₂, hT', hD₂, hn'⟩ := Access.tighten hT (u := u) le_rfl (fun _ => rfl)
    he0 he1 he0.le le_rfl hD₁
  rw [zero_smul, sub_zero] at hD₂
  have hm : Measurable D₁ := hD₁.meas.mono (Access.before_le r _ _) le_rfl
  have hp : IsProbabilityMeasure (outputLaw (m + 1) T u D₁) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  refine ⟨_, ⟨m + 1, T', D₂, hT', hD₂, rfl⟩, (Access.W2_triangle _ _ _).trans
    ((add_le_add hn hn').trans (le_of_eq ?_))⟩
  rw [← ENNReal.ofReal_add hδ.le (Real.sqrt_nonneg _)]

/-- **A weak limit of output laws belongs to the region.** -/
theorem outputs_limit {α : Type*} (l : Ultrafilter α) {μ : α → ProbabilityMeasure (Fin r → ℝ)}
    {ν : ProbabilityMeasure (Fin r → ℝ)} (h : Tendsto μ l (𝓝 ν))
    (hμ : ∀ k, (μ k : Measure (Fin r → ℝ)) ∈ outputs r u) :
    (ν : Measure (Fin r → ℝ)) ∈ region r u := by
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (2 * δ) < ε := by
    rcases eq_or_ne ε ∞ with rfl | h
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · have h4 := ENNReal.toReal_pos hε.ne' h
      refine ⟨ε.toReal / 4, by positivity, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) h]; linarith
  -- the coarse grid
  obtain ⟨e, he0, he1, hec⟩ : ∃ e : ℝ, 0 < e ∧ e < 1 ∧ √(e * (r * (6 + 8 * u ^ 2))) ≤ δ := by
    set c : ℝ := r * (6 + 8 * u ^ 2)
    have hc0 : 0 ≤ c := by positivity
    refine ⟨min (1 / 2) (δ ^ 2 / (c + 1)), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), Real.sqrt_le_iff.2 ⟨hδ.le, ?_⟩⟩
    calc _ ≤ δ ^ 2 / (c + 1) * (c + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) hc0 (by positivity)
      _ = δ ^ 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (r : ℝ) ≤ m * e := by
    obtain ⟨m, hm⟩ := exists_nat_ge ((r : ℝ) / e)
    exact ⟨m, (div_le_iff₀ he0).1 hm⟩
  choose J S D hS hD hout using hμ
  choose τ hτ using fun k => exists_times (hS k) he0.le hm
  have hs : ∀ k, Schedule (m + 1 + 1) fun i => S k (τ k i) := fun k => (hτ k).schedule (hS k)
  -- the limiting schedule
  choose T hT using fun i => matrix_limit l (fun k => sched_psd (hS k) ((hτ k).le i))
    (fun k => sched_rest (hS k) ((hτ k).le i))
  have hTs : Schedule (m + 1 + 1) T :=
    ⟨tendsto_nhds_unique (hT 0) (tendsto_const_nhds.congr fun k => (hs k).zero.symm),
      tendsto_nhds_unique (hT _) (tendsto_const_nhds.congr fun k => (hs k).one.symm),
      fun j hj => psd_limit ((hT (j + 1)).sub (hT j)) fun k => (hs k).mono j hj⟩
  -- the limit of the rows satisfies the bounds of the limiting schedule
  have m2 := fun k => runRows_memLp (hτ k) (hS k) (hD k)
  have mid : ∀ k, MemLp (fun x => x) 2 ((inputs (J k) (S k)).map
      (runRows (S k) (D k) (τ k) (m + 1 + 1))) := fun k =>
    (memLp_map_measure_iff (by fun_prop) (m2 k).1.aemeasurable).2 (m2 k)
  obtain ⟨ρ, h2, hlaw, hcos, hsq⟩ := rows_converge (u := u) l
    (fun k => measurable_runRows (S := S k) (D := D k) (hτ k).mono (m + 1 + 1)) m2
    (fun k => (hτ k).moment (hS k) (hD k)) h fun k => by
      rw [hout k, outputLaw]
      congr 1
      funext p
      rw [Access.out, (hτ k).incr p, (hτ k).disp (hD k) p]
  suffices hn : ∃ ν' ∈ outputs r u, W2 ((ρ : Measure (Access.Rows r (m + 1 + 1))).map
      (Access.out u)) ν' ≤ ENNReal.ofReal (δ + √(e * (r * (6 + 8 * u ^ 2)))) by
    obtain ⟨ν', h3, h4⟩ := hn
    refine ⟨ν', h3, lt_of_le_of_lt ?_ hδε⟩
    rw [← hlaw]
    exact h4.trans (ENNReal.ofReal_le_ofReal (by linarith))
  refine near_of_rows hTs he0 he1 h2 (fun j s t v θ => ?_) (fun a => ?_) (fun a => ?_)
    (fun i hi a => ?_) hδ
  · have h1 : Continuous fun x : Access.Rows r (m + 1 + 1) =>
        θ + (probe j s t x + x.1 j ⬝ᵥ v) := by unfold dotProduct; fun_prop
    have h3 : Tendsto (fun k => Real.exp (-(v ⬝ᵥ (S k (τ k (j + 1)) - S k (τ k j)) *ᵥ v) / 2)) l
        (𝓝 (Real.exp (-(v ⬝ᵥ (T (j + 1) - T j) *ᵥ v) / 2))) :=
      (Real.continuous_exp.tendsto _).comp
        ((form_tendsto ((hT (j + 1)).sub (hT j)) v).neg.div_const 2)
    have h4 : Continuous fun x : Access.Rows r (m + 1 + 1) => θ + probe j s t x := by fun_prop
    have h5 := hcos _ h1
    have h6 := h3.mul (hcos _ h4)
    refine tendsto_nhds_unique h5 (h6.congr fun k => ?_)
    exact ((hτ k).test (hS k) j s t v θ).symm
  · have hc : Continuous (Access.incr : Access.Rows r (m + 1 + 1) → Fin r → ℝ) := by
      unfold Access.incr; fun_prop
    exact hsq Access.incr hc (fun k => (hτ k).incr_memLp (hS k)) a _
      (Eventually.of_forall fun k => ((hτ k).incr_sq (hS k) a).le)
  · have hc : Continuous (Access.disp : Access.Rows r (m + 1 + 1) → Fin r → ℝ) := by
      unfold Access.disp; fun_prop
    exact (hsq Access.disp hc (fun k => (hτ k).disp_memLp (hD k)) a _
      (Eventually.of_forall fun k => (hτ k).disp_sq (hD k) a)).trans
      (le_add_of_nonneg_right (mul_nonneg (half_pos he0).le (Access.Exposure.dot_self_nonneg a)))
  · have hcl : Continuous fun x : Access.Rows r (m + 1 + 1) =>
        ∑ j : Fin (m + 1 + 1), if i < j.1 then x.2 j else 0 := by
      refine continuous_finsetSum _ fun j _ => ?_
      split_ifs <;> fun_prop
    refine le_of_forall_pos_le_add fun η hη => hsq
      (fun x => ∑ j : Fin (m + 1 + 1), if i < j.1 then x.2 j else 0) hcl
      (fun k => (hτ k).later_memLp (hD k) hi.le) a _ ?_
    · have h1 : Tendsto (fun k => a ⬝ᵥ (1 - S k (τ k (i + 1))) *ᵥ a) l
          (𝓝 (a ⬝ᵥ (1 - T (i + 1)) *ᵥ a)) := form_tendsto (tendsto_const_nhds.sub (hT (i + 1))) a
      filter_upwards [h1.eventually (ge_mem_nhds (lt_add_of_pos_right _ hη))] with k hk
      have h2 := (hτ k).later_sq he0.le (hS k) (hD k) hi.le a
      linarith

/-- **The region is closed under weak convergence.** -/
theorem region_closed :
    IsClosed {μ : ProbabilityMeasure (Fin r → ℝ) | (μ : Measure (Fin r → ℝ)) ∈ region r u} := by
  set O := {μ : ProbabilityMeasure (Fin r → ℝ) | (μ : Measure (Fin r → ℝ)) ∈ outputs r u}
  refine isClosed_of_closure_subset fun ν hν => ?_
  have h1 : {μ : ProbabilityMeasure (Fin r → ℝ) | (μ : Measure (Fin r → ℝ)) ∈ region r u} ⊆
      closure O := fun μ hμ => by
    have h2 : ∀ k : ℕ, ∃ ν' : ProbabilityMeasure (Fin r → ℝ), ν' ∈ O ∧
        W2 (ν' : Measure (Fin r → ℝ)) μ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k => by
      obtain ⟨ν', h3, h4⟩ := hμ.2 (ENNReal.ofReal (1 / ((k : ℝ) + 1)))
        (ENNReal.ofReal_pos.2 (by positivity))
      exact ⟨⟨ν', Access.outputs_prob _ h3⟩, h3, (Access.W2_symm _ _).trans_le h4.le⟩
    choose f hf hd using h2
    refine mem_closure_of_tendsto (weak_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ?_ (fun _ => zero_le) hd)) (Eventually.of_forall hf)
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 : ν ∈ closure O := closure_minimal h1 isClosed_closure hν
  rw [mem_closure_iff_comap_neBot] at h2
  exact outputs_limit (Ultrafilter.of (comap ((↑) : O → ProbabilityMeasure (Fin r → ℝ)) (𝓝 ν)))
    (tendsto_comap.mono_left (Ultrafilter.of_le _)) fun k => k.2

/-- **The second moments in the region are bounded.** -/
theorem region_moment_le {μ : Measure (Fin r → ℝ)} (hμ : μ ∈ region r u) :
    ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂μ ≤ ENNReal.ofReal (4 * r * (1 + u ^ 2) + 2) := by
  obtain ⟨ν, ⟨J, S, D, hS, hD, rfl⟩, h2⟩ := hμ.2 (ENNReal.ofReal 1) (by simp)
  have h3 := transfer measurable_len dot_self (fun x y => by
    have h4 := len_two y (x - y)
    rwa [add_sub_cancel] at h4) one_pos h2
  have hm : Measurable fun p : Input r J => ∑ j, p.2 j + u • D p := by
    have := hD.meas; fun_prop
  have hZ : MemLp (fun p : Input r J => ∑ j, p.2 j) 2 (inputs J S) := by
    simp_rw [← runSum_total]
    exact runSum_memLp hS (Nat.zero_le _) le_rfl
  have i1 := Access.integrable_len hZ
  have i2 := Access.integrable_len hD.sq
  have b1 : ∫ p, (∑ j, p.2 j) ⬝ᵥ (∑ j, p.2 j) ∂(inputs J S) ≤ r * 1 :=
    len_from_forms hZ fun a => by
      simp_rw [← runSum_total]
      rw [runSum_sq hS (Nat.zero_le _) le_rfl, hS.one, hS.zero, sub_zero, one_mulVec, one_mul]
  have b2 : ∫ p, D p ⬝ᵥ D p ∂(inputs J S) ≤ r * 1 :=
    len_from_forms hD.sq fun a => by simpa using hD.total a
  have h5 : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂(outputLaw J S u D) ≤
      ENNReal.ofReal (2 * r * (1 + u ^ 2)) := by
    rw [outputLaw, lintegral_map measurable_len.ennreal_ofReal hm]
    refine (lintegral_mono (g := fun p => ENNReal.ofReal (2 * ((∑ j, p.2 j) ⬝ᵥ (∑ j, p.2 j)) +
      2 * u ^ 2 * (D p ⬝ᵥ D p))) fun p => ENNReal.ofReal_le_ofReal ?_).trans ?_
    · refine (len_two _ _).trans (le_of_eq ?_)
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    · refine (ofReal_integral_eq_lintegral_ofReal ((i1.const_mul 2).add (i2.const_mul (2 * u ^ 2)))
        (Eventually.of_forall fun p => add_nonneg (mul_nonneg zero_le_two (dot_self _))
          (mul_nonneg (by positivity : 0 ≤ 2 * u ^ 2) (dot_self _)))).symm.trans_le ?_
      refine ENNReal.ofReal_le_ofReal ?_
      refine (integral_add (i1.const_mul 2) (i2.const_mul (2 * u ^ 2))).trans_le ?_
      rw [integral_const_mul, integral_const_mul]
      have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 2 * u ^ 2)
      linarith
  refine h3.trans ((add_le_add (mul_le_mul_right h5 2) le_rfl).trans (le_of_eq ?_))
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **The region is weakly compact.** -/
theorem region_compact :
    IsCompact {μ : ProbabilityMeasure (Fin r → ℝ) | (μ : Measure (Fin r → ℝ)) ∈ region r u} :=
  compact_of_moment region_closed (C := 4 * r * (1 + u ^ 2) + 2) (by positivity)
    fun _ hμ => region_moment_le hμ

end Band
