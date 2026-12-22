import Outside

/-! Prices for unrestricted search. A Brownian motion on `[0, 1]` comes with a filtration and a
uniform seed known at time zero. The cost of a displacement charges the errors of its predictions
with the increments of the price. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped Matrix ENNReal unitInterval
namespace Band
open Access (Input inputs before Schedule)

/-- A Brownian motion on `[0, 1]` for a filtration, and a uniform seed known at time zero. Only the
finite dimensional laws matter here, so continuity of the paths is not required. -/
structure Motion {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) where
  past : ℝ → MeasurableSpace Ω
  path : ℝ → Ω → ℝ
  seed : Ω → I
  le : ∀ t, past t ≤ m
  mono : Monotone past
  zero : ∀ ω, path 0 ω = 0
  known : ∀ t ∈ Icc (0 : ℝ) 1, Measurable[past t] (path t)
  fresh : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    Indep (past s) (MeasurableSpace.comap (fun ω => path t ω - path s ω) inferInstance) P
  step : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    P.map (fun ω => path t ω - path s ω) = gaussianReal 0 (t - s).toNNReal
  seed_known : Measurable[past 0] seed
  seed_law : P.map seed = volume

/-- A price for unrestricted search: positive, continuous and nondecreasing, with concave
reciprocal. Only its values on `[0, 1]` matter. -/
structure Price where
  val : ℝ → ℝ
  cont : Continuous val
  mono : Monotone val
  pos : ∀ t, 0 < val t
  conc : ConcaveOn ℝ (Icc 0 1) fun t => (val t)⁻¹

/-- The increments of a price as a measure. -/
def Price.clock (k : Price) : StieltjesFunction ℝ where
  toFun := k.val
  mono' := k.mono
  right_continuous' := fun _ => k.cont.continuousWithinAt

/-- The mean of a price. -/
def Price.budget (k : Price) : ℝ := ∫ t in (0 : ℝ)..1, k.val t

section
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}

/-- Mean square error of the best prediction at time `t`. -/
def Motion.miss (M : Motion P) (D : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, (D ω - (P[D | M.past t]) ω) ^ 2 ∂P

/-- The cost of a displacement for a price. -/
def Motion.cost (M : Motion P) (k : Price) (D : Ω → ℝ) : ℝ :=
  k.val 0 * ∫ ω, D ω ^ 2 ∂P + ∫ t in (0 : ℝ)..1, M.miss D t ∂k.clock.measure

/-- Square integrable and known at time one. -/
structure Motion.Admits (M : Motion P) (D : Ω → ℝ) : Prop where
  known : Measurable[M.past 1] D
  sq : MemLp D 2 P

variable (M : Motion P) {D : Ω → ℝ}

lemma Motion.Admits.meas {M : Motion P} (h : M.Admits D) : Measurable D :=
  h.known.mono (M.le 1) le_rfl

lemma Motion.path_meas {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Measurable (M.path t) :=
  (M.known t ht).mono (M.le t) le_rfl

lemma Motion.path_admits : M.Admits (M.path 1) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨M.known 1 h1, ?_⟩
  have h := M.step 0 1 le_rfl zero_le_one le_rfl
  simp only [M.zero, sub_zero] at h
  have h2 : MemLp (id : ℝ → ℝ) 2 (P.map (M.path 1)) := by rw [h]; exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id (M.path_meas h1).aemeasurable).1 h2

lemma Motion.Admits.add {M : Motion P} {E : Ω → ℝ} (h : M.Admits D) (h' : M.Admits E) :
    M.Admits fun ω => D ω + E ω := ⟨h.known.add h'.known, h.sq.add h'.sq⟩

lemma Motion.Admits.sub {M : Motion P} {E : Ω → ℝ} (h : M.Admits D) (h' : M.Admits E) :
    M.Admits fun ω => D ω - E ω := ⟨h.known.sub h'.known, h.sq.sub h'.sq⟩

lemma Motion.Admits.mul {M : Motion P} (h : M.Admits D) (c : ℝ) :
    M.Admits fun ω => c * D ω := ⟨h.known.const_mul c, h.sq.const_mul c⟩

/-! ### Errors of prediction -/

lemma Motion.miss_nonneg (t : ℝ) : 0 ≤ M.miss D t := integral_nonneg fun _ => sq_nonneg _

variable [IsProbabilityMeasure P]

/-- The conditional expectation is the best predictor. -/
lemma Motion.miss_le (hD : MemLp D 2 P) {t : ℝ} {G : Ω → ℝ} (hG : MemLp G 2 P)
    (hGm : Measurable[M.past t] G) : M.miss D t ≤ ∫ ω, (D ω - G ω) ^ 2 ∂P :=
  Access.condExp_best (M.le t) hD hG hGm.stronglyMeasurable

lemma Motion.miss_anti (hD : MemLp D 2 P) : Antitone (M.miss D) := fun s t hst =>
  M.miss_le hD (hD.condExp (by norm_num))
    ((stronglyMeasurable_condExp.mono (M.mono hst)).measurable)

lemma Motion.miss_total (hD : MemLp D 2 P) (t : ℝ) : M.miss D t ≤ ∫ ω, D ω ^ 2 ∂P := by
  have h := M.miss_le hD (t := t) (G := fun _ => 0) MemLp.zero measurable_const
  simpa using h

lemma Motion.miss_one (hD : M.Admits D) : M.miss D 1 = 0 := by
  have h : P[D | M.past 1] = D := condExp_of_stronglyMeasurable (M.le 1)
    hD.known.stronglyMeasurable (hD.sq.integrable (by norm_num))
  simp [Motion.miss, h]

omit [IsProbabilityMeasure P] in
lemma Motion.miss_mul (c t : ℝ) : M.miss (fun ω => c * D ω) t = c ^ 2 * M.miss D t := by
  rw [Motion.miss, Motion.miss, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [condExp_smul (μ := P) c D (M.past t)] with ω hω
  have h1 : (P[fun ω => c * D ω | M.past t]) ω = c * (P[D | M.past t]) ω := by
    have e : (fun ω => c * D ω) = c • D := by funext ω; simp
    rw [e]; simpa [Pi.smul_apply] using hω
  rw [h1]; ring

omit [IsProbabilityMeasure P] in
lemma Motion.cost_mul (k : Price) (c : ℝ) :
    M.cost k (fun ω => c * D ω) = c ^ 2 * M.cost k D := by
  have h1 : ∫ ω, (c * D ω) ^ 2 ∂P = c ^ 2 * ∫ ω, D ω ^ 2 ∂P := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  simp only [Motion.cost]
  simp_rw [M.miss_mul, h1]
  rw [intervalIntegral.integral_const_mul]; ring

end

/-! ### The motion on a grid -/

section
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} (M : Motion P) {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ}

lemma sched_mono (hS : Schedule J S) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) :
    S i 0 0 ≤ S j 0 0 := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h := (hS.mono j (by omega)).diag_nonneg (i := 0)
    rw [Matrix.sub_apply] at h
    linarith [ih (by omega)]

lemma sched_mem (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) : S j 0 0 ∈ Icc (0 : ℝ) 1 := by
  have h0 := sched_mono hS (Nat.zero_le j) hj
  have h1 := sched_mono hS hj le_rfl
  rw [hS.zero] at h0; rw [hS.one] at h1
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- The seed and the increments along a schedule. -/
def Motion.sample (J : ℕ) (S : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (ω : Ω) : Input 1 J :=
  (M.seed ω, fun j _ => M.path (S (j + 1) 0 0) ω - M.path (S j 0 0) ω)

/-- What is known on the grid before a step is known to the motion. -/
lemma Motion.sample_before (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) :
    @Measurable _ _ (M.past (S j 0 0)) (before 1 J j) (M.sample J S) := by
  refine measurable_comap_iff.2 ?_
  have h0 := (sched_mem hS hj).1
  have h1 : Measurable[M.past (S j 0 0)] M.seed := M.seed_known.mono (M.mono h0) le_rfl
  suffices h2 : Measurable[M.past (S j 0 0)] fun ω => fun i : {i : Fin J // i.1 < j} =>
      (M.sample J S ω).2 i.1 from h1.prodMk h2
  refine @measurable_pi_lambda _ _ _ (M.past (S j 0 0)) _ _ fun i =>
    @measurable_pi_lambda _ _ _ (M.past (S j 0 0)) _ _ fun _ => ?_
  have hi : i.1.1 + 1 ≤ j := i.2
  exact ((M.known _ (sched_mem hS (hi.trans hj))).mono
    (M.mono (sched_mono hS hi hj)) le_rfl).sub
    ((M.known _ (sched_mem hS (by omega))).mono
      (M.mono (sched_mono hS (by omega) hj)) le_rfl)

lemma Motion.sample_meas (hS : Schedule J S) : Measurable (M.sample J S) := by
  refine Measurable.prodMk (M.seed_known.mono (M.le 0) le_rfl) ?_
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun _ => ?_
  exact (M.path_meas (sched_mem hS i.2)).sub (M.path_meas (sched_mem hS i.2.le))

lemma gauss_line {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.PosSemidef) :
    Access.gauss A = (gaussianReal 0 (A 0 0).toNNReal).map fun x (_ : Fin 1) => x := by
  have h := gauss_coord hA
  rw [gauss] at h
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : ((fun x (_ : Fin 1) => x) ∘ fun x : Fin 1 → ℝ => x 0) = id := by
    funext x i; simp [Subsingleton.elim i 0]
  rw [e, Measure.map_id]

/-- The seed and the increments along a schedule have the law of the inputs of the grid. -/
lemma Motion.sample_law [IsProbabilityMeasure P] (hS : Schedule J S) : P.map (M.sample J S) = inputs J S := by
  have hm := M.sample_meas hS
  have hs : Measurable M.seed := M.seed_known.mono (M.le 0) le_rfl
  rw [inputs]
  refine (Measure.prod_eq_generateFrom generateFrom_measurableSet generateFrom_pi
    isPiSystem_measurableSet isPiSystem_pi (volume : Measure I).toFiniteSpanningSetsIn
    ⟨fun _ => univ, fun _ => ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩,
      fun _ => measure_lt_top _ _, iUnion_const _⟩ ?_).symm
  rintro s hs' _ ⟨b, hb, rfl⟩
  have hs' : MeasurableSet s := hs'
  have hb : ∀ j, MeasurableSet (b j) := fun j => hb j (mem_univ j)
  let γ : ℕ → ℝ≥0∞ := fun j => if h : j < J then
    Access.gauss (S (j + 1) - S j) (b ⟨j, h⟩) else 1
  let E : ℕ → Set Ω := fun m => {ω | M.seed ω ∈ s ∧
    ∀ j : Fin J, j.1 < m → (M.sample J S ω).2 j ∈ b j}
  have key : ∀ m ≤ J, P (E m) = volume s * ∏ j ∈ Finset.range m, γ j := by
    intro m hm'
    induction m with
    | zero =>
      have : E 0 = M.seed ⁻¹' s := by ext ω; simp [E]
      rw [this, ← Measure.map_apply hs hs', M.seed_law]; simp
    | succ m ih =>
      have hmJ : m < J := hm'
      have h1 : E (m + 1) = E m ∩ (fun ω => M.path (S (m + 1) 0 0) ω - M.path (S m 0 0) ω) ⁻¹'
          ((fun x (_ : Fin 1) => x) ⁻¹' b ⟨m, hmJ⟩) := by
        ext ω
        simp only [E, mem_ofPred_eq, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨h2, h3⟩
          exact ⟨⟨h2, fun j hj => h3 j (by omega)⟩, h3 ⟨m, hmJ⟩ (Nat.lt_succ_self m)⟩
        · rintro ⟨⟨h2, h3⟩, h4⟩
          refine ⟨h2, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
          · exact h3 j h
          · have : j = ⟨m, hmJ⟩ := Fin.ext h
            rw [this]; exact h4
      have h2 : MeasurableSet[M.past (S m 0 0)] (E m) := by
        have h3 : E m = (M.sample J S) ⁻¹' {p | p.1 ∈ s ∧ ∀ j : Fin J, j.1 < m → p.2 j ∈ b j} :=
          rfl
        rw [h3]
        refine M.sample_before hS hmJ.le ⟨{q | q.1 ∈ s ∧ ∀ j : {i : Fin J // i.1 < m}, q.2 j ∈
          b j.1}, ?_, ?_⟩
        · refine (measurable_fst hs').inter ?_
          have : {q : I × ({i : Fin J // i.1 < m} → Fin 1 → ℝ) |
              ∀ j : {i : Fin J // i.1 < m}, q.2 j ∈ b j.1} =
              ⋂ j : {i : Fin J // i.1 < m}, {q | q.2 j ∈ b j.1} := by ext q; simp
          change MeasurableSet {q : I × ({i : Fin J // i.1 < m} → Fin 1 → ℝ) |
            ∀ j : {i : Fin J // i.1 < m}, q.2 j ∈ b j.1}
          rw [this]
          exact MeasurableSet.iInter fun j =>
            ((measurable_pi_apply j).comp measurable_snd) (hb j.1)
        · ext p; simp
      have hbm : MeasurableSet ((fun x (_ : Fin 1) => x) ⁻¹' b ⟨m, hmJ⟩ : Set ℝ) :=
        (by fun_prop : Measurable fun (x : ℝ) (_ : Fin 1) => x) (hb _)
      have h4 := (Indep_iff _ _ P).1 (M.fresh (S m 0 0) (S (m + 1) 0 0) (sched_mem hS hmJ.le).1
        (sched_mono hS (Nat.le_succ m) hmJ) (sched_mem hS hmJ).2) (E m) _ h2 ⟨_, hbm, rfl⟩
      have hdm : Measurable fun ω => M.path (S (m + 1) 0 0) ω - M.path (S m 0 0) ω :=
        (M.path_meas (sched_mem hS hmJ)).sub (M.path_meas (sched_mem hS hmJ.le))
      have h5 : P ((fun ω => M.path (S (m + 1) 0 0) ω - M.path (S m 0 0) ω) ⁻¹'
          ((fun x (_ : Fin 1) => x) ⁻¹' b ⟨m, hmJ⟩)) = γ m := by
        rw [← Measure.map_apply hdm hbm, M.step _ _ (sched_mem hS hmJ.le).1
          (sched_mono hS (Nat.le_succ m) hmJ) (sched_mem hS hmJ).2]
        simp only [γ, dif_pos hmJ]
        rw [gauss_line (hS.mono m hmJ), Measure.map_apply (by fun_prop) (hb _), Matrix.sub_apply]
      rw [h1, h4, ih hmJ.le, h5, Finset.prod_range_succ, mul_assoc]
  rw [Measure.map_apply hm (hs'.prod (MeasurableSet.univ_pi hb)), Measure.pi_pi]
  have e1 : M.sample J S ⁻¹' s ×ˢ univ.pi b = E J := by
    ext ω; simp [E, Motion.sample]
  rw [e1, key J le_rfl, Finset.prod_range]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by simp [γ]

lemma Motion.sample_walk (hS : Schedule J S) {n : ℕ} (hn : n ≤ J) (ω : Ω) :
    walk n (M.sample J S ω) = M.path (S n 0 0) ω := by
  have h1 : walk n (M.sample J S ω) = ∑ j ∈ Finset.range n,
      (M.path (S (j + 1) 0 0) ω - M.path (S j 0 0) ω) := by
    rw [walk]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dif_pos ((Finset.mem_range.1 hj).trans_le hn)]; rfl
  rw [h1, Finset.sum_range_sub fun j => M.path (S j 0 0) ω, hS.zero]
  simp [M.zero]

end

end Band
