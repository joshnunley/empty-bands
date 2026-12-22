import RateClock
import ScoreLaw
import FreeSearch
import PursuitCostform

/-! A schedule of the projection pursuit paper with one column is a price for unrestricted search,
seen through a change of time. The motion becomes a system of that paper, with equal budgets,
costs and least costs. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix WithLp
open Projection.Law (Sched System Systems gau second Joint)
open scoped ENNReal
namespace Band

section time
variable (S : Sched 1)

/-- The growth of the variance on a segment. -/
def growth (j : ℕ) : ℝ := S.a j 0 0

/-- The variance at a time of the schedule. -/
def elapsed (t : ℝ) : ℝ := S.cov t 0 0

lemma growth_nonneg (j : ℕ) : 0 ≤ growth S j := (S.psd j).diag_nonneg

lemma growth_one (j : ℕ) : S.a j = growth S j • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i k
  rw [Subsingleton.elim i 0, Subsingleton.elim k 0]; simp [growth]

lemma elapsed_eq (t : ℝ) : elapsed S t = ∑ j ∈ Finset.range S.m, Projection.Law.part (t - j) * growth S j := by
  simp [elapsed, Sched.cov, growth, Matrix.sum_apply]

lemma elapsed_mono : Monotone (elapsed S) := fun s t h => by
  rw [elapsed_eq, elapsed_eq]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (Projection.Law.part_mono (by linarith)) (growth_nonneg S j)

lemma elapsed_zero : elapsed S 0 = 0 := by
  rw [elapsed_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Projection.Law.part_of_le (by simp), zero_mul]

lemma growth_sum : ∑ j ∈ Finset.range S.m, growth S j = 1 := by
  have h := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0) S.sum
  simpa [Matrix.sum_apply, growth] using h

lemma elapsed_end : elapsed S S.m = 1 := by
  rw [elapsed_eq, ← growth_sum S]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : (j : ℝ) + 1 ≤ S.m := by exact_mod_cast Finset.mem_range.1 hj
  rw [Projection.Law.part_of_ge (by linarith), one_mul]

lemma elapsed_mem (t : ℝ) : elapsed S t ∈ Icc (0 : ℝ) 1 := by
  rw [elapsed_eq]
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (Projection.Law.part_nonneg _)
    (growth_nonneg S j), ?_⟩
  rw [← growth_sum S]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (growth_nonneg S j) (Projection.Law.part_le _)

lemma elapsed_step {j : ℕ} (hj : j < S.m) {t : ℝ} (h0 : (j : ℝ) ≤ t) (h1 : t ≤ j + 1) :
    elapsed S t = elapsed S j + growth S j * (t - j) := by
  have h := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (S.cov_step hj le_rfl (by linarith) h0 h1)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
  unfold elapsed growth
  linarith

/-- The number of segments completed strictly before a variance is reached. -/
def stage (s : ℝ) : ℕ :=
  ((Finset.range S.m).filter fun i : ℕ => elapsed S ((i : ℝ) + 1) < s).card

lemma stage_mono : Monotone (stage S) := fun s t h =>
  Finset.card_le_card fun i hi => by
    rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans_le h⟩

lemma stage_eq {j : ℕ} (hj : j < S.m) {s : ℝ} (hs : s ∈ Ioc (elapsed S j) (elapsed S (j + 1))) :
    stage S s = j := by
  have : ((Finset.range S.m).filter fun i : ℕ => elapsed S ((i : ℝ) + 1) < s) =
      Finset.range j := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra hij
      have h1 : (j : ℝ) + 1 ≤ i + 1 := by exact_mod_cast Nat.succ_le_succ (not_lt.1 hij)
      exact absurd (hs.2.trans (elapsed_mono S h1)) (not_le.2 h)
    · intro h
      have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact ⟨h.trans hj, (elapsed_mono S h1).trans_lt hs.1⟩
  rw [stage, this, Finset.card_range]

/-- The rate of the price as a function of the variance. -/
def pace (s : ℝ) : ℝ := S.lam (stage S s)

lemma pace_mono : Monotone (pace S) := S.mono.comp (stage_mono S)
lemma pace_nonneg (s : ℝ) : 0 ≤ pace S s := S.nonneg _
lemma last_pos : 0 < S.final 0 0 := S.pos.diag_pos

/-- The price for unrestricted search that belongs to a schedule. -/
def tariff : Price := Price.ofRate (last_pos S) (pace_mono S) (pace_nonneg S)

lemma pace_integral {j : ℕ} (hj : j < S.m) {t : ℝ} (h0 : (j : ℝ) ≤ t) (h1 : t ≤ j + 1) :
    ∫ s in elapsed S t..elapsed S (j + 1), pace S s = S.lam j * (growth S j * (j + 1 - t)) := by
  have h2 := elapsed_mono S h1
  rw [intervalIntegral.integral_of_le h2, setIntegral_congr_fun measurableSet_Ioc
    (g := fun _ => S.lam j) fun s hs => by
      rw [pace, stage_eq S hj ⟨(elapsed_mono S h0).trans_lt hs.1, hs.2⟩],
    ← intervalIntegral.integral_of_le h2, intervalIntegral.integral_const, smul_eq_mul,
    elapsed_step S hj h0 h1, elapsed_step S hj (by linarith) le_rfl]
  ring

lemma inv_drop {j : ℕ} (hj : j < S.m) {t : ℝ} (h0 : (j : ℝ) ≤ t) (h1 : t ≤ j + 1) :
    S.inv t 0 0 = S.inv (j + 1) 0 0 + S.lam j * (growth S j * (j + 1 - t)) := by
  have h := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (S.inv_segment hj h0 h1 (by linarith) le_rfl)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
  unfold growth
  linarith

lemma inv_grid (i : ℕ) : ∀ j : ℕ, j + i = S.m →
    S.inv j 0 0 = S.final 0 0 + ∫ s in elapsed S j..1, pace S s := by
  induction i with
  | zero =>
    intro j hj
    obtain rfl : j = S.m := by omega
    rw [elapsed_end, intervalIntegral.integral_same, add_zero, Sched.inv, Finset.sum_eq_zero,
      add_zero]
    intro i hi
    have : (i : ℝ) + 1 ≤ S.m := by exact_mod_cast Finset.mem_range.1 hi
    rw [Projection.Law.part_of_ge (by linarith), sub_self, mul_zero, zero_smul]
  | succ i ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    push_cast at h1
    have hi := rate_int (pace_mono S)
    rw [inv_drop S (j := j) (by omega) le_rfl (by linarith), h1,
      ← intervalIntegral.integral_add_adjacent_intervals (hi (elapsed S j) (elapsed S (j + 1)))
        (hi _ _), pace_integral S (j := j) (by omega) le_rfl (by linarith)]
    ring

lemma inv_time {j : ℕ} (hj : j < S.m) {t : ℝ} (h0 : (j : ℝ) ≤ t) (h1 : t ≤ j + 1) :
    S.inv t 0 0 = S.final 0 0 + ∫ s in elapsed S t..1, pace S s := by
  have h2 := inv_grid S (S.m - (j + 1)) (j + 1) (by omega)
  push_cast at h2
  have hi := rate_int (pace_mono S)
  rw [inv_drop S hj h0 h1, h2, ← intervalIntegral.integral_add_adjacent_intervals
    (hi (elapsed S t) (elapsed S (j + 1))) (hi _ _), pace_integral S hj h0 h1]
  ring

lemma price_time {j : ℕ} (hj : j < S.m) {t : ℝ} (h0 : (j : ℝ) ≤ t) (h1 : t ≤ j + 1) :
    S.price t = (tariff S).val (elapsed S t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have h2 := Price.ofRate_inv (last_pos S) (pace_mono S) (pace_nonneg S) (elapsed_mem S t)
  rw [← inv_time S hj h0 h1] at h2
  have h3 : S.inv t = ((tariff S).val (elapsed S t))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i k
    rw [Subsingleton.elim i 0, Subsingleton.elim k 0, tariff, h2]; simp
  rw [Sched.price, h3]
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, inv_mul_cancel₀ ((tariff S).pos _).ne', one_smul, one_mul]

lemma has_stage : 0 < S.m := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have := growth_sum S
  rw [h] at this; simp at this

/-- A change of variables on one segment. -/
lemma segment_integral (f : ℝ → ℝ) {j : ℕ} (hj : j < S.m) :
    ∫ t in (j : ℝ)..(j + 1), growth S j * f (elapsed S t) =
      ∫ s in elapsed S j..elapsed S (j + 1), f s := by
  have h : ∫ t in (j : ℝ)..(j + 1), growth S j * f (elapsed S t) =
      growth S j * ∫ t in (j : ℝ)..(j + 1),
        f (growth S j * t + (elapsed S j - growth S j * j)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    rw [elapsed_step S hj ht.1 ht.2]
    congr 2; ring
  rw [h, intervalIntegral.mul_integral_comp_mul_add, elapsed_step S hj (t := j + 1)
    (by linarith) le_rfl]
  congr 1 <;> ring

lemma segments_sum {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) :
    ∑ j ∈ Finset.range S.m, ∫ s in elapsed S j..elapsed S (j + 1), f s = ∫ s in (0 : ℝ)..1, f s := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun j : ℕ => elapsed S j) (n := S.m) fun j _ => hf _ _
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, elapsed_zero, elapsed_end] at h
  exact h

/-- The budgets agree. -/
lemma tariff_budget : (tariff S).budget = S.budget := by
  rw [Price.budget, ← segments_sum S fun a b => (tariff S).cont.intervalIntegrable a b,
    Sched.budget]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [← segment_integral S _ hj']
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by linarith)] at ht
  rw [price_time S hj' ht.1 ht.2, growth_one S j, smul_mul_smul_comm, one_mul, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_one, mul_one, mul_comm]

end time

/-! ### The motion as a system -/

lemma gau_line {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.PosSemidef) :
    gau A = (gaussianReal 0 (A 0 0).toNNReal).map fun x => toLp 2 fun _ : Fin 1 => x := by
  have h := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
    hA (i := 0)).map_eq
  change (gau A).map _ = gaussianReal 0 _ at h
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : ((fun x => toLp 2 fun _ : Fin 1 => x) ∘ fun x : EuclideanSpace ℝ (Fin 1) => x 0) = id := by
    funext x; ext i; simp [Subsingleton.elim i 0]
  rw [e, Measure.map_id]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The motion run along a schedule. -/
def Motion.system (M : Motion P) (S : Sched 1) : System S (Measure.dirac (0 : ℝ)) P where
  F :=
    { seq := fun t => M.past (elapsed S t)
      mono' := fun _ _ h => M.mono (elapsed_mono S h)
      le' := fun _ => M.le _ }
  B t ω := toLp 2 fun _ => M.path (elapsed S t) ω
  mark _ := 0
  seed := M.seed
  adapted t _ _ := by
    have h := M.known _ (elapsed_mem S t)
    change Measurable[M.past (elapsed S t)] fun ω => toLp 2 fun _ : Fin 1 => M.path (elapsed S t) ω
    exact (by fun_prop : Measurable fun x : ℝ => toLp 2 fun _ : Fin 1 => x).comp h
  start := by
    funext ω
    simp only [elapsed_zero, M.zero]
    rfl
  law s t h0 h1 _ := by
    have hm : ∀ t, Measurable (M.path (elapsed S t)) := fun t => M.path_meas (elapsed_mem S t)
    have h := M.step _ _ (elapsed_mem S s).1 (elapsed_mono S h1) (elapsed_mem S t).2
    rw [gau_line (S.cov_mono h1), Matrix.sub_apply]
    change _ = (gaussianReal 0 (elapsed S t - elapsed S s).toNNReal).map _
    have hd : Measurable fun ω => M.path (elapsed S t) ω - M.path (elapsed S s) ω :=
      (hm t).sub (hm s)
    rw [← h, Measure.map_map (by fun_prop) hd]
    rfl
  indep s t h0 h1 _ := by
    have h := M.fresh _ _ (elapsed_mem S s).1 (elapsed_mono S h1) (elapsed_mem S t).2
    refine indep_of_indep_of_le_left h.symm ?_
    change MeasurableSpace.comap ((fun x : ℝ => toLp 2 fun _ : Fin 1 => x) ∘
      fun ω => M.path (elapsed S t) ω - M.path (elapsed S s) ω) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  mark_meas := measurable_const
  mark_law := by rw [Measure.map_const, measure_univ, one_smul]
  seed_meas := by
    change Measurable[M.past (elapsed S 0)] M.seed
    rw [elapsed_zero]; exact M.seed_known
  seed_law := M.seed_law
  seed_indep := indepFun_const_left _ _

/-- The motion run along all schedules. -/
def Motion.systems {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : Motion P) : Systems 1 (Measure.dirac (0 : ℝ)) where
  Ω _ := Ω
  mΩ _ := inferInstance
  μ _ := P
  prob _ := inferInstance
  sys := M.system

variable (M : Motion P) (S : Sched 1)

/-- The costs agree. -/
theorem Motion.system_cost {D : Ω → EuclideanSpace ℝ (Fin 1)} (hD : MemLp D 2 P) :
    (M.system S).cost D = M.cost (tariff S) fun ω => D ω 0 := by
  have hD0 : MemLp (fun ω => D ω 0) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' hD
  have tr : ∀ (c : ℝ) (X : Ω → EuclideanSpace ℝ (Fin 1)),
      ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * second P X).trace = c * ∫ ω, X ω 0 ^ 2 ∂P := by
    intro c X
    rw [smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]
    simp [Matrix.trace, second, pow_two]
  have rs : ∀ t, ∫ ω, (D - P[D|M.past (elapsed S t)]) ω 0 ^ 2 ∂P =
      M.miss (fun ω => D ω 0) (elapsed S t) := by
    intro t
    refine integral_congr_ae ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_condExp_comm
      (m := M.past (elapsed S t)) (hD.integrable (by norm_num))] with ω h
    have h2 : (P[D|M.past (elapsed S t)]) ω 0 = (P[fun ω => D ω 0|M.past (elapsed S t)]) ω := h
    simp only [Pi.sub_apply, PiLp.sub_apply]
    rw [h2]
  have hs := speed_miss_int (last_pos S) (pace_mono S) (pace_nonneg S) M hD0
  have h0 := has_stage S
  rw [tariff, M.cost_ofRate, ← segments_sum S hs, System.cost]
  congr 1
  · have := price_time S h0 (t := 0) (by simp) (by simp)
    rw [this, tr, elapsed_zero]; rfl
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have e : ∫ s in elapsed S j..elapsed S (j + 1),
      speed (last_pos S) (pace_mono S) (pace_nonneg S) s * M.miss (fun ω => D ω 0) s =
      ∫ s in elapsed S j..elapsed S (j + 1),
        S.lam j * ((tariff S).val s ^ 2 * M.miss (fun ω => D ω 0) s) := by
    have h2 := elapsed_mono S (by linarith : (j : ℝ) ≤ j + 1)
    rw [intervalIntegral.integral_of_le h2, intervalIntegral.integral_of_le h2]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [speed, pace, stage_eq S hj' hs, tariff]
    ring
  rw [e, intervalIntegral.integral_const_mul, ← segment_integral S _ hj']
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by linarith)] at ht
  simp only
  have h3 : S.price t * S.a j * S.price t =
      (growth S j * (tariff S).val (elapsed S t) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [price_time S hj' ht.1 ht.2, growth_one S j]
    simp only [smul_mul_smul_comm, mul_one]
    congr 1; ring
  rw [h3, System.res]
  change ((_ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
    second P (D - P[D|M.past (elapsed S t)])).trace = _
  rw [tr, rs]
  ring

/-- **The least costs agree.** -/
theorem Motion.system_least (u : ℝ) (μ : Measure (Fin 1 → ℝ)) :
    (M.system S).least u (μ.map asJoint) = M.least (tariff S) u (μ.map fun x => x 0) := by
  have hend : M.past (elapsed S S.m) = M.past 1 := by rw [elapsed_end]
  have hB : ∀ ω, (M.system S).B S.m ω = toLp 2 fun _ => M.path 1 ω := fun ω => by
    change toLp 2 (fun _ => M.path (elapsed S S.m) ω) = _
    rw [elapsed_end]
  have hp : Measurable (M.path 1) := M.path_meas (by simp)
  apply le_antisymm
  · refine le_iInf₂ fun D hD => ?_
    obtain ⟨h1, h2⟩ := hD
    have hm := h1.meas
    refine iInf₂_le_of_le (fun ω => toLp 2 fun _ => D ω) ⟨?_, ?_, ?_⟩ (le_of_eq ?_)
    · change Measurable[M.past (elapsed S S.m)] _
      rw [hend]
      exact (by fun_prop : Measurable fun x : ℝ => toLp 2 fun _ : Fin 1 => x).comp h1.known
    · exact (memLp_piLp_iff).2 fun _ => h1.sq
    · have e : (fun ω => (toLp 2 ((M.system S).mark ω, (M.system S).B S.m ω +
          u • (toLp 2 fun _ : Fin 1 => D ω)) : Joint ℝ 1)) =
          (fun x : ℝ => asJoint fun _ => x) ∘ fun ω => M.path 1 ω + u * D ω := by
        funext ω
        rw [hB]; rfl
      have hd : Measurable fun ω => M.path 1 ω + u * D ω := hp.add (hm.const_mul u)
      have hj : Measurable fun x : ℝ => (asJoint fun _ : Fin 1 => x) :=
        asJoint_cont.measurable.comp (by fun_prop)
      rw [e, ← Measure.map_map hj hd, h2, Measure.map_map hj (by fun_prop)]
      congr 1
      funext x
      simp only [Function.comp_apply]
      congr 1; funext i; rw [Subsingleton.elim i 0]
    · rw [M.system_cost S ((memLp_piLp_iff).2 fun _ => h1.sq)]
  · refine le_iInf₂ fun D hD => ?_
    obtain ⟨h1, h2, h3⟩ := hD
    change Measurable[M.past (elapsed S S.m)] D at h1
    rw [hend] at h1
    have hm : Measurable D := h1.mono (M.le 1) le_rfl
    have hD0 : MemLp (fun ω => D ω 0) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' h2
    refine iInf₂_le_of_le (fun ω => D ω 0) ⟨⟨?_, hD0⟩, ?_⟩ (le_of_eq ?_)
    · exact (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0).comp h1
    · have hg : Measurable fun y : Joint ℝ 1 => y.snd 0 := by fun_prop
      have h4 := congrArg (fun κ => κ.map fun y : Joint ℝ 1 => y.snd 0) h3
      simp only at h4
      rw [Measure.map_map hg asJoint_cont.measurable, Measure.map_map hg ?_] at h4
      · refine Eq.trans ?_ h4
        congr 1
        funext ω
        change _ = ((M.system S).B S.m ω + u • D ω) 0
        rw [hB]; rfl
      · have hB' : Measurable ((M.system S).B S.m) := by
          have : (M.system S).B S.m = fun ω => toLp 2 fun _ => M.path 1 ω := funext hB
          rw [this]
          exact (by fun_prop : Measurable fun x : ℝ => toLp 2 fun _ : Fin 1 => x).comp hp
        exact (WithLp.measurable_toLp 2 _).comp
          (measurable_const.prodMk (hB'.add (hm.const_smul u)))
    · rw [M.system_cost S h2]

/-- **Laws in the region pass the tests of all schedules.** -/
theorem Motion.search_sched {u : ℝ} {μ : Measure (Fin 1 → ℝ)} (h : μ ∈ M.search u) :
    (M.system S).least u (μ.map asJoint) ≤ ENNReal.ofReal S.budget := by
  rw [M.system_least, ← tariff_budget]
  exact h (tariff S)

end Band
