import Motion
import Limit

/-! Displacements of a Brownian motion seen on a grid. The records are the increments of the motion
and the changes of the prediction. A weak limit of records is realized by a displacement on the
grid, which is predicted at least as well. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal unitInterval
namespace Band
open Access (Input inputs before Schedule Rows probe)

section
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (M : Motion P) {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ} {D : Ω → ℝ}

/-- An increment of the motion is independent of what is known before it. -/
lemma Motion.cos_fresh {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) {Z : Ω → ℝ}
    (hZ : Measurable[M.past s] Z) (v : ℝ) :
    ∫ ω, Real.cos (Z ω + v * (M.path t ω - M.path s ω)) ∂P =
      Real.exp (-(v ^ 2 * (t - s)) / 2) * ∫ ω, Real.cos (Z ω) ∂P := by
  have hd : Measurable fun ω => M.path t ω - M.path s ω :=
    (M.path_meas ⟨hs.trans hst, ht⟩).sub (M.path_meas ⟨hs, hst.trans ht⟩)
  have hZm : Measurable Z := hZ.mono (M.le s) le_rfl
  have hi : IndepFun Z (fun ω => M.path t ω - M.path s ω) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (M.fresh s t hs hst ht) hZ.comap_le)
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hd.aemeasurable).1 hi
  rw [M.step s t hs hst ht] at h1
  have hc : Continuous fun q : ℝ × ℝ => Real.cos (q.1 + v * q.2) := by fun_prop
  have hb : Integrable (fun q : ℝ × ℝ => Real.cos (q.1 + v * q.2))
      ((P.map Z).prod (gaussianReal 0 (t - s).toNNReal)) := by
    have := Measure.isProbabilityMeasure_map (μ := P) hZm.aemeasurable
    exact (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one _)
  have h2 : ∫ ω, Real.cos (Z ω + v * (M.path t ω - M.path s ω)) ∂P =
      ∫ q, Real.cos (q.1 + v * q.2) ∂((P.map Z).prod (gaussianReal 0 (t - s).toNNReal)) := by
    rw [← h1, integral_map (hZm.prodMk hd).aemeasurable hc.aestronglyMeasurable]
  have h3 : ∀ z : ℝ, ∫ x, Real.cos (z + v * x) ∂(gaussianReal 0 (t - s).toNNReal) =
      Real.exp (-(v ^ 2 * (t - s)) / 2) * Real.cos z := by
    intro z
    have h4 := heat_cos (mul_nonneg (sq_nonneg v) (sub_nonneg.2 hst)) z
    rw [← h4, heat]
    have h5 : gauss (v ^ 2 * (t - s)) =
        (gaussianReal 0 (t - s).toNNReal).map (fun x => v * x) := by
      rw [gauss, gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      push_cast
      rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg v) (sub_nonneg.2 hst)),
        Real.coe_toNNReal _ (sub_nonneg.2 hst)]
    rw [h5, integral_map (by fun_prop) (by fun_prop)]
  rw [h2, integral_prod _ hb]
  simp_rw [h3]
  rw [integral_const_mul, integral_map hZm.aemeasurable (by fun_prop)]

/-- Changes of the prediction between grid times. -/
def Motion.mark (S : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (D : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => P[D | M.past (S 0 0 0)]
  | l + 1 => fun ω => (P[D | M.past (S (l + 1) 0 0)]) ω - (P[D | M.past (S l 0 0)]) ω

omit [IsProbabilityMeasure P] in
lemma Motion.mark_sum (l : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range (l + 1), M.mark S D i ω = (P[D | M.past (S l 0 0)]) ω := by
  induction l with
  | zero => simp [Motion.mark]
  | succ l ih => rw [Finset.sum_range_succ, ih]; simp [Motion.mark]

omit [IsProbabilityMeasure P] in
lemma Motion.mark_known (hS : Schedule J S) {l : ℕ} (hl : l ≤ J) :
    Measurable[M.past (S l 0 0)] (M.mark S D l) := by
  cases l with
  | zero => exact stronglyMeasurable_condExp.measurable
  | succ l =>
    have h1 : Measurable[M.past (S l 0 0)] (P[D | M.past (S l 0 0)]) :=
      stronglyMeasurable_condExp.measurable
    have h2 : Measurable[M.past (S (l + 1) 0 0)] (P[D | M.past (S (l + 1) 0 0)]) :=
      stronglyMeasurable_condExp.measurable
    exact h2.sub (h1.mono (M.mono (sched_mono hS (Nat.le_succ l) hl)) le_rfl)

/-- The increments and the changes of the prediction. -/
def Motion.record (J : ℕ) (S : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (D : Ω → ℝ) (ω : Ω) : Rows 1 J :=
  ((M.sample J S ω).2, fun l _ => M.mark S D l ω)

omit [IsProbabilityMeasure P] in
lemma Motion.record_meas (hS : Schedule J S) : Measurable (M.record J S D) := by
  refine (measurable_snd.comp (M.sample_meas hS)).prodMk
    (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun _ => ?_)
  exact (M.mark_known hS l.2.le).mono (M.le _) le_rfl

lemma Motion.record_test (hS : Schedule J S) (j : Fin J) (s t : Fin J → Fin 1 → ℝ)
    (v : Fin 1 → ℝ) (θ : ℝ) :
    ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂(P.map (M.record J S D)) =
      Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2) *
        ∫ x, Real.cos (θ + probe j s t x) ∂(P.map (M.record J S D)) := by
  have hm := M.record_meas (D := D) hS
  have c1 : Continuous fun x : Rows 1 J => Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) := by
    unfold dotProduct; fun_prop
  have c2 : Continuous fun x : Rows 1 J => Real.cos (θ + probe j s t x) := by fun_prop
  rw [integral_map hm.aemeasurable c1.aestronglyMeasurable,
    integral_map hm.aemeasurable c2.aestronglyMeasurable]
  have hZ : Measurable[M.past (S j 0 0)] fun ω => θ + probe j s t (M.record J S D ω) := by
    have h1 : ∀ i : Fin J, Measurable[M.past (S j 0 0)]
        fun ω => Access.cut j (M.record J S D ω).1 i 0 := by
      intro i
      by_cases h : i.1 < j.1
      · simp only [Access.cut, if_pos h, Motion.record, Motion.sample]
        exact ((M.known _ (sched_mem hS i.2)).mono (M.mono (sched_mono hS h j.2.le)) le_rfl).sub
          ((M.known _ (sched_mem hS i.2.le)).mono (M.mono (sched_mono hS h.le j.2.le)) le_rfl)
      · simp only [Access.cut, if_neg h]; exact measurable_const
    have h2 : ∀ i : Fin J, Measurable[M.past (S j 0 0)]
        fun ω => Access.cut (j + 1) (M.record J S D ω).2 i 0 := by
      intro i
      by_cases h : i.1 < j.1 + 1
      · simp only [Access.cut, if_pos h, Motion.record]
        exact (M.mark_known hS i.2.le).mono
          (M.mono (sched_mono hS (Nat.lt_succ_iff.1 h) j.2.le)) le_rfl
      · simp only [Access.cut, if_neg h]; exact measurable_const
    simp only [probe, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact ((Finset.measurable_fun_sum _ fun i _ => (h1 i).const_mul _).add
      (Finset.measurable_fun_sum _ fun i _ => (h2 i).const_mul _)).const_add θ
  have hv : v ⬝ᵥ (S (j + 1) - S j) *ᵥ v = v 0 ^ 2 * (S (j + 1) 0 0 - S j 0 0) := by
    simp [dotProduct, Matrix.mulVec]; ring
  rw [hv, ← M.cos_fresh (sched_mem hS j.2.le).1 (sched_mono hS (Nat.le_succ _) j.2)
    (sched_mem hS j.2).2 hZ (v 0)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  congr 1
  simp only [Motion.record, Motion.sample]
  ring

omit [IsProbabilityMeasure P] in
lemma Motion.record_incr (hS : Schedule J S) (ω : Ω) :
    Access.incr (M.record J S D ω) 0 = M.path 1 ω := by
  have h := M.sample_walk hS le_rfl ω
  rw [hS.one] at h
  rw [Matrix.one_apply_eq] at h
  rw [← h, walk, Access.incr, Finset.sum_apply, Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => by simp [Motion.record]

omit [IsProbabilityMeasure P] in
lemma Motion.record_later {m i : ℕ} (hi : i ≤ m) (ω : Ω) :
    (∑ l : Fin (m + 1), if i < l.1 then (M.record (m + 1) S D ω).2 l 0 else 0) =
      (P[D | M.past (S m 0 0)]) ω - (P[D | M.past (S i 0 0)]) ω := by
  have e : ∀ l : Fin (m + 1), (if i < l.1 then (M.record (m + 1) S D ω).2 l 0 else 0) =
      (fun l : ℕ => if i < l then M.mark S D l ω else 0) l := fun l => rfl
  rw [Finset.sum_congr rfl fun l _ => e l,
    ← Finset.sum_range fun l : ℕ => if i < l then M.mark S D l ω else 0, ← M.mark_sum m,
    ← M.mark_sum i, ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ m + 1 by omega),
    ← Finset.sum_range_add_sum_Ico (fun l => M.mark S D l ω) (show i + 1 ≤ m + 1 by omega),
    add_sub_cancel_left, Finset.sum_eq_zero fun l hl => if_neg (by
      have := Finset.mem_range.1 hl; omega), zero_add]
  exact Finset.sum_congr rfl fun l hl => if_pos (by have := (Finset.mem_Ico.1 hl).1; omega)

omit [IsProbabilityMeasure P] in
lemma Motion.record_disp {m : ℕ} (ω : Ω) :
    Access.disp (M.record (m + 1) S D ω) 0 = (P[D | M.past (S m 0 0)]) ω := by
  rw [Access.disp, Finset.sum_apply, ← M.mark_sum, Finset.sum_range]
  rfl

omit [IsProbabilityMeasure P] in
lemma Motion.mark_memLp (hD : MemLp D 2 P) (l : ℕ) : MemLp (M.mark S D l) 2 P := by
  cases l with
  | zero => exact hD.condExp (by norm_num)
  | succ l => exact (hD.condExp (by norm_num)).sub (hD.condExp (by norm_num))

omit [IsProbabilityMeasure P] in
lemma Motion.step_memLp {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    MemLp (fun ω => M.path t ω - M.path s ω) 2 P ∧
      ∫ ω, (M.path t ω - M.path s ω) ^ 2 ∂P = t - s := by
  have hd : Measurable fun ω => M.path t ω - M.path s ω :=
    (M.path_meas ⟨hs.trans hst, ht⟩).sub (M.path_meas ⟨hs, hst.trans ht⟩)
  have h1 := M.step s t hs hst ht
  constructor
  · have h2 : MemLp (id : ℝ → ℝ) 2 (P.map fun ω => M.path t ω - M.path s ω) := by
      rw [h1]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id hd.aemeasurable).1 h2
  · have h3 : ∫ ω, (M.path t ω - M.path s ω) ^ 2 ∂P =
        ∫ x, x ^ 2 ∂(P.map fun ω => M.path t ω - M.path s ω) := by
      rw [integral_map hd.aemeasurable (by fun_prop)]
    have h4 := variance_id_gaussianReal (μ := 0) (v := (t - s).toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h4
    rw [Real.coe_toNNReal (t - s) (sub_nonneg.2 hst)] at h4
    rw [h3, h1]
    exact h4

lemma condExp_sq_le {m : MeasurableSpace Ω} (hm : m ≤ m0) (hD : MemLp D 2 P) :
    ∫ ω, (P[D | m]) ω ^ 2 ∂P ≤ ∫ ω, D ω ^ 2 ∂P := by
  have m2 : MemLp (P[D | m]) 2 P := hD.condExp (by norm_num)
  have i1 : Integrable (fun ω => D ω ^ 2) P := hD.integrable_sq
  have i2 : Integrable (fun ω => (P[D | m]) ω * D ω) P := m2.integrable_mul hD
  have i3 : Integrable (fun ω => (P[D | m]) ω ^ 2) P := m2.integrable_sq
  have k1 : ∫ ω, (P[D | m]) ω * D ω ∂P = ∫ ω, (P[D | m]) ω ^ 2 ∂P := by
    rw [← integral_condExp hm (f := fun ω => (P[D | m]) ω * D ω)]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (μ := P) (m := m)
      stronglyMeasurable_condExp i2 (hD.integrable (by norm_num))] with ω hω
    have : (P[fun ω => (P[D | m]) ω * D ω | m]) ω = (P[D | m]) ω * (P[D | m]) ω := hω
    rw [this, sq]
  have h : 0 ≤ ∫ ω, (D ω - (P[D | m]) ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have e : ∀ ω, (D ω - (P[D | m]) ω) ^ 2 =
      D ω ^ 2 - 2 * ((P[D | m]) ω * D ω) + (P[D | m]) ω ^ 2 := fun ω => by ring
  simp_rw [e] at h
  have i4 : Integrable (fun ω => D ω ^ 2 - 2 * ((P[D | m]) ω * D ω)) P := i1.sub (i2.const_mul 2)
  rw [integral_add i4 i3, integral_sub i1 (i2.const_mul 2),
    integral_const_mul, k1] at h
  linarith

omit [IsProbabilityMeasure P] in
lemma Motion.record_memLp (hS : Schedule J S) (hD : MemLp D 2 P) :
    MemLp (M.record J S D) 2 P :=
  memLp_prod_iff.2 ⟨memLp_pi_iff.2 fun j => memLp_pi_iff.2 fun _ =>
      (M.step_memLp (sched_mem hS j.2.le).1 (sched_mono hS (Nat.le_succ _) j.2)
        (sched_mem hS j.2).2).1,
    memLp_pi_iff.2 fun _ => memLp_pi_iff.2 fun _ => M.mark_memLp hD _⟩

/-- A crude second moment bound. -/
lemma Motion.record_sq (hS : Schedule J S) (hD : MemLp D 2 P) {R : ℝ}
    (hR : ∫ ω, D ω ^ 2 ∂P ≤ R) : ∫ ω, ‖M.record J S D ω‖ ^ 2 ∂P ≤ J * (1 + 4 * R) := by
  let g : Fin J → Ω → ℝ := fun j ω => M.path (S (j + 1) 0 0) ω - M.path (S j 0 0) ω
  have hR0 : 0 ≤ R := (integral_nonneg fun _ => sq_nonneg _).trans hR
  have h1 : ∀ ω, ‖M.record J S D ω‖ ^ 2 ≤ ∑ l : Fin J, (g l ω ^ 2 + M.mark S D l ω ^ 2) := by
    intro ω
    set T := ∑ l : Fin J, (g l ω ^ 2 + M.mark S D l ω ^ 2) with hT
    have h0 : ∀ l ∈ Finset.univ, 0 ≤ g l ω ^ 2 + M.mark S D l ω ^ 2 := fun l _ => by positivity
    have hT0 : 0 ≤ T := Finset.sum_nonneg h0
    have hb : ‖M.record J S D ω‖ ≤ √T := by
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l =>
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun _ => Real.abs_le_sqrt ?_
        have := Finset.single_le_sum h0 (Finset.mem_univ l)
        change g l ω ^ 2 ≤ T
        nlinarith [sq_nonneg (M.mark S D l ω)]
      · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l =>
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun _ => Real.abs_le_sqrt ?_
        have := Finset.single_le_sum h0 (Finset.mem_univ l)
        change M.mark S D l ω ^ 2 ≤ T
        nlinarith [sq_nonneg (g l ω)]
    calc ‖M.record J S D ω‖ ^ 2 ≤ √T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = T := Real.sq_sqrt hT0
  have hg : ∀ l : Fin J, MemLp (g l) 2 P ∧ ∫ ω, g l ω ^ 2 ∂P = S (l + 1) 0 0 - S l 0 0 := fun l =>
    M.step_memLp (sched_mem hS l.2.le).1 (sched_mono hS (Nat.le_succ _) l.2) (sched_mem hS l.2).2
  have i2 : ∀ l, Integrable (fun ω => M.mark S D l ω ^ 2) P := fun l =>
    (M.mark_memLp hD l).integrable_sq
  have h2 : ∀ l : Fin J, ∫ ω, g l ω ^ 2 ∂P ≤ 1 := fun l => by
    rw [(hg l).2]; linarith [(sched_mem hS l.2.le).1, (sched_mem hS (j := l + 1) l.2).2]
  have hp : ∀ t, ∫ ω, (P[D | M.past t]) ω ^ 2 ∂P ≤ R := fun t => (condExp_sq_le (M.le t) hD).trans hR
  have h3 : ∀ l, ∫ ω, M.mark S D l ω ^ 2 ∂P ≤ 4 * R := by
    intro l
    cases l with
    | zero => exact (hp _).trans (by linarith)
    | succ l =>
      set A := P[D | M.past (S (l + 1) 0 0)] with hA
      set B := P[D | M.past (S l 0 0)] with hB
      have a2 : MemLp A 2 P := hD.condExp (by norm_num)
      have b2 : MemLp B 2 P := hD.condExp (by norm_num)
      have j1 : Integrable (fun ω => 2 * A ω ^ 2) P := a2.integrable_sq.const_mul 2
      have j2 : Integrable (fun ω => 2 * B ω ^ 2) P := b2.integrable_sq.const_mul 2
      have h4 := integral_mono (i2 (l + 1)) (j1.add j2) fun ω => by
        change (A ω - B ω) ^ 2 ≤ 2 * A ω ^ 2 + 2 * B ω ^ 2
        nlinarith [sq_nonneg (A ω + B ω)]
      refine h4.trans ?_
      change ∫ ω, (2 * A ω ^ 2 + 2 * B ω ^ 2) ∂P ≤ _
      rw [integral_add j1 j2, integral_const_mul, integral_const_mul]
      have e1 := hp (S (l + 1) 0 0)
      have e2 := hp (S l 0 0)
      rw [← hA] at e1; rw [← hB] at e2
      linarith
  calc _ ≤ ∫ ω, ∑ l : Fin J, (g l ω ^ 2 + M.mark S D l ω ^ 2) ∂P :=
        integral_mono ((M.record_memLp hS hD).integrable_norm_pow two_ne_zero)
          (integrable_finsetSum _ fun l _ => (hg l).1.integrable_sq.add (i2 l)) h1
    _ = ∑ l : Fin J, (∫ ω, g l ω ^ 2 ∂P + ∫ ω, M.mark S D l ω ^ 2 ∂P) := by
        have i3 : ∀ l ∈ Finset.univ, Integrable
            (fun ω => g l ω ^ 2 + M.mark S D l ω ^ 2) P :=
          fun l _ => (hg l).1.integrable_sq.add (i2 l)
        rw [integral_finsetSum _ i3]
        exact Finset.sum_congr rfl fun l _ => integral_add (hg l).1.integrable_sq (i2 l)
    _ ≤ ∑ l : Fin J, (1 + 4 * R) := Finset.sum_le_sum fun l _ => add_le_add (h2 l) (h3 l)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end Band
