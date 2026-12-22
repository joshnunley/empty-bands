import Motion

/-! The cost of a displacement compared with sums on a grid. The upper sum charges each increment of
the price with the error at its beginning, the lower sum with the error at its end. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal unitInterval
namespace Band
open Access (Input inputs before Schedule)

/-- Grid times. -/
def tick (n j : ℕ) : ℝ := (j : ℝ) / ((n : ℝ) + 1)

lemma tick_mono (n : ℕ) : Monotone (tick n) := fun i j h => by
  unfold tick; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma tick_zero (n : ℕ) : tick n 0 = 0 := by simp [tick]

lemma tick_last (n : ℕ) : tick n (n + 1) = 1 := by
  unfold tick; push_cast; exact div_self (by positivity)

lemma tick_mem {n j : ℕ} (hj : j ≤ n + 1) : tick n j ∈ Icc (0 : ℝ) 1 :=
  ⟨by rw [← tick_zero n]; exact tick_mono n (Nat.zero_le j),
    by rw [← tick_last n]; exact tick_mono n hj⟩

lemma even_tick {n j : ℕ} (hj : j ≤ n + 1) : even n j 0 0 = tick n j := even_apply n hj

/-- Steps of the price on a grid. -/
def Price.rise (k : Price) (n j : ℕ) : ℝ := k.val (tick n (j + 1)) - k.val (tick n j)

lemma Price.rise_nonneg (k : Price) (n j : ℕ) : 0 ≤ k.rise n j :=
  sub_nonneg.2 (k.mono (tick_mono n (Nat.le_succ j)))

/-- On a fine grid all steps of a price are small. -/
lemma Price.fine (k : Price) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, k.rise n j ≤ δ := by
  have h1 := isCompact_Icc.uniformContinuousOn_of_continuous (k.cont.continuousOn (s := Icc 0 1))
  obtain ⟨ε, hε, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 δ hδ
  have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h3.eventually_lt_const hε] with n hn j hj
  have h4 : tick n (j + 1) - tick n j = 1 / ((n : ℝ) + 1) := by
    unfold tick; push_cast; ring
  have h5 := h2 _ (tick_mem (n := n) (j := j + 1) (by omega)) _ (tick_mem (n := n) (j := j)
    (by omega)) (by
      rw [Real.dist_eq, h4, abs_of_nonneg (by positivity)]; exact hn)
  rw [Real.dist_eq] at h5
  exact (le_abs_self _).trans h5.le

section
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (M : Motion P) {D : Ω → ℝ}

/-- The cost split along the grid. -/
lemma Motion.cost_split (k : Price) (hD : MemLp D 2 P) (n : ℕ) :
    M.cost k D = k.val 0 * ∫ ω, D ω ^ 2 ∂P + ∑ j ∈ Finset.range (n + 1),
      ∫ t in tick n j..tick n (j + 1), M.miss D t ∂k.clock.measure := by
  rw [Motion.cost, intervalIntegral.sum_integral_adjacent_intervals fun j _ =>
    (M.miss_anti hD).intervalIntegrable, tick_zero, tick_last]

lemma clock_const (k : Price) (n j : ℕ) (c : ℝ) :
    ∫ _ in tick n j..tick n (j + 1), c ∂k.clock.measure = c * k.rise n j := by
  have h := tick_mono n (Nat.le_succ j)
  rw [intervalIntegral.integral_of_le h, setIntegral_const, Measure.real, StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 (k.clock.mono h)), smul_eq_mul, mul_comm]
  rfl

/-- The upper sum. -/
lemma Motion.cost_le (k : Price) (hD : MemLp D 2 P) (n : ℕ) :
    M.cost k D ≤ k.val 0 * ∫ ω, D ω ^ 2 ∂P +
      ∑ j ∈ Finset.range (n + 1), k.rise n j * M.miss D (tick n j) := by
  rw [M.cost_split k hD n]
  refine add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
  have h := tick_mono n (Nat.le_succ j)
  rw [mul_comm, ← clock_const]
  exact intervalIntegral.integral_mono_on h (M.miss_anti hD).intervalIntegrable
    intervalIntegrable_const fun t ht => M.miss_anti hD ht.1

/-- The lower sum. -/
lemma Motion.le_cost (k : Price) (hD : MemLp D 2 P) (n : ℕ) :
    k.val 0 * ∫ ω, D ω ^ 2 ∂P +
      ∑ j ∈ Finset.range (n + 1), k.rise n j * M.miss D (tick n (j + 1)) ≤ M.cost k D := by
  rw [M.cost_split k hD n]
  refine add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
  have h := tick_mono n (Nat.le_succ j)
  rw [mul_comm, ← clock_const]
  exact intervalIntegral.integral_mono_on h intervalIntegrable_const
    (M.miss_anti hD).intervalIntegrable fun t ht => M.miss_anti hD ht.2

/-- The first price bounds the second moment. -/
lemma Motion.total_le (k : Price) (hD : MemLp D 2 P) :
    k.val 0 * ∫ ω, D ω ^ 2 ∂P ≤ M.cost k D := by
  refine le_trans (le_add_of_nonneg_right ?_) (M.le_cost k hD 0)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (k.rise_nonneg _ _) (M.miss_nonneg _)

lemma Motion.cost_nonneg (k : Price) (hD : MemLp D 2 P) : 0 ≤ M.cost k D :=
  (mul_nonneg (k.pos 0).le (integral_nonneg fun _ => sq_nonneg _)).trans (M.total_le k hD)

/-- The two sums are close on a fine grid. -/
lemma Motion.sums_close (w : ℕ → ℝ) (hD : MemLp D 2 P) {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ j ≤ n, w j ≤ δ) :
    ∑ j ∈ Finset.range (n + 1), w j * M.miss D (tick n j) ≤
      ∑ j ∈ Finset.range (n + 1), w j * M.miss D (tick n (j + 1)) + δ * ∫ ω, D ω ^ 2 ∂P := by
  have h1 : ∑ j ∈ Finset.range (n + 1), w j * M.miss D (tick n j) -
      ∑ j ∈ Finset.range (n + 1), w j * M.miss D (tick n (j + 1)) ≤
      ∑ j ∈ Finset.range (n + 1), δ * (M.miss D (tick n j) - M.miss D (tick n (j + 1))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (hw j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
      (sub_nonneg.2 (M.miss_anti hD (tick_mono n (Nat.le_succ j))))
  rw [← Finset.mul_sum, Finset.sum_range_sub' fun j => M.miss D (tick n j)] at h1
  have h2 := M.miss_total hD (tick n 0)
  have h3 := M.miss_nonneg (D := D) (tick n (n + 1))
  have h4 := mul_le_mul_of_nonneg_left
    (show M.miss D (tick n 0) - M.miss D (tick n (n + 1)) ≤ ∫ ω, D ω ^ 2 ∂P by linarith) hδ
  linarith

/-- The upper sum exceeds the cost by at most the largest step times the second moment. -/
lemma Motion.upper_le (k : Price) (hD : MemLp D 2 P) {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hk : ∀ j ≤ n, k.rise n j ≤ δ) :
    k.val 0 * ∫ ω, D ω ^ 2 ∂P + ∑ j ∈ Finset.range (n + 1), k.rise n j * M.miss D (tick n j) ≤
      M.cost k D + δ * ∫ ω, D ω ^ 2 ∂P := by
  have h1 := M.le_cost k hD n
  have h2 := M.sums_close (k.rise n) hD hδ hk
  linarith

/-! ### Displacements on a grid as displacements of the motion -/

lemma Motion.pull_admits {n : ℕ} {Y : Input 1 (n + 1 + 1) → ℝ}
    (hY : Measurable[before 1 (n + 1 + 1) (n + 1)] Y)
    (hY2 : MemLp Y 2 (inputs (n + 1 + 1) (even n))) :
    M.Admits fun ω => Y (M.sample (n + 1 + 1) (even n) ω) := by
  have hS := even_schedule n
  have h := hY.comp (M.sample_before hS (Nat.le_succ (n + 1)))
  rw [even_tick le_rfl, tick_last] at h
  exact ⟨h, hY2.comp_measurePreserving ⟨M.sample_meas hS, M.sample_law hS⟩⟩

lemma Motion.pull_integral {n : ℕ} {f : Input 1 (n + 1 + 1) → ℝ} (hf : Measurable f) :
    ∫ ω, f (M.sample (n + 1 + 1) (even n) ω) ∂P = ∫ p, f p ∂(inputs (n + 1 + 1) (even n)) := by
  have hS := even_schedule n
  rw [← M.sample_law hS, integral_map (M.sample_meas hS).aemeasurable hf.aestronglyMeasurable]

lemma Motion.pull_miss {n j : ℕ} (hj : j ≤ n + 1) {Y G : Input 1 (n + 1 + 1) → ℝ}
    (hY : Measurable[before 1 (n + 1 + 1) (n + 1)] Y)
    (hY2 : MemLp Y 2 (inputs (n + 1 + 1) (even n))) (hG : Measurable[before 1 (n + 1 + 1) j] G)
    (hG2 : MemLp G 2 (inputs (n + 1 + 1) (even n))) :
    M.miss (fun ω => Y (M.sample (n + 1 + 1) (even n) ω)) (tick n j) ≤
      ∫ p, (Y p - G p) ^ 2 ∂(inputs (n + 1 + 1) (even n)) := by
  have hS := even_schedule n
  have hle := Access.before_le 1 (n + 1 + 1)
  have h := hG.comp (M.sample_before hS (show j ≤ n + 1 + 1 by omega))
  rw [even_tick hj] at h
  refine (M.miss_le (M.pull_admits hY hY2).sq
    (hG2.comp_measurePreserving ⟨M.sample_meas hS, M.sample_law hS⟩) h).trans (le_of_eq ?_)
  exact M.pull_integral (f := fun p => (Y p - G p) ^ 2)
    (((hY.mono (hle _) le_rfl).sub (hG.mono (hle _) le_rfl)).pow_const 2)

omit [IsProbabilityMeasure P] in
lemma Motion.pull_walk {n : ℕ} (ω : Ω) :
    walk (n + 1) (M.sample (n + 1 + 1) (even n) ω) = M.path 1 ω := by
  rw [M.sample_walk (even_schedule n) (Nat.le_succ _), even_tick le_rfl, tick_last]

end

end Band
