import FreePrice

/-! The prices of Section 2 of the paper have reciprocal `C + ∫ λ` over the remaining time, for a
positive constant `C` and a nonnegative nondecreasing step function `λ`. They are prices with
concave reciprocal, and testing them alone gives the same region. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace Band

/-! ### Cost and comparison of prices -/

lemma parts_sum (K m : ℕ → ℝ) (T : ℝ) (N : ℕ) :
    K 0 * T + ∑ j ∈ Finset.range N, (K (j + 1) - K j) * m (j + 1) =
      K 0 * (T - m 0) + ∑ j ∈ Finset.range N, K j * (m j - m (j + 1)) + K N * m N := by
  induction N with
  | zero => simp; ring
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]; ring

/-- The cost is monotone in the price. -/
theorem Motion.cost_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : Motion P) {D : Ω → ℝ} (hD : MemLp D 2 P) {k p : Price} {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, k.val t ≤ w * p.val t) : M.cost k D ≤ w * M.cost p D := by
  set T := ∫ ω, D ω ^ 2 ∂P with hT
  have hT0 : 0 ≤ T := integral_nonneg fun _ => sq_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (T + 1) := by positivity
  obtain ⟨n, hn⟩ := (k.fine hδ).exists
  have h1 := M.cost_le k hD n
  have h2 := M.sums_close (k.rise n) hD hδ.le hn
  have h3 := mul_le_mul_of_nonneg_left (M.le_cost p hD n) hw
  have h4 : ε / (T + 1) * T ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have e : ∀ q : Price, q.val 0 * T +
      ∑ j ∈ Finset.range (n + 1), q.rise n j * M.miss D (tick n (j + 1)) =
      q.val (tick n 0) * (T - M.miss D (tick n 0)) + ∑ j ∈ Finset.range (n + 1),
        q.val (tick n j) * (M.miss D (tick n j) - M.miss D (tick n (j + 1))) +
          q.val (tick n (n + 1)) * M.miss D (tick n (n + 1)) := fun q => by
    rw [← parts_sum (fun j => q.val (tick n j)) (fun j => M.miss D (tick n j)), tick_zero]; rfl
  have h5 : k.val 0 * T + ∑ j ∈ Finset.range (n + 1), k.rise n j * M.miss D (tick n (j + 1)) ≤
      w * (p.val 0 * T +
        ∑ j ∈ Finset.range (n + 1), p.rise n j * M.miss D (tick n (j + 1))) := by
    rw [e, e, mul_add, mul_add, Finset.mul_sum, ← mul_assoc, ← mul_assoc]
    refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)) ?_
    · exact mul_le_mul_of_nonneg_right (h _ (tick_mem (Nat.zero_le _)))
        (sub_nonneg.2 (M.miss_total hD _))
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h _ (tick_mem (Finset.mem_range.1 hj).le))
        (sub_nonneg.2 (M.miss_anti hD (tick_mono n (Nat.le_succ j))))
    · exact mul_le_mul_of_nonneg_right (h _ (tick_mem le_rfl)) (M.miss_nonneg _)
  linarith

/-! ### Prices from rates -/

/-- Restrict a number to the unit interval. -/
def clamp (t : ℝ) : ℝ := max 0 (min t 1)

lemma clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
  rw [clamp, min_eq_left ht.2, max_eq_right ht.1]

lemma clamp_mono : Monotone clamp := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

section
variable {rate : ℝ → ℝ} (hm : Monotone rate) (h0 : ∀ s, 0 ≤ rate s)
include hm

lemma rate_int (a b : ℝ) : IntervalIntegrable rate volume a b := hm.intervalIntegrable

include h0

lemma remaining_anti {s t : ℝ} (hst : s ≤ t) : ∫ x in t..1, rate x ≤ ∫ x in s..1, rate x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (rate_int hm s t) (rate_int hm t 1)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hst fun x _ => h0 x)

omit hm in
lemma remaining_nonneg {t : ℝ} (ht : t ≤ 1) : 0 ≤ ∫ x in t..1, rate x :=
  intervalIntegral.integral_nonneg ht fun x _ => h0 x

omit h0 in
lemma remaining_concave : ConcaveOn ℝ (Icc 0 1) fun t => ∫ x in t..1, rate x := by
  refine LinearOrder.concaveOn_of_lt (convex_Icc 0 1) fun x _ y _ hxy a b ha hb hab => ?_
  set z := a • x + b • y with hz
  simp only [smul_eq_mul] at hz ⊢
  have e1 : z - x = b * (y - x) := by rw [hz]; linear_combination x * hab
  have e2 : y - z = a * (y - x) := by rw [hz]; linear_combination (-y) * hab
  have hxz : x ≤ z := by have := mul_pos hb (sub_pos.2 hxy); linarith
  have hzy : z ≤ y := by have := mul_pos ha (sub_pos.2 hxy); linarith
  have h1 : ∫ s in x..z, rate s ≤ (z - x) * rate z := by
    have := intervalIntegral.integral_mono_on hxz (rate_int hm x z)
      (intervalIntegrable_const (μ := volume) (c := rate z)) fun s hs => hm hs.2
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have h2 : (y - z) * rate z ≤ ∫ s in z..y, rate s := by
    have := intervalIntegral.integral_mono_on hzy
      (intervalIntegrable_const (μ := volume) (c := rate z)) (rate_int hm z y) fun s hs => hm hs.1
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have h3 := intervalIntegral.integral_add_adjacent_intervals (rate_int hm x z) (rate_int hm z 1)
  have h4 := intervalIntegral.integral_add_adjacent_intervals (rate_int hm z y) (rate_int hm y 1)
  have h5 := mul_le_mul_of_nonneg_left h1 ha.le
  have h6 := mul_le_mul_of_nonneg_left h2 hb.le
  rw [e1] at h5
  rw [e2] at h6
  rw [← h3, ← h4]
  have h7 : a * (∫ s in z..1, rate s) + b * (∫ s in z..1, rate s) = ∫ s in z..1, rate s := by
    rw [← add_mul, hab, one_mul]
  rw [← h4] at h7
  nlinarith

end

/-- The price with reciprocal `C + ∫ λ` over the remaining time. -/
def Price.ofRate {C : ℝ} (hC : 0 < C) {rate : ℝ → ℝ} (hm : Monotone rate) (h0 : ∀ s, 0 ≤ rate s) :
    Price where
  val := fun t => (C + ∫ s in clamp t..1, rate s)⁻¹
  cont := by
    have h1 : Continuous fun t => ∫ s in t..1, rate s := by
      have h2 := (intervalIntegral.continuous_primitive (μ := volume) (rate_int hm) 1).neg
      exact h2.congr fun t => (intervalIntegral.integral_symm 1 t).symm
    have h3 : Continuous clamp := by unfold clamp; fun_prop
    refine (continuous_const.add (h1.comp h3)).inv₀ fun t => ?_
    have := remaining_nonneg h0 (clamp_mem t).2
    exact (show (0 : ℝ) < C + ∫ x in clamp t..1, rate x by linarith).ne'
  mono := fun s t hst => inv_anti₀ (by linarith [remaining_nonneg h0 (clamp_mem t).2])
    (add_le_add_right (remaining_anti hm h0 (clamp_mono hst)) C)
  pos := fun t => inv_pos.2 (by linarith [remaining_nonneg h0 (clamp_mem t).2])
  conc := by
    refine ((concaveOn_const C (convex_Icc 0 1)).add (remaining_concave hm)).congr fun t ht => ?_
    simp only [inv_inv, clamp_eq ht, Pi.add_apply]

lemma Price.ofRate_inv {C : ℝ} (hC : 0 < C) {rate : ℝ → ℝ} (hm : Monotone rate)
    (h0 : ∀ s, 0 ≤ rate s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((Price.ofRate hC hm h0).val t)⁻¹ = C + ∫ s in t..1, rate s := by
  simp only [Price.ofRate, inv_inv, clamp_eq ht]

/-! ### Interpolation -/

/-- The index of the grid interval that contains a time. -/
def cell (n : ℕ) (s : ℝ) : ℕ := min (⌈((n : ℝ) + 1) * s⌉₊ - 1) n

lemma cell_mono (n : ℕ) : Monotone (cell n) := fun s t h => by
  unfold cell
  have := Nat.ceil_mono (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))
  omega

lemma cell_eq {n j : ℕ} (hj : j ≤ n) {s : ℝ} (hs : s ∈ Ioc (tick n j) (tick n (j + 1))) :
    cell n s = j := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (j : ℝ) < ((n : ℝ) + 1) * s := by
    have := hs.1; unfold tick at this; rwa [div_lt_iff₀ hN, mul_comm] at this
  have h2 : ((n : ℝ) + 1) * s ≤ ((j + 1 : ℕ) : ℝ) := by
    have := hs.2; unfold tick at this; rwa [le_div_iff₀ hN, mul_comm] at this
  have h3 : ⌈((n : ℝ) + 1) * s⌉₊ = j + 1 := by
    refine (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).2 ⟨?_, h2⟩
    simpa using h1
  rw [cell, h3]; omega

/-- Every time lies in a grid interval. -/
lemma exists_cell (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ j ≤ n, tick n j ≤ t ∧ t ≤ tick n (j + 1) := by
  rcases ht.1.eq_or_lt with h | h
  · exact ⟨0, Nat.zero_le n, by rw [tick_zero]; exact ht.1, by
      rw [← h, ← tick_zero n]; exact tick_mono n (Nat.zero_le _)⟩
  · have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 0 < ⌈((n : ℝ) + 1) * t⌉₊ := Nat.ceil_pos.2 (by positivity)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
    have h2 := (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).1 hj
    have h3 : j ≤ n := by
      have h4 : ((n : ℝ) + 1) * t ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith [ht.2]
      have := Nat.ceil_le.2 h4
      omega
    refine ⟨j, h3, ?_, ?_⟩
    · unfold tick; rw [div_le_iff₀ hN, mul_comm]
      have := h2.1.le; simpa using this
    · unfold tick; rw [le_div_iff₀ hN, mul_comm]; exact h2.2

/-- Drops of the reciprocal price on a grid. -/
def Price.drop (k : Price) (n j : ℕ) : ℝ := (k.val (tick n j))⁻¹ - (k.val (tick n (j + 1)))⁻¹

lemma Price.drop_nonneg (k : Price) (n j : ℕ) : 0 ≤ k.drop n j :=
  sub_nonneg.2 (inv_anti₀ (k.pos _) (k.mono (tick_mono n (Nat.le_succ j))))

lemma Price.drop_mono (k : Price) (n : ℕ) : Monotone fun i => k.drop n (min i n) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rcases le_or_gt n i with h | h
  · rw [min_eq_right h, min_eq_right (h.trans (Nat.le_succ i))]
  · rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
    have h1 := k.conc.2 (tick_mem (n := n) (j := i) (by omega))
      (tick_mem (n := n) (j := i + 1 + 1) (by omega))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have e : (1 / 2 : ℝ) • tick n i + (1 / 2 : ℝ) • tick n (i + 1 + 1) = tick n (i + 1) := by
      unfold tick; simp only [smul_eq_mul]; push_cast; ring
    rw [e] at h1
    simp only [smul_eq_mul] at h1
    unfold Price.drop
    linarith

/-- The rates of the interpolation of the reciprocal price. -/
def Price.rates (k : Price) (n : ℕ) (s : ℝ) : ℝ := ((n : ℝ) + 1) * k.drop n (cell n s)

lemma Price.rates_mono (k : Price) (n : ℕ) : Monotone (k.rates n) := fun s t h => by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := k.drop_mono n (cell_mono n h)
  have h2 : ∀ x, min (cell n x) n = cell n x := fun x => min_eq_left (min_le_right _ _)
  simpa only [h2] using h1

lemma Price.rates_nonneg (k : Price) (n : ℕ) (s : ℝ) : 0 ≤ k.rates n s :=
  mul_nonneg (by positivity) (k.drop_nonneg _ _)

lemma Price.rates_finite (k : Price) (n : ℕ) : (range (k.rates n)).Finite := by
  refine ((finite_Iic n).image fun j => ((n : ℝ) + 1) * k.drop n j).subset ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨cell n s, mem_Iic.2 (min_le_right _ _), rfl⟩

lemma Price.rates_integral (k : Price) (n : ℕ) {j : ℕ} (hj : j ≤ n + 1) :
    ∫ s in tick n j..1, k.rates n s = (k.val (tick n j))⁻¹ - (k.val 1)⁻¹ := by
  have hi := rate_int (k.rates_mono n)
  have h1 : ∀ i ≤ n, ∫ s in tick n i..tick n (i + 1), k.rates n s = k.drop n i := by
    intro i hin
    have h := tick_mono n (Nat.le_succ i)
    rw [intervalIntegral.integral_of_le h, setIntegral_congr_fun measurableSet_Ioc
      (g := fun _ => ((n : ℝ) + 1) * k.drop n i) fun s hs => by rw [Price.rates, cell_eq hin hs],
      ← intervalIntegral.integral_of_le h, intervalIntegral.integral_const, smul_eq_mul]
    have h2 : tick n (i + 1) - tick n i = 1 / ((n : ℝ) + 1) := by unfold tick; push_cast; ring
    rw [h2]; field_simp
  have h2 : ∀ i ≤ n + 1, ∫ s in (0 : ℝ)..tick n i, k.rates n s =
      (k.val 0)⁻¹ - (k.val (tick n i))⁻¹ := by
    intro i
    induction i with
    | zero => intro _; rw [tick_zero]; simp
    | succ i ih =>
      intro hin
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (tick n i)) (hi _ _),
        ih (by omega), h1 i (by omega), Price.drop]
      ring
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (tick n j)) (hi (tick n j) 1)
  have h4 := h2 (n + 1) le_rfl
  rw [tick_last] at h4
  rw [h2 j hj, h4] at h3
  linarith

/-- The interpolating price. -/
def Price.interp (k : Price) (n : ℕ) : Price :=
  Price.ofRate (inv_pos.2 (k.pos 1)) (k.rates_mono n) (k.rates_nonneg n)

lemma Price.interp_tick (k : Price) (n : ℕ) {j : ℕ} (hj : j ≤ n + 1) :
    ((k.interp n).val (tick n j))⁻¹ = (k.val (tick n j))⁻¹ := by
  rw [Price.interp, Price.ofRate_inv _ _ _ (tick_mem hj), k.rates_integral n hj]; ring

/-- The interpolation is close to the price in ratio. -/
lemma Price.interp_close (k : Price) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
    k.val t ≤ (1 + ε) * (k.interp n).val t ∧ (k.interp n).val t ≤ (1 + ε) * k.val t := by
  have hk0 := k.pos 0
  have hk1 := k.pos 1
  obtain ⟨n, hn⟩ := (k.fine (δ := ε * (k.val 1)⁻¹ * k.val 0 ^ 2) (by positivity)).exists
  refine ⟨n, fun t ht => ?_⟩
  obtain ⟨j, hj, h1, h2⟩ := exists_cell n ht
  set c := (k.val 1)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hk1
  have hdrop : k.drop n j ≤ ε * c := by
    have a1 := k.pos (tick n j)
    have a2 := k.pos (tick n (j + 1))
    have b1 := k.mono (tick_mem (n := n) (j := j) (by omega)).1
    have b2 := k.mono (tick_mem (n := n) (j := j + 1) (by omega)).1
    have e : k.drop n j = k.rise n j / (k.val (tick n j) * k.val (tick n (j + 1))) := by
      unfold Price.drop Price.rise; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    refine (hn j hj).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [sq]; exact mul_le_mul b1 b2 hk0.le a1.le
  have key : ∀ p q : Price, (p.val (tick n j))⁻¹ = (k.val (tick n j))⁻¹ →
      (q.val (tick n (j + 1)))⁻¹ = (k.val (tick n (j + 1)))⁻¹ → (q.val 1)⁻¹ = c →
      q.val t ≤ (1 + ε) * p.val t := by
    intro p q hp hq hq1
    have g1 : (p.val t)⁻¹ ≤ (k.val (tick n j))⁻¹ := by
      rw [← hp]; exact inv_anti₀ (p.pos _) (p.mono h1)
    have g2 : (k.val (tick n (j + 1)))⁻¹ ≤ (q.val t)⁻¹ := by
      rw [← hq]; exact inv_anti₀ (q.pos _) (q.mono h2)
    have g3 : c ≤ (q.val t)⁻¹ := by rw [← hq1]; exact inv_anti₀ (q.pos _) (q.mono ht.2)
    have g4 : (p.val t)⁻¹ ≤ (1 + ε) * (q.val t)⁻¹ := by
      unfold Price.drop at hdrop
      nlinarith [mul_le_mul_of_nonneg_left g3 hε.le]
    have hp0 := p.pos t
    have hq0 := q.pos t
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp0 hq0, one_mul] at g4
    exact g4
  have hlast : ((k.interp n).val 1)⁻¹ = c := by
    have := k.interp_tick n (j := n + 1) le_rfl
    rwa [tick_last] at this
  exact ⟨key _ _ (k.interp_tick n (by omega)) rfl rfl,
    key _ _ rfl (k.interp_tick n (by omega)) hlast⟩

/-- A law belongs to the region if it passes the tests of all interpolations on grids. -/
theorem Motion.free_of_interp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : Motion P) {u : ℝ} {ν : Measure ℝ}
    (h : ∀ (k : Price) (n : ℕ),
      M.least (k.interp n) u ν ≤ ENNReal.ofReal (k.interp n).budget) : ν ∈ M.free u := by
  refine Motion.mem_free.2 fun k ε hε => ?_
  set b := k.budget with hb
  have hb0 : 0 < b := k.budget_pos
  -- a small relative error
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (3 * b + 2) ≤ ε :=
    ⟨min 1 (ε / (3 * b + 2)), lt_min one_pos (by positivity), min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (le_of_eq (div_mul_cancel₀ _ (by positivity)))⟩
  obtain ⟨n, hn⟩ := k.interp_close hδ
  have h1 := h k n
  have hp0 := (k.interp n).budget_pos
  have h2 : (k.interp n).budget ≤ (1 + δ) * b := by
    rw [hb, Price.budget, Price.budget, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one ((k.interp n).cont.intervalIntegrable _ _)
      ((k.cont.intervalIntegrable _ _).const_mul _) fun t ht => (hn t ht).2
  have h3 : M.least (k.interp n) u ν < ENNReal.ofReal ((k.interp n).budget + δ) :=
    h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  simp only [Motion.least, iInf_lt_iff] at h3
  obtain ⟨D, ⟨d1, d2⟩, d3⟩ := h3
  have d4 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 d3
  refine ⟨D, d1, d2, (M.cost_mono d1.sq (by linarith : 0 ≤ 1 + δ) fun t ht => (hn t ht).1).trans ?_⟩
  have h5 := mul_le_mul_of_nonneg_left (d4.le.trans (add_le_add_left h2 δ))
    (by linarith : 0 ≤ 1 + δ)
  nlinarith [mul_nonneg hδ.le (sub_nonneg.2 hδ1), mul_pos hδ hb0,
    mul_nonneg (mul_nonneg hδ.le (sub_nonneg.2 hδ1)) hb0.le]

/-- **Step rates suffice.** A law belongs to the region exactly when it passes the tests of all
prices with reciprocal `C + ∫ λ` over the remaining time, where `C` is positive and `λ` is a
nonnegative nondecreasing step function. -/
theorem Motion.free_iff_steps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : Motion P) {u : ℝ} {ν : Measure ℝ} :
    ν ∈ M.free u ↔ ∀ (C : ℝ) (hC : 0 < C) (rate : ℝ → ℝ) (hm : Monotone rate)
      (h0 : ∀ s, 0 ≤ rate s), (range rate).Finite →
        M.least (Price.ofRate hC hm h0) u ν ≤ ENNReal.ofReal (Price.ofRate hC hm h0).budget :=
  ⟨fun h _ _ _ _ _ _ => h _, fun h => M.free_of_interp fun k n =>
    h _ (inv_pos.2 (k.pos 1)) _ (k.rates_mono n) (k.rates_nonneg n) (k.rates_finite n)⟩

end Band
