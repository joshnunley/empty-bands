import FreePrice
import Necessity
import SearchLimit

/-! Bounds for the height, and dilation. The height is positive and at most `1 + a²`. If `u²` is
larger than the height, then the region contains a law outside a larger band. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal unitInterval
namespace Band
open Access (Input inputs before Schedule)

section
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (M : Motion P)

omit [IsProbabilityMeasure P] in
lemma Motion.path_law : P.map (M.path 1) = gaussianReal 0 1 := by
  have h := M.step 0 1 le_rfl zero_le_one le_rfl
  simpa [M.zero] using h

omit [IsProbabilityMeasure P] in
lemma Motion.path_mean : ∫ ω, M.path 1 ω ∂P = 0 := by
  have h : ∫ x, x ∂(P.map (M.path 1)) = ∫ ω, M.path 1 ω ∂P :=
    integral_map M.path_admits.meas.aemeasurable (by fun_prop)
  rw [← h, M.path_law]; simp

/-- The mean of a price is nearly the average of its values on a fine grid. -/
lemma Price.riemann (k : Price) {n : ℕ} {δ : ℝ} (hn : ∀ j ≤ n, k.rise n j ≤ δ) :
    1 / ((n : ℝ) + 1) * ∑ j ∈ Finset.range (n + 1), k.val (tick n (j + 1)) ≤ k.budget + δ := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : k.budget = ∑ j ∈ Finset.range (n + 1),
      ∫ t in tick n j..tick n (j + 1), k.val t := by
    rw [Price.budget, intervalIntegral.sum_integral_adjacent_intervals fun j _ =>
      k.cont.intervalIntegrable _ _, tick_zero, tick_last]
  have h2 : ∀ j ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * (k.val (tick n (j + 1)) - δ) ≤
      ∫ t in tick n j..tick n (j + 1), k.val t := by
    intro j hj
    have h3 := tick_mono n (Nat.le_succ j)
    have h4 : tick n (j + 1) - tick n j = 1 / ((n : ℝ) + 1) := by unfold tick; push_cast; ring
    have h5 := intervalIntegral.integral_mono_on h3
      (intervalIntegrable_const (μ := volume) (c := k.val (tick n j)))
      (k.cont.intervalIntegrable _ _) fun t ht => k.mono ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul, h4] at h5
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h5
    have := hn j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    unfold Price.rise at this
    linarith
  have h6 := Finset.sum_le_sum h2
  rw [← h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_sub] at h6
  have h7 : 1 / ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * δ) = δ := by push_cast; field_simp
  rw [h7] at h6
  linarith

/-- The cost of a constant target. -/
lemma Motion.cost_const (k : Price) (c : ℝ) :
    M.cost k (fun ω => c - M.path 1 ω) ≤ c ^ 2 * k.val 0 + k.budget := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨n, hn⟩ := (k.fine hδ).exists
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hD : M.Admits fun ω => c - M.path 1 ω :=
    ⟨measurable_const.sub M.path_admits.known, (memLp_const c).sub M.path_admits.sq⟩
  have hs := M.step_memLp le_rfl zero_le_one le_rfl
  simp only [M.zero, sub_zero] at hs
  have h1 : ∫ ω, (c - M.path 1 ω) ^ 2 ∂P = c ^ 2 + 1 := by
    have e : ∀ ω, (c - M.path 1 ω) ^ 2 = c ^ 2 + (M.path 1 ω ^ 2 - 2 * c * M.path 1 ω) :=
      fun ω => by ring
    have i1 : Integrable (fun ω => M.path 1 ω ^ 2) P := hs.1.integrable_sq
    have i2 : Integrable (fun ω => 2 * c * M.path 1 ω) P :=
      (hs.1.integrable (by norm_num)).const_mul _
    have i3 : Integrable (fun ω => M.path 1 ω ^ 2 - 2 * c * M.path 1 ω) P := i1.sub i2
    simp_rw [e]
    rw [integral_add (integrable_const _) i3, integral_sub i1 i2, integral_const_mul,
      M.path_mean, hs.2]
    simp
  have h2 : ∀ j ∈ Finset.range (n + 1), k.rise n j * M.miss (fun ω => c - M.path 1 ω) (tick n j) ≤
      k.rise n j - (k.val (tick n (j + 1)) - k.val (tick n j)) * (j / ((n : ℝ) + 1)) := by
    intro j hj
    have hj' : j ≤ n + 1 := (Finset.mem_range.1 hj).le
    have ht := tick_mem hj'
    have hst := M.step_memLp ht.1 ht.2 le_rfl
    have h3 := M.miss_le hD.sq (t := tick n j) (G := fun ω => c - M.path (tick n j) ω)
      ((memLp_const c).sub (by
        have := M.step_memLp le_rfl ht.1 ht.2
        simpa [M.zero] using this.1)) (measurable_const.sub (M.known _ ht))
    have e : ∀ ω, (c - M.path 1 ω - (c - M.path (tick n j) ω)) ^ 2 =
        (M.path 1 ω - M.path (tick n j) ω) ^ 2 := fun ω => by ring
    simp_rw [e] at h3
    rw [hst.2] at h3
    refine (mul_le_mul_of_nonneg_left h3 (k.rise_nonneg n j)).trans (le_of_eq ?_)
    unfold Price.rise tick; ring
  refine (M.cost_le k hD.sq n).trans ?_
  have h4 := Finset.sum_le_sum h2
  rw [Finset.sum_sub_distrib, grid_sum (fun j => k.val (tick n j))] at h4
  have h5 : ∑ j ∈ Finset.range (n + 1), k.rise n j = k.val 1 - k.val 0 := by
    have := Finset.sum_range_sub (fun j => k.val (tick n j)) (n + 1)
    rwa [tick_last, tick_zero] at this
  have h6 : ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = 1 := by push_cast; exact div_self hN.ne'
  rw [h5, h6, tick_last, mul_one] at h4
  have h7 := k.riemann hn
  rw [h1]
  linarith

/-- **Upper bound for the height**, by the constant target `a`. -/
theorem Motion.height_le (a : ℝ) : M.height a ≤ ENNReal.ofReal (1 + a ^ 2) := by
  refine (M.height_le_iff (by positivity)).2 fun k ε hε => ⟨fun ω => a - M.path 1 ω,
    ⟨measurable_const.sub M.path_admits.known, (memLp_const a).sub M.path_admits.sq⟩,
    Eventually.of_forall fun ω => ?_, ?_⟩
  · rw [add_sub_cancel]; exact le_abs_self a
  · have h1 := M.cost_const k a
    have h2 := mul_le_mul_of_nonneg_left k.le_budget (sq_nonneg a)
    linarith

omit [IsProbabilityMeasure P] in
lemma Motion.cost_path (k : Price) [IsProbabilityMeasure P] : M.cost k (M.path 1) ≤ k.budget := by
  have h1 := M.cost_const k 0
  have h2 := M.cost_mul k (-1) (D := M.path 1)
  have e : (fun ω => (0 : ℝ) - M.path 1 ω) = fun ω => -1 * M.path 1 ω := by funext ω; ring
  rw [e, h2] at h1
  linarith

/-- The height is positive. -/
theorem Motion.height_pos {a : ℝ} (ha : 0 < a) : 0 < M.height a := by
  by_contra h
  have h : M.height a ≤ ENNReal.ofReal 0 := by simpa using h
  set L := ∫ x, inside a x ∂(gaussianReal 0 1) with hL
  have hc := inside_cont a
  have h0 : ∀ x, 0 ≤ inside a x := fun x => by unfold inside; positivity
  have hi : Integrable (inside a) (gaussianReal 0 1) := by
    refine (integrable_const (a ^ 2)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    unfold inside
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith [abs_nonneg x]) ha.le) 2
  have hL0 : 0 < L := by
    rw [hL, integral_pos_iff_support_of_nonneg h0 hi]
    set b := min a 1 with hb
    have hb0 : 0 < b := lt_min ha one_pos
    have h1 : 0 < band b := lt_of_lt_of_le (by positivity) (band_ge hb0.le (min_le_right _ _))
    have h2 : 0 < gaussianReal 0 1 (Ioo (-b) b) := by
      rw [band, measureReal_def] at h1
      exact (ENNReal.toReal_pos_iff.1 h1).1
    refine h2.trans_le (measure_mono fun x hx => ?_)
    have h3 : |x| < a := (abs_lt.2 hx).trans_le (min_le_left _ _)
    have h4 : 0 < inside a x := by
      unfold inside
      have : 0 < max (a - |x|) 0 := lt_max_of_lt_left (by linarith)
      positivity
    exact h4.ne'
  obtain ⟨D, d1, d2, d3⟩ := (M.height_le_iff le_rfl).1 h (Price.flat 1 one_pos) (L / 2)
    (half_pos hL0)
  have h1 := (M.total_le (Price.flat 1 one_pos) d1.sq).trans d3
  simp only [Price.flat, one_mul, zero_mul, zero_add] at h1
  have h2 : L = ∫ ω, inside a (M.path 1 ω) ∂P := by
    rw [hL, ← M.path_law, integral_map M.path_admits.meas.aemeasurable hc.aestronglyMeasurable]
  have h3 : ∫ ω, inside a (M.path 1 ω) ∂P ≤ ∫ ω, D ω ^ 2 ∂P := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => h0 _) d1.sq.integrable_sq
      (d2.mono fun ω hω => ?_)
    have h4 := abs_add_le (M.path 1 ω) (D ω)
    change inside a (M.path 1 ω) ≤ D ω ^ 2
    rw [← sq_abs (D ω)]
    unfold inside
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg _)) 2
  linarith

/-- The cost of a sum, from an inequality between squares. -/
lemma Motion.cost_combine (k : Price) {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {α β p q : ℝ} (h : ∀ x y : ℝ, (α * x + β * y) ^ 2 ≤ p * x ^ 2 + q * y ^ 2) :
    M.cost k (fun ω => α * X ω + β * Y ω) ≤ p * M.cost k X + q * M.cost k Y := by
  have hZ : MemLp (fun ω => α * X ω + β * Y ω) 2 P := (hX.const_mul α).add (hY.const_mul β)
  have key : ∀ {A B C : Ω → ℝ}, MemLp A 2 P → MemLp B 2 P →
      (∀ ω, C ω = α * A ω + β * B ω) → ∫ ω, C ω ^ 2 ∂P ≤
        p * ∫ ω, A ω ^ 2 ∂P + q * ∫ ω, B ω ^ 2 ∂P := by
    intro A B C hA hB hC
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hA.integrable_sq.const_mul p) (hB.integrable_sq.const_mul q)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      ((hA.integrable_sq.const_mul p).add (hB.integrable_sq.const_mul q))
      (Eventually.of_forall fun ω => ?_)
    change C ω ^ 2 ≤ _
    rw [hC]; exact h _ _
  have h1 : ∀ t, M.miss (fun ω => α * X ω + β * Y ω) t ≤ p * M.miss X t + q * M.miss Y t := by
    intro t
    have a1 : MemLp (P[X | M.past t]) 2 P := hX.condExp (by norm_num)
    have a2 : MemLp (P[Y | M.past t]) 2 P := hY.condExp (by norm_num)
    refine (M.miss_le hZ (G := fun ω => α * (P[X | M.past t]) ω + β * (P[Y | M.past t]) ω)
      ((a1.const_mul α).add (a2.const_mul β))
      ((stronglyMeasurable_condExp.measurable.const_mul α).add
        (stronglyMeasurable_condExp.measurable.const_mul β))).trans ?_
    exact key (A := fun ω => X ω - (P[X | M.past t]) ω) (B := fun ω => Y ω - (P[Y | M.past t]) ω)
      (hX.sub a1) (hY.sub a2) fun ω => by ring
  have h2 : ∫ t in (0 : ℝ)..1, M.miss (fun ω => α * X ω + β * Y ω) t ∂k.clock.measure ≤
      p * ∫ t in (0 : ℝ)..1, M.miss X t ∂k.clock.measure +
        q * ∫ t in (0 : ℝ)..1, M.miss Y t ∂k.clock.measure := by
    have i1 : IntervalIntegrable (M.miss X) k.clock.measure 0 1 := (M.miss_anti hX).intervalIntegrable
    have i2 : IntervalIntegrable (M.miss Y) k.clock.measure 0 1 := (M.miss_anti hY).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul p) (i2.const_mul q)]
    exact intervalIntegral.integral_mono_on zero_le_one (M.miss_anti hZ).intervalIntegrable
      ((i1.const_mul p).add (i2.const_mul q)) fun t _ => h1 t
  have h3 := mul_le_mul_of_nonneg_left (key (C := fun ω => α * X ω + β * Y ω) hX hY
    fun _ => rfl) (k.pos 0).le
  simp only [Motion.cost]
  linarith

/-- **Dilation.** If `u²` is larger than the height, the region contains a law that avoids a larger
band. -/
theorem Motion.free_wider {a u : ℝ} (hu : 0 < u) (h : M.height a < ENNReal.ofReal (u ^ 2)) :
    ∃ θ > 0, ∃ ν ∈ M.free u, ∀ᵐ x ∂ν, (1 + θ) * a ≤ |x| := by
  have hfin : M.height a ≠ ⊤ := (h.trans ENNReal.ofReal_lt_top).ne
  set b := (M.height a).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hbu : b < u ^ 2 := by
    rw [← ENNReal.ofReal_toReal hfin] at h
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h
  have h1 : √b < u := (Real.sqrt_lt' hu).2 hbu
  set s := (√b + u) / 2 with hs
  have hs0 : 0 < s := by have := Real.sqrt_nonneg b; positivity
  have hsu : s < u := by linarith
  have hbs : b ≤ s ^ 2 := (Real.sqrt_le_left hs0.le).1 (by linarith)
  set θ := (u - s) / (1 + s) with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθu : θ + (1 + θ) * s = u := by
    have : (1 + s) ≠ 0 := by linarith
    rw [hθ]; field_simp; ring
  refine ⟨θ, hθ0, M.free_attained hu fun k ε hε => ?_⟩
  set c := u * ((1 + θ) / s) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨E, e1, e2, e3⟩ := (M.height_le_iff hb0).1 (ENNReal.ofReal_toReal hfin).ge k (ε / c)
    (by positivity)
  refine ⟨fun ω => θ * M.path 1 ω + (1 + θ) * E ω, (M.path_admits.mul θ).add (e1.mul (1 + θ)),
    e2.mono fun ω hω => ?_, ?_⟩
  · have e : M.path 1 ω + (θ * M.path 1 ω + (1 + θ) * E ω) = (1 + θ) * (M.path 1 ω + E ω) := by ring
    rw [e, abs_mul, abs_of_pos (by linarith : 0 < 1 + θ)]
    exact mul_le_mul_of_nonneg_left hω (by linarith)
  · have h2 := M.cost_combine k M.path_admits.sq e1.sq (α := θ) (β := 1 + θ) (p := u * θ) (q := c)
      fun x y => (dilate_sq (x := x) (y := y) hθ0.le hs0 hθu).trans (le_of_eq (by rw [hc]; ring))
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (M.cost_path k) (by positivity : 0 ≤ u * θ)
    have h4 := mul_le_mul_of_nonneg_left (e3.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right hbs k.budget_pos.le) (ε / c))) hc0.le
    have h5 : c * (s ^ 2 * k.budget + ε / c) = u * ((1 + θ) * s) * k.budget + ε := by
      rw [mul_add, mul_div_cancel₀ _ hc0.ne', hc]; field_simp
    have h6 : u * θ * k.budget + u * ((1 + θ) * s) * k.budget = u ^ 2 * k.budget := by
      rw [← hθu]; ring
    linarith

end

end Band
