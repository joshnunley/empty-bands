import Horizon
import Envelope

/-! A finite calculation encloses the constant. The initial part of a price is replaced by a
single step, the rest is rounded to a grid, and the integral is truncated. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace Band

variable {S T p b : ℝ} {L : List (ℝ × ℝ)} {f g : ℝ → ℝ}

/-- The standard normal upper tail. -/
def upper (z : ℝ) : ℝ := (gaussianReal 0 1).real (Ioi z)

lemma upper_nonneg (z : ℝ) : 0 ≤ upper z := measureReal_nonneg

/-- The lower tail of a Gaussian of variance `b`. -/
lemma lower_tail (hb : 0 < b) (z : ℝ) : (gauss b).real (Iio (-(√b * z))) = upper z := by
  have hs : 0 < √b := Real.sqrt_pos.2 hb
  have h1 : (gaussianReal 0 1).map (fun x => -√b * x) = gauss b := by
    rw [gaussianReal_map_const_mul, gauss, mul_zero]
    congr 1
    rw [mul_one]
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ hb.le]
    simp [Real.sq_sqrt hb.le]
  rw [← h1, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iio, upper,
    measureReal_def]
  congr 2
  ext x
  simp only [mem_preimage, mem_Iio, mem_Ioi]
  rw [neg_mul, neg_lt_neg_iff, mul_lt_mul_iff_right₀ hs]

/-- Past distance `1 + b ^ (1/4)` both terms of the envelope are tiny. -/
lemma envelope_small {y : ℝ} (hb : 0 < b) (hy : 1 + b ^ (1 / 4 : ℝ) ≤ y) :
    part b y ≤ upper (b ^ (-(1 / 4) : ℝ)) ∧ gap b y ^ 2 ≤ b * upper (b ^ (-(1 / 4) : ℝ)) := by
  have hq : 0 < b ^ (1 / 4 : ℝ) := by positivity
  have h1 : part b y ≤ upper (b ^ (-(1 / 4) : ℝ)) := by
    rw [← lower_tail hb]
    refine measureReal_mono (Iio_subset_Iio ?_)
    have e : √b * b ^ (-(1 / 4) : ℝ) = b ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]; norm_num
    rw [e]; linarith
  refine ⟨h1, (gap_sq_le b y).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h1 hb.le))⟩
  rw [part, ← stein_gap hb.le]
  have i1 : Integrable (fun x => x * max (1 - y - x) 0) (gauss b) := by
    refine Integrable.mono' (((pow_int b 2).const_mul 2).add (integrable_const ((1 - y) ^ 2)))
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
    have h2 : max (1 - y - x) 0 ≤ |1 - y| + |x| :=
      max_le ((le_abs_self _).trans (abs_sub _ _)) (by positivity)
    have h3 : (0 : ℝ) ≤ max (1 - y - x) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
    have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg x)
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|x| - |1 - y|), sq_abs x, sq_abs (1 - y)]
  refine integral_mono (pos_sq_int b _) (by simp only [neg_mul]; exact i1.neg) fun x => ?_
  simp only
  rcases le_total (1 - y - x) 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h, sq]
    exact mul_le_mul_of_nonneg_right (by linarith) h

/-- The profile at a small time is below a slightly enlarged initial profile. -/
theorem early {ε t a : ℝ} (hb : 0 < b) (hε : 0 < ε) (h : IsPrice b ((t, a) :: L)) (x : ℝ) :
    answer ((t, a) :: L) x ≤ (1 + ε) * base (last a L) (1 + b ^ (1 / 4 : ℝ)) x +
      2 * (1 + ε⁻¹) * upper (b ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨t', a', L', e, he⟩ := enveloped_answer h
  obtain ⟨t'', a'', L'', e', ht, ha, hL, hT, hB⟩ := h.cases
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (t = t' ∧ a = a') ∧ L = L' := by simpa using e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (t = t'' ∧ a = a'') ∧ L = L'' := by simpa using e'
  set R := 1 + b ^ (1 / 4 : ℝ)
  set c := max (R - |x|) 0 with hc
  set P := upper (b ^ (-(1 / 4) : ℝ))
  have hP : 0 ≤ P := upper_nonneg _
  have hc0 : 0 ≤ c := le_max_right _ _
  have hR : R ≤ |x| + c := by have : R - |x| ≤ c := le_max_left _ _; linarith
  obtain ⟨h1, h2⟩ := envelope_small hb hR
  have h3 := he (|x| + c) (-c)
  rw [show |x| + c + -c = |x| by ring, (answer_profile h).abs, sub_neg_eq_add] at h3
  set w := last a L
  have hw : 0 < w := hL.last_pos ha
  have hwb : w * b ≤ 1 := by
    have h4 := hL.budget_ge
    have h5 := mul_le_mul_of_nonneg_left hL.last_le ht.le
    rw [← hT]; linarith
  set y := gap b (|x| + c)
  have h6 : (y + c) ^ 2 ≤ (1 + ε) * c ^ 2 + (1 + ε⁻¹) * y ^ 2 := by
    have : (1 + ε) * c ^ 2 + (1 + ε⁻¹) * y ^ 2 - (y + c) ^ 2 = (ε * c - y) ^ 2 / ε := by
      field_simp; ring
    have : 0 ≤ (ε * c - y) ^ 2 / ε := by positivity
    linarith
  have hε' : 0 < ε⁻¹ := inv_pos.2 hε
  have h7 : w * y ^ 2 ≤ P := by
    calc w * y ^ 2 ≤ w * (b * P) := by gcongr
      _ = (w * b) * P := by ring
      _ ≤ 1 * P := by gcongr
      _ = P := one_mul P
  have h8 : budget ((t, a) :: L) * part b (|x| + c) ≤ 1 * P :=
    mul_le_mul h.budget_le h1 (part_nonneg _ _) zero_le_one
  have h9 : base w R x = w * c ^ 2 := rfl
  rw [h9]
  have h10 := mul_le_mul_of_nonneg_left h6 hw.le
  have h11 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 1 + ε⁻¹)
  have h12 : 0 ≤ ε⁻¹ * P := by positivity
  linarith

/-! ### Rounding -/

/-- The grid price with values `u k` on intervals of length `h`. -/
def grid (h u : ℝ) (ks : List ℕ) : List (ℝ × ℝ) := ks.map fun k : ℕ => (h, u * (k : ℝ))

lemma grid_cons (h u : ℝ) (k : ℕ) (ks : List ℕ) : grid h u (k :: ks) = (h, u * k) :: grid h u ks := rfl

lemma grid_span (h u : ℝ) (ks : List ℕ) : span (grid h u ks) = ks.length * h := by
  induction ks with
  | nil => simp [grid]
  | cons k ks ih =>
    rw [grid_cons, span_cons, ih, List.length_cons]
    push_cast; ring

lemma round_up {ζ : ℝ} (hζ : 0 < ζ) (hp : 0 < p) :
    p ≤ ζ * ⌈p / ζ⌉₊ ∧ ζ * ⌈p / ζ⌉₊ ≤ p + ζ := by
  have h1 := Nat.le_ceil (p / ζ)
  have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ p / ζ)).le
  rw [div_le_iff₀ hζ] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 hζ.le
  rw [mul_add, mul_div_cancel₀ _ hζ.ne'] at h3
  exact ⟨by linarith, by linarith⟩

/-- Every price is below a grid price with a slightly larger budget. -/
lemma round {h ζ : ℝ} (hh : 0 < h) (hζ : 0 < ζ) (n : ℕ) (hp : 0 < p) (hL : Steps p L)
    (hs : span L = (n + 1) * h) :
    ∃ K ks, ks.length = n ∧ Below K (grid h ζ (⌈p / ζ⌉₊ :: ks)) ∧ Steps p K ∧
      (∀ f, Profile f → evolve K p f = evolve L p f) ∧
      Steps (ζ * ⌈p / ζ⌉₊) (grid h ζ (⌈p / ζ⌉₊ :: ks)) ∧
      budget (grid h ζ (⌈p / ζ⌉₊ :: ks)) ≤ h * p + budget L + (n + 1) * h * ζ := by
  obtain ⟨r1, r2⟩ := round_up hζ hp
  have r3 : 0 < ζ * ⌈p / ζ⌉₊ := hp.trans_le r1
  have r4 := mul_le_mul_of_nonneg_left r2 hh.le
  induction n generalizing p L with
  | zero =>
    have hne : L ≠ [] := by rintro rfl; simp at hs; linarith
    refine ⟨L, [], rfl, ?_, hL, fun _ _ => rfl, (steps_cons _ _ _).2 ⟨hh, r3, le_rfl, trivial⟩, ?_⟩
    · have := Below.cons hne (fun s hs => (hL.mem_le hs).2.2.trans r1) (t := h)
        (by rw [hs]; simp) .nil
      rwa [List.append_nil] at this
    · have := hL.budget_nonneg hp
      simp [grid]; linarith
  | succ n ih =>
    have hn : (0 : ℝ) < (n + 1) * h := by positivity
    push_cast at hs
    obtain ⟨M, N, a1, a2, a3, a4, a5, a6, a7⟩ := Band.cut hL hh (by rw [hs]; linarith)
    rw [steps_append] at a4
    have hq := a4.1.last_pos hp
    obtain ⟨b1, b2⟩ := round_up hζ hq
    obtain ⟨K, ks, c1, c2, c3, c4, c5, c6⟩ := ih hq a4.2 (by rw [a5, hs]; ring) b1 b2
      (hq.trans_le b1) (mul_le_mul_of_nonneg_left b2 hh.le)
    have hle : ζ * ⌈last p M / ζ⌉₊ ≤ ζ * ⌈p / ζ⌉₊ := by
      have := a4.1.last_le
      gcongr
    refine ⟨M ++ K, ⌈last p M / ζ⌉₊ :: ks, by simp [c1], ?_, steps_append.2 ⟨a4.1, c3⟩, ?_, ?_, ?_⟩
    · exact Below.cons a1 (fun s hs => (a4.1.mem_le hs).2.2.trans r1) a3 c2
    · intro f hf
      rw [← a7 f hf, evolve_append, evolve_append, c4 _ (evolve_profile a4.1 hf)]
    · exact (steps_cons _ _ _).2 ⟨hh, r3, le_rfl, c5.weaken hle⟩
    · have h1 := a4.1.budget_ge
      rw [a3] at h1
      rw [budget_append] at a6
      rw [grid_cons, budget_cons]
      push_cast
      linarith

/-! ### The grid masses -/

/-- The total integrals for all prices on `N` equal intervals with values in `u ℕ`. -/
def gridMasses (S : ℝ) (N : ℕ) (u : ℝ) : Set ℝ :=
  {M | ∃ ks : List ℕ, ks.length = N ∧ IsPrice S (grid (S / N) u ks) ∧
    M = mass (answer (grid (S / N) u ks))}

/-- The largest total integral over grid prices. -/
def gridMass (S : ℝ) (N : ℕ) (u : ℝ) : ℝ := sSup (gridMasses S N u)

variable {N : ℕ} {u : ℝ}

lemma gridMasses_finite (hS : 0 < S) (hN : 0 < N) (hu : 0 < u) : (gridMasses S N u).Finite := by
  have hh : 0 < S / N := by positivity
  set B := ⌈1 / (S / N * u)⌉₊ + 1
  refine (finite_range fun v : Fin N → Fin B =>
    mass (answer (grid (S / N) u (List.ofFn fun i => (v i).val)))).subset ?_
  rintro _ ⟨ks, h1, h2, rfl⟩
  have h3 : ∀ k ∈ ks, k < B := by
    intro k hk
    have hm : (S / N, u * k) ∈ grid (S / N) u ks := List.mem_map.2 ⟨k, hk, rfl⟩
    have h4 : S / N * (u * k) ≤ budget (grid (S / N) u ks) := by
      refine List.single_le_sum (l := (grid (S / N) u ks).map fun s => s.1 * s.2) ?_ _
        (List.mem_map.2 ⟨_, hm, rfl⟩)
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact (mul_pos (h2.duration s hs) (h2.positive s hs)).le
    have h5 : (k : ℝ) ≤ 1 / (S / N * u) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [h2.budget_le]
    exact Nat.lt_succ_of_le (Nat.cast_le.1 (h5.trans (Nat.le_ceil _)))
  subst h1
  refine ⟨fun i => ⟨ks.get i, h3 _ (ks.get_mem i)⟩, ?_⟩
  simp only [List.ofFn_get]

lemma gridMasses_nonempty (hS : 0 < S) (hN : 0 < N) (hu : 0 < u) (hu' : S * u ≤ 1) :
    (gridMasses S N u).Nonempty := by
  have hh : 0 < S / N := by positivity
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have key : ∀ m : ℕ, Steps (u * (1 : ℕ)) (grid (S / (n + 1 : ℕ)) u (List.replicate m 1)) ∧
      budget (grid (S / (n + 1 : ℕ)) u (List.replicate m 1)) = m * (S / (n + 1 : ℕ) * u) := by
    intro m
    induction m with
    | zero => exact ⟨trivial, by simp [grid]⟩
    | succ m ih =>
      rw [List.replicate_succ, grid_cons, steps_cons, budget_cons, ih.2]
      refine ⟨⟨hh, by simpa using hu, le_rfl, ih.1⟩, ?_⟩
      push_cast; ring
  refine ⟨_, List.replicate (n + 1) 1, by simp, ?_, rfl⟩
  have h1 := key (n + 1)
  have h2 := grid_span (S / (n + 1 : ℕ)) u (List.replicate (n + 1) 1)
  rw [List.length_replicate, mul_div_cancel₀ _ (by positivity)] at h2
  have h3 : budget (grid (S / (n + 1 : ℕ)) u (List.replicate (n + 1) 1)) ≤ 1 := by
    rw [h1.2, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]; exact hu'
  rw [List.replicate_succ, grid_cons] at h1 h2 h3 ⊢
  rw [steps_cons] at h1
  rw [span_cons] at h2
  rw [budget_cons] at h3
  exact isPrice_cons h1.1.1 h1.1.2.1 h1.1.2.2.2 h2 h3

/-- The largest grid mass is attained. -/
theorem gridMass_greatest (hS : 0 < S) (hN : 0 < N) (hu : 0 < u) (hu' : S * u ≤ 1) :
    IsGreatest (gridMasses S N u) (gridMass S N u) :=
  ⟨(gridMasses_nonempty hS hN hu hu').csSup_mem (gridMasses_finite hS hN hu),
    fun _ h => le_csSup (gridMasses_finite hS hN hu).bddAbove h⟩

lemma gridMass_le (hS : 0 < S) (hN : 0 < N) (hu : 0 < u) (hu' : S * u ≤ 1) :
    gridMass S N u ≤ horizonMass S := by
  obtain ⟨ks, -, h, e⟩ := (gridMass_greatest hS hN hu hu').1
  rw [e]; exact mass_le_horizon h

/-- A price with a large initial value has a controlled total integral. -/
lemma rounded_mass {ζ D : ℝ} (hS : 0 < S) (hN : 0 < N) (hζ : 0 < ζ) (hp : 0 < p) (hL : Steps p L)
    (hs : span L = S) (hD : S / N * p + budget L + S * ζ ≤ D) :
    mass (evolve L p (base p 1)) ≤ D * gridMass S N (ζ / D) := by
  have hh : 0 < S / N := by positivity
  have hD0 : 0 < D := by
    have := hL.budget_nonneg hp
    have : 0 < S / N * p := by positivity
    have : 0 < S * ζ := by positivity
    linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hn : ((n : ℝ) + 1) * (S / (n + 1 : ℕ)) = S := by push_cast; field_simp
  obtain ⟨K, ks, c1, c2, c3, c4, c5, c6⟩ := round hh hζ n hp hL (by rw [hs, Nat.succ_eq_add_one, hn])
  simp only [Nat.succ_eq_add_one] at *
  set h := S / (n + 1 : ℕ)
  set q := ζ * ⌈p / ζ⌉₊ with hq
  have hpq : p ≤ q := (round_up hζ hp).1
  have hq0 : 0 < q := hp.trans_le hpq
  have hb := base_profile hp.le zero_le_one (r := 1)
  have hb' := base_profile hq0.le zero_le_one (r := 1)
  set G := grid h ζ (⌈p / ζ⌉₊ :: ks) with hGdef
  have hG : G = (h, q) :: grid h ζ ks := rfl
  -- normalize the grid price
  have e0 : (G.map fun s => (s.1, D⁻¹ * s.2)) = grid h (ζ / D) (⌈p / ζ⌉₊ :: ks) := by
    rw [hGdef, grid, grid, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp]
    congr 1; ring
  have hDi : 0 < D⁻¹ := inv_pos.2 hD0
  have h1 : IsPrice S (grid h (ζ / D) (⌈p / ζ⌉₊ :: ks)) := by
    have s1 := grid_span h ζ (⌈p / ζ⌉₊ :: ks)
    rw [← hGdef, List.length_cons, c1] at s1
    push_cast at s1
    rw [hn] at s1
    have s2 : budget G ≤ D := by
      have : ((n : ℝ) + 1) * h * ζ = S * ζ := by rw [hn]
      linarith
    rw [← e0]
    rw [hG, List.map_cons]
    rw [hG] at c5 s1 s2
    rw [steps_cons] at c5
    rw [span_cons] at s1
    rw [budget_cons] at s2
    refine isPrice_cons hh (mul_pos hDi hq0) (steps_smul hDi c5.2.2.2) (by rw [span_smul]; exact s1) ?_
    rw [budget_smul]
    calc h * (D⁻¹ * q) + D⁻¹ * budget (grid h ζ ks) = D⁻¹ * (h * q + budget (grid h ζ ks)) := by ring
      _ ≤ D⁻¹ * D := by gcongr
      _ = 1 := inv_mul_cancel₀ hD0.ne'
  have h2 : mass (answer (grid h (ζ / D) (⌈p / ζ⌉₊ :: ks))) ≤ gridMass S (n + 1) (ζ / D) :=
    le_csSup (gridMasses_finite hS hN (by positivity)).bddAbove ⟨_, by simp [c1], h1, rfl⟩
  rw [← e0, answer_smul hDi, mass, integral_const_mul, inv_mul_le_iff₀ hD0] at h2
  refine le_trans ?_ h2
  refine mass_mono (evolve_profile hL hb) ?_ fun x => ?_
  · rw [hG, answer_eq hq0 le_rfl, ← hG]; exact evolve_profile c5 hb'
  · rw [← c4 _ hb, hG, answer_eq hq0 le_rfl, ← hG]
    exact evolve_below c2 c3 c5 hp hpq hb hb' (fun y => by rw [drop_base hp hpq]) x

/-- Changing the unit of length. -/
lemma base_rescale {R : ℝ} (hR : 0 < R) (hL : Steps p L) :
    mass (evolve L p (base p R)) =
      R * mass (evolve (L.map fun s => (s.1 / R ^ 2, R ^ 2 * s.2)) (R ^ 2 * p)
        (base (R ^ 2 * p) 1)) := by
  set K := L.map fun s => (s.1 / R ^ 2, R ^ 2 * s.2) with hK
  have hK' : Steps (R ^ 2 * p) K := by
    rw [hK]
    clear hK
    induction L generalizing p with
    | nil => trivial
    | cons s L ih =>
      rw [List.map_cons, steps_cons]
      exact ⟨div_pos hL.1 (by positivity), mul_pos (by positivity) hL.2.1,
        mul_le_mul_of_nonneg_left hL.2.2.1 (by positivity), ih hL.2.2.2⟩
  have h1 := evolve_scale hR hK' (base (R ^ 2 * p) 1)
  have e1 : (K.map fun s => (R ^ 2 * s.1, s.2 / R ^ 2)) = L := by
    rw [hK, List.map_map]
    refine (List.map_congr_left fun s _ => ?_).trans (List.map_id L)
    simp only [Function.comp, id]
    ext
    · simp only; field_simp
    · simp only; field_simp
  have e2 : (fun x => base (R ^ 2 * p) 1 (x / R)) = base p R := by
    funext x
    have : max (R - |x|) 0 = R * max (1 - |x / R|) 0 := by
      rw [mul_max_of_nonneg _ _ hR.le, mul_zero, abs_div, abs_of_pos hR]
      congr 1; field_simp
    rw [base, base, this]; ring
  rw [e1, e2, mul_div_cancel_left₀ _ (by positivity)] at h1
  rw [h1, mass, Measure.integral_comp_div (evolve K (R ^ 2 * p) (base (R ^ 2 * p) 1)) R,
    abs_of_pos hR, smul_eq_mul, mass]

/-- **Finite bounds for the constant.** -/
theorem grid_bounds {ζ ε H R D : ℝ} (hS : 2 ≤ S) (hb : 0 < b) (hN : 0 < N) (hζ : 0 < ζ)
    (hε : 0 < ε) (hH : 0 < H) (hR : R = 1 + b ^ (1 / 4 : ℝ)) (hT : T = b + R ^ 2 * S)
    (hD : D = 1 + S / N * R ^ 2 / b + S * ζ) :
    gridMass S N (ζ / D) - 664 * S ^ (-(1 / 6) : ℝ) ≤ limitMass ∧
    limitMass ≤ (1 + ε) * R * D * gridMass S N (ζ / D) +
      4 * H * (1 + ε⁻¹) * upper (b ^ (-(1 / 4) : ℝ)) + 32 * (1 + T) / H ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hq : 0 < b ^ (1 / 4 : ℝ) := by positivity
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hD1 : 1 + S * ζ ≤ D := by
    have : 0 ≤ S / N * R ^ 2 / b := by positivity
    linarith
  have hD0 : 0 < D := by have : 0 < S * ζ := by positivity
                         linarith
  have hu : 0 < ζ / D := by positivity
  have hu' : S * (ζ / D) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hD0]; linarith
  refine ⟨by linarith [gridMass_le hS0 hN hu hu', (horizon_error hS).2], ?_⟩
  have hR2 : S ≤ R ^ 2 * S := le_mul_of_one_le_left hS0.le (one_le_pow₀ hR1)
  have hT1 : 1 ≤ T := by linarith
  refine (limitMass_le (by linarith : 0 < T)).trans (csSup_le (masses_nonempty (by linarith)) ?_)
  rintro _ ⟨L, h, rfl⟩
  obtain ⟨t, a, M, K, ht, ha, hM, sM, bM, hK, sK, bK, hL⟩ := h.split hb (by linarith)
  have h1 : IsPrice b ((t, a) :: M) := isPrice_cons ht ha hM sM bM
  set w := last a M with hw
  have hw0 : 0 < w := hM.last_pos ha
  set P := upper (b ^ (-(1 / 4) : ℝ))
  have hP : 0 ≤ P := upper_nonneg _
  have hwb : w * b ≤ 1 := by
    have h4 := hM.budget_ge
    have h5 := mul_le_mul_of_nonneg_left hM.last_le ht.le
    rw [← sM]; linarith
  set G := evolve K w (base w R) with hG
  have hbR := base_profile hw0.le hR0.le
  have hGp : Profile G := evolve_profile hK hbR
  have h2 : ∀ x, answer L x ≤ (1 + ε) * G x + 2 * (1 + ε⁻¹) * P := by
    intro x
    rw [hL, answer_append]
    refine evolve_affine (by linarith) hK (answer_profile h1) hbR (fun y => ?_) x
    rw [hR]; exact early hb hε h1 y
  -- the rescaled remainder
  have h3 : mass G ≤ R * (D * gridMass S N (ζ / D)) := by
    rw [hG, base_rescale hR0 hK]
    refine mul_le_mul_of_nonneg_left ?_ hR0.le
    have hR3 : 0 < R ^ 2 := by positivity
    have s1 : ∀ K : List (ℝ × ℝ), span (K.map fun s => (s.1 / R ^ 2, R ^ 2 * s.2)) = span K / R ^ 2 ∧
        budget (K.map fun s => (s.1 / R ^ 2, R ^ 2 * s.2)) = budget K := by
      intro K
      induction K with
      | nil => simp
      | cons s K ih =>
        rw [List.map_cons, span_cons, budget_cons, ih.1, ih.2, span_cons, budget_cons]
        constructor
        · ring
        · field_simp
    have s2 : ∀ {p : ℝ} {K : List (ℝ × ℝ)}, Steps p K →
        Steps (R ^ 2 * p) (K.map fun s => (s.1 / R ^ 2, R ^ 2 * s.2)) := by
      intro p K hK
      induction K generalizing p with
      | nil => trivial
      | cons s K ih =>
        rw [List.map_cons, steps_cons]
        exact ⟨div_pos hK.1 hR3, mul_pos hR3 hK.2.1, mul_le_mul_of_nonneg_left hK.2.2.1 hR3.le,
          ih hK.2.2.2⟩
    refine rounded_mass hS0 hN hζ (mul_pos hR3 hw0) (s2 hK) ?_ ?_
    · rw [(s1 K).1, sK, hT, add_sub_cancel_left, mul_div_cancel_left₀ _ hR3.ne']
    · rw [(s1 K).2, hD]
      have h4 : S / N * (R ^ 2 * w) ≤ S / N * R ^ 2 / b := by
        rw [le_div_iff₀ hb]
        have : 0 ≤ S / N * R ^ 2 := by positivity
        calc _ = S / N * R ^ 2 * (w * b) := by ring
          _ ≤ S / N * R ^ 2 * 1 := by gcongr
          _ = _ := mul_one _
      have h5 : 0 ≤ t * a + budget M := by
        have := hM.budget_nonneg ha
        positivity
      linarith
  -- integrate on a finite interval
  obtain ⟨m1, m2⟩ := second_moment h hT1
  have h4 := tail_le (answer_profile h) hH m1 m2
  have hm : MeasurableSet {x : ℝ | H < |x|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h5 := integral_add_compl hm (answer_profile h).int
  have hc : {x : ℝ | H < |x|}ᶜ = Icc (-H) H := by
    ext x; simp only [mem_compl_iff, mem_ofPred_eq, not_lt, mem_Icc, abs_le]
  rw [hc] at h5
  have i1 : IntegrableOn (fun x => (1 + ε) * G x) (Icc (-H) H) := (hGp.int.const_mul _).integrableOn
  have i2 : IntegrableOn (fun _ : ℝ => 2 * (1 + ε⁻¹) * P) (Icc (-H) H) := integrableOn_const (by simp)
  have h6 : ∫ x in Icc (-H) H, answer L x ≤ (1 + ε) * mass G + 2 * H * (2 * (1 + ε⁻¹) * P) := by
    have i3 : IntegrableOn (fun x => (1 + ε) * G x + 2 * (1 + ε⁻¹) * P) (Icc (-H) H) := i1.add i2
    refine (setIntegral_mono_on (answer_profile h).int.integrableOn i3 measurableSet_Icc
      fun x _ => h2 x).trans ?_
    rw [integral_add i1 i2, integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    have h7 : ∫ x in Icc (-H) H, G x ≤ mass G :=
      setIntegral_le_integral hGp.int (Eventually.of_forall hGp.nonneg)
    have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 1 + ε)
    linarith
  have h7 : (32 + 8 * (T - 1)) / H ^ 2 ≤ 32 * (1 + T) / H ^ 2 := by
    gcongr; linarith
  have h8 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 + ε)
  rw [mass]
  linarith

end Band
