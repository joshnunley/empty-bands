import PositiveMass

/-! The error at a finite horizon. A price on `[0, S]` is raised slightly and extended by a
geometric tail. The total integral loses at most `598 S ^ (-1/6)`, and renormalizing the price
costs at most `64 S ^ (-1/6)`. -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace Band

variable {S T p a : ℝ} {L : List (ℝ × ℝ)} {f g : ℝ → ℝ}

/-- Raise a price by a constant. -/
def raise (a : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) := L.map fun s => (s.1, s.2 + a)

@[simp] lemma raise_nil : raise a [] = [] := rfl
@[simp] lemma raise_cons (s : ℝ × ℝ) : raise a (s :: L) = (s.1, s.2 + a) :: raise a L := rfl

lemma raise_steps (ha : 0 ≤ a) (h : Steps p L) : Steps (p + a) (raise a L) := by
  induction L generalizing p with
  | nil => trivial
  | cons s L ih =>
    rw [raise_cons, steps_cons]
    exact ⟨h.1, by have := h.2.1; simp only; linarith, by have := h.2.2.1; simp only; linarith,
      ih h.2.2.2⟩

@[simp] lemma raise_span : span (raise a L) = span L := by
  induction L with
  | nil => rfl
  | cons s L ih => simp [ih]

lemma raise_budget : budget (raise a L) = budget L + a * span L := by
  induction L with
  | nil => simp
  | cons s L ih => simp [ih]; ring

lemma raise_last : last (p + a) (raise a L) = last p L + a := by
  induction L generalizing p with
  | nil => rfl
  | cons s L ih => exact ih

lemma raise_below (ha : 0 ≤ a) : Below L (raise a L) := by
  induction L with
  | nil => exact .nil
  | cons s L ih =>
    exact Below.cons (L := [s]) (by simp) (by simpa using ha) (by simp) ih

/-- Cut a price at an inner time without changing its answer. -/
lemma IsPrice.split (h : IsPrice T L) (hS : 0 < S) (hST : S < T) :
    ∃ t b M N, 0 < t ∧ 0 < b ∧ Steps b M ∧ t + span M = S ∧ t * b + budget M ≤ 1 ∧
      Steps (last b M) N ∧ span N = T - S ∧ t * b + budget M + budget N ≤ 1 ∧
      answer L = answer ((t, b) :: (M ++ N)) := by
  obtain ⟨t, p, L', rfl, ht, hp, hL, hT, hB⟩ := h.cases
  have h1 : Steps p ((t, p) :: L') := ⟨ht, hp, le_rfl, hL⟩
  obtain ⟨M, N, a1, a2, a3, a4, a5, a6, a7⟩ := Band.cut h1 hS (by rw [h.span_eq]; exact hST)
  rw [steps_append] at a4
  match M, a1 with
  | (a, b) :: M, _ =>
    have hN := a4.2.budget_nonneg (a4.1.last_pos hp)
    rw [budget_append, budget_cons, budget_cons] at a6
    rw [span_cons] at a3
    refine ⟨a, b, M, N, a4.1.1, a4.1.2.1, a4.1.2.2.2, a3, by simp only at a6; linarith, a4.2,
      by rw [a5, h.span_eq], by simp only at a6; linarith, ?_⟩
    rw [answer_eq hp le_rfl, ← a7 _ (base_profile hp.le zero_le_one),
      answer_eq a4.1.2.1 a4.1.2.2.1, List.cons_append]

lemma answer_append (t b : ℝ) (M N : List (ℝ × ℝ)) :
    answer ((t, b) :: (M ++ N)) = evolve N (last b M) (answer ((t, b) :: M)) := by
  rw [answer, answer, evolve_append]

/-- Stages `[2 ^ i S, 2 ^ (i + 1) S)` with price `q ^ 7 r ^ (10 i)`. -/
def tail (S q r : ℝ) : ℕ → ℕ → List (ℝ × ℝ)
  | 0, _ => []
  | n + 1, j => (S * 2 ^ j, q ^ 7 * r ^ (10 * j)) :: tail S q r n (j + 1)

section
variable {q r : ℝ}

lemma tail_steps (hS : 0 < S) (hq : 0 < q) (hr : 0 < r) (hr1 : r ≤ 1) (n j : ℕ) :
    Steps (q ^ 7 * r ^ (10 * j)) (tail S q r n j) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    rw [tail, steps_cons]
    exact ⟨by positivity, by positivity, le_rfl, (ih (j + 1)).weaken
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 (by omega)) (by positivity))⟩

lemma tail_span (n j : ℕ) : span (tail S q r n j) = S * 2 ^ (j + n) - S * 2 ^ j := by
  induction n generalizing j with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail, span_cons, ih, show j + 1 + n = j + (n + 1) by ring]
    simp only; ring

lemma two_pow (he : r ^ 8 = 1 / 2) (j : ℕ) : (2 : ℝ) ^ j * (r ^ j) ^ 8 = 1 := by
  rw [← pow_mul, mul_comm j, pow_mul, he, ← mul_pow]; norm_num

lemma tail_budget (hS : S * q ^ 6 = 1) (he : r ^ 8 = 1 / 2) (n j : ℕ) :
    budget (tail S q r n j) = q * ∑ i ∈ range n, (r ^ 2) ^ (j + i) := by
  induction n generalizing j with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail, budget_cons, ih, sum_range_succ', mul_add, add_comm]
    have h1 : S * 2 ^ j * (q ^ 7 * r ^ (10 * j)) = q * (r ^ 2) ^ (j + 0) := by
      have h2 := two_pow he j
      have e1 : r ^ (10 * j) = (r ^ j) ^ 8 * (r ^ j) ^ 2 := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
      have e2 : (r ^ 2) ^ (j + 0) = (r ^ j) ^ 2 := by rw [add_zero, ← pow_mul, ← pow_mul, mul_comm]
      rw [e1, e2]
      calc _ = (S * q ^ 6) * (2 ^ j * (r ^ j) ^ 8) * (q * (r ^ j) ^ 2) := by ring
        _ = _ := by rw [hS, h2]; ring
    simp only
    rw [h1]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    congr 1; omega

/-- A profile entering with total integral at most twelve is low at later times. -/
lemma late_height {c t : ℝ} (hg : Profile g) (hm : mass g ≤ 12) (hc : 0 < c) (ht : 2 ≤ t)
    (h : c ^ 2 * t = 1) (x : ℝ) : heat (t - 1) g x ≤ 8 * c := by
  refine (heat_le hg (by linarith) x).trans ?_
  have hpi := Real.pi_gt_d2
  have h1 : (√(2 * Real.pi * (t - 1)))⁻¹ ≤ 2 / 3 * c := by
    rw [inv_le_comm₀ (Real.sqrt_pos.2 (mul_pos (by positivity) (by linarith))) (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have e : (2 / 3 * c)⁻¹ ^ 2 = 9 / 4 * t := by
      have : t = 1 / c ^ 2 := by rw [eq_div_iff (by positivity)]; linarith
      rw [this]; field_simp; norm_num
    rw [e]
    nlinarith
  have := mul_le_mul hm h1 (by positivity) (by norm_num)
  linarith

/-- The loss at one of the new drops. -/
lemma tail_loss {d : ℝ} (hq : 0 < q) (hr : 0 < r) (j : ℕ) (hf : Profile f)
    (hH : ∀ x, f x ≤ 8 * (q ^ 3 * r ^ (4 * j))) (hd : 0 ≤ d)
    (hd' : d ≤ 1 / (q ^ 7 * r ^ (10 * j))) :
    mass f - mass (drop d f) ≤ 46 * q * r ^ j := by
  refine (drop_height_loss hd hf hH).trans ?_
  have e1 : r ^ (4 * j) = (r ^ j) ^ 4 := by rw [← pow_mul, mul_comm]
  have e2 : r ^ (10 * j) = (r ^ j) ^ 10 := by rw [← pow_mul, mul_comm]
  have hs : 0 < r ^ j := by positivity
  rw [e2] at hd'
  rw [e1]
  generalize r ^ j = s at *
  have h1 : √(d * (8 * (q ^ 3 * s ^ 4))) ≤ 2.86 / (q ^ 2 * s ^ 3) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc d * (8 * (q ^ 3 * s ^ 4)) ≤ 1 / (q ^ 7 * s ^ 10) * (8 * (q ^ 3 * s ^ 4)) := by gcongr
      _ = 8 / (q ^ 2 * s ^ 3) ^ 2 := by field_simp
      _ ≤ _ := by rw [div_pow]; gcongr; norm_num
  calc 2 * (8 * (q ^ 3 * s ^ 4)) * √(d * (8 * (q ^ 3 * s ^ 4)))
      ≤ 2 * (8 * (q ^ 3 * s ^ 4)) * (2.86 / (q ^ 2 * s ^ 3)) := by gcongr
    _ = 45.76 * (q * s) := by field_simp; norm_num
    _ ≤ _ := by have : 0 < q * s := by positivity
                linarith

/-- The total loss over the extension. -/
lemma tail_mass (hS : S * q ^ 6 = 1) (hS2 : 2 ≤ S) (hq : 0 < q) (hr : 0 < r) (hr1 : r ≤ 1)
    (he : r ^ 8 = 1 / 2) (hg : Profile g) (hm : mass g ≤ 12) (n j : ℕ) (hf : Profile f)
    (hfg : ∀ x, f x ≤ heat (S * 2 ^ j - 1) g x) (hp : q ^ 7 * r ^ (10 * j) ≤ p) :
    mass f - 46 * q * ∑ i ∈ range n, r ^ (j + i) ≤ mass (evolve (tail S q r n j) p f) := by
  have hS0 : 0 < S := by linarith
  induction n generalizing j f p with
  | zero => simp [tail, evolve]
  | succ n ih =>
    have hw : 0 < q ^ 7 * r ^ (10 * j) := by positivity
    have hd := drop_size hw hp
    have hSj : S ≤ S * 2 ^ j := le_mul_of_one_le_right hS0.le (one_le_pow₀ one_le_two)
    have h1 := tail_loss hq hr j hf (fun x => (hfg x).trans
      (late_height hg hm (by positivity) (hS2.trans hSj) (by
        have h2 := two_pow he j
        calc _ = (S * q ^ 6) * (2 ^ j * (r ^ j) ^ 8) := by ring
          _ = 1 := by rw [hS, h2, one_mul]) x)) hd (by
        have : 0 ≤ 1 / p := by have := hw.trans_le hp; positivity
        linarith)
    rw [tail, evolve_cons]
    simp only
    have hf' := hf.drop hd
    have h3 := ih (j + 1) (p := q ^ 7 * r ^ (10 * j)) (hf'.heat (by linarith : 0 ≤ S * 2 ^ j))
      (fun x => by
        have h4 := heat_mono (t := S * 2 ^ j) hf' (hg.heat (by linarith : 0 ≤ S * 2 ^ j - 1))
          (fun y => (drop_le_self hd hf.nonneg y).trans (hfg y)) x
        rw [heat_heat hg (by linarith) (by linarith)] at h4
        convert h4 using 2
        ring)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 (by omega)) (by positivity))
    rw [heat_mass hf'] at h3
    refine le_trans ?_ h3
    rw [sum_range_succ', add_zero]
    have e : ∑ i ∈ range n, r ^ (j + 1 + i) = ∑ i ∈ range n, r ^ (j + (i + 1)) :=
      sum_congr rfl fun i _ => by congr 1; omega
    rw [e]
    linarith

/-- Any price extends to all longer dyadic horizons. -/
lemma extend (hS : S * q ^ 6 = 1) (hS2 : 2 ≤ S) (hq : 0 < q) (hr : 0 < r)
    (he : r ^ 8 = 1 / 2) (h : IsPrice S L) (n : ℕ) :
    mass (answer L) - 598 * q ≤ (1 + 8 * q) * horizonMass (S * 2 ^ n) := by
  have hr1 : r ≤ 1 := by linarith [eighth_root he]
  have hS0 : 0 < S := by linarith
  have hq6 : q ^ 6 ≤ 1 / 2 := by nlinarith [pow_pos hq 6]
  have hq1 : q ≤ 1 := by
    by_contra! h
    linarith [one_le_pow₀ h.le (n := 6)]
  have hq7 : q ^ 7 ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hq1 (pow_pos hq 6).le
    linarith [pow_succ q 6]
  have hw : 0 < q ^ 7 := by positivity
  obtain ⟨t, b, M, N, ht, hb, hM, sM, bM, hN, sN, bN, hL⟩ := h.split one_pos (by linarith)
  have hM' := raise_steps hw.le hM
  have hN' := raise_steps hw.le hN
  rw [← raise_last] at hN'
  have hb' : 0 < b + q ^ 7 := by linarith
  -- the raised price up to time one
  set g := answer ((t, b + q ^ 7) :: raise (q ^ 7) M) with hgdef
  have hG : ∀ {c T : ℝ} {K : List (ℝ × ℝ)}, Steps (b + q ^ 7) K → Profile
      (answer ((t, b + q ^ 7) :: K)) := by
    intro c T K hK
    rw [answer]
    exact evolve_profile hK ((base_profile hb'.le zero_le_one).heat ht.le)
  have hg : Profile g := hG (c := 0) (T := 0) hM'
  have hgm : mass g ≤ 12 := by
    have h1 := normalize (T := 1) (c := 3 / 2) hb' ht hM' (by rw [raise_span]; exact sM) (by norm_num) (by
      rw [raise_budget]
      calc _ = t * b + budget M + q ^ 7 * (t + span M) := by ring
        _ ≤ _ := by rw [sM]; linarith)
    have h2 := h1.trans (horizonMass_le le_rfl)
    rw [div_le_iff₀ (by norm_num)] at h2
    linarith
  -- the raised price up to time `S`
  set f := answer ((t, b + q ^ 7) :: (raise (q ^ 7) M ++ raise (q ^ 7) N)) with hfdef
  have hMN : Steps (b + q ^ 7) (raise (q ^ 7) M ++ raise (q ^ 7) N) := steps_append.2 ⟨hM', hN'⟩
  have hf : Profile f := hG (c := 0) (T := 0) hMN
  have e1 : mass (answer L) ≤ mass f := by
    rw [hL]
    have h1 : IsPrice S ((t, b) :: (M ++ N)) := isPrice_cons ht hb (steps_append.2 ⟨hM, hN⟩)
      (by rw [span_append]; linarith) (by rw [budget_append]; linarith)
    refine mass_mono (answer_profile h1) hf fun x => ?_
    have h2 := raise_below (a := q ^ 7) (L := (t, b) :: (M ++ N)) hw.le
    have e : raise (q ^ 7) ((t, b) :: (M ++ N)) =
        (t, b + q ^ 7) :: (raise (q ^ 7) M ++ raise (q ^ 7) N) := by simp [raise]
    rw [e] at h2
    exact answer_below h2 h1 (q := b + q ^ 7) ((steps_cons _ _ _).2 ⟨ht, hb', le_rfl, hMN⟩) x
  have e2 : ∀ x, f x ≤ heat (S * 2 ^ 0 - 1) g x := by
    intro x
    rw [hfdef, answer_append, pow_zero, mul_one, ← sN, ← raise_span (a := q ^ 7)]
    exact evolve_le_heat hN' hg x
  have hlast : q ^ 7 * r ^ (10 * 0) ≤ last (b + q ^ 7) (raise (q ^ 7) M ++ raise (q ^ 7) N) := by
    rw [last_append, raise_last, raise_last, mul_zero, pow_zero, mul_one]
    linarith [hN.last_pos (hM.last_pos hb)]
  have e3 := tail_mass hS hS2 hq hr hr1 he hg hgm n 0 hf e2 hlast
  rw [hfdef, ← answer_append] at e3
  have e4 := normalize (T := S * 2 ^ n) (c := 1 + 8 * q) hb' ht
    (steps_append.2 ⟨hMN, (tail_steps hS0 hq hr hr1 n 0).weaken hlast⟩)
    (by
      rw [span_append, span_append, raise_span, raise_span, tail_span]
      simp only [zero_add, pow_zero]; linarith)
    (by positivity) (by
      rw [budget_append, budget_append, raise_budget, raise_budget, tail_budget hS he]
      have h1 := geometric_seven (r := r ^ 2) (by positivity) (by rw [← pow_mul]; exact he) n
      simp only [zero_add]
      have h2 := mul_le_mul_of_nonneg_left h1 hq.le
      have h3 : q ^ 7 * (t + span M + span N) = q := by
        rw [sM, sN]
        calc _ = (S * q ^ 6) * q := by ring
          _ = q := by rw [hS, one_mul]
      linarith)
  rw [div_le_iff₀ (by positivity)] at e4
  have e5 := mul_le_mul_of_nonneg_left (geometric_thirteen hr.le he n)
    (by positivity : 0 ≤ 46 * q)
  simp only [zero_add] at e3
  linarith

end

/-- **Horizon error.** -/
theorem horizon_error (hS : 2 ≤ S) :
    0 ≤ horizonMass S - limitMass ∧ horizonMass S - limitMass ≤ 664 * S ^ (-(1 / 6) : ℝ) := by
  have hS0 : 0 < S := by linarith
  refine ⟨sub_nonneg.2 (limitMass_le hS0), ?_⟩
  obtain ⟨r, hr, he⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 8 = 1 / 2 :=
    ⟨(1 / 2 : ℝ) ^ (1 / 8 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num⟩
  set q := S ^ (-(1 / 6) : ℝ) with hqdef
  have hq : 0 < q := by positivity
  have hSq : S * q ^ 6 = 1 := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hS0.ne']
  have h1 : Tendsto (fun n : ℕ => (1 + 8 * q) * horizonMass (S * 2 ^ n)) atTop
      (𝓝 ((1 + 8 * q) * limitMass)) :=
    (horizonMass_tendsto.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop
      hS0)).const_mul _
  have h2 : horizonMass S ≤ (1 + 8 * q) * limitMass + 598 * q := by
    refine csSup_le (masses_nonempty hS0) ?_
    rintro _ ⟨L, h, rfl⟩
    have := ge_of_tendsto h1 (Eventually.of_forall (extend hSq hS hq hr he h))
    linarith
  have h3 := mul_le_mul_of_nonneg_left limitMass_le_eight hq.le
  linarith

end Band
