import RoundBound
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The number of adaptive rounds. Fewer than `log* (n / w) - C` rounds leave rows near every
prescribed point. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Filter Topology
open scoped ENNReal

namespace Band

open Access Access.Exposure

/-- Lower bounds for the fractions of surviving rows. -/
def rest (C : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => exp (-C / rest C j)

lemma rest_pos (C : ℝ) (j : ℕ) : 0 < rest C j := by
  cases j with
  | zero => exact one_pos
  | succ j => exact exp_pos _

lemma rest_index {C : ℝ} (hC : 1 ≤ C) (j : ℕ) : (j : ℝ) + 1 ≤ 1 / rest C j := by
  induction j with
  | zero => simp [rest]
  | succ j ih =>
    have h := rest_pos C j
    have e : 1 / rest C (j + 1) = exp (C / rest C j) := by
      rw [rest, one_div, ← exp_neg, neg_div, neg_neg]
    rw [e]
    have h2 : 1 / rest C j ≤ C / rest C j := by gcongr
    push_cast
    linarith [add_one_le_exp (C / rest C j)]

/-- The survival fractions satisfy the recursion of one block. -/
lemma rest_step {B ρ C : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hC : C = 2 * B + 1 / ρ + 6) (j : ℕ) :
    rest C (j + 1) ≤ rest C j * (ρ / 2 ^ (j + 1) / 32) * exp (-(2 * B / rest C j)) := by
  have hC1 : 1 ≤ C := by rw [hC]; have : 0 < 1 / ρ := by positivity
                         linarith
  have h0 := rest_pos C j
  set t := 1 / rest C j with ht
  have ht1 : (j : ℝ) + 1 ≤ t := rest_index hC1 j
  have ht0 : 1 ≤ t := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have e1 : exp (-t) ≤ rest C j := by
    have h1 : t ≤ exp t := by linarith [add_one_le_exp t]
    rw [exp_neg, show rest C j = t⁻¹ by rw [ht, one_div, inv_inv]]
    exact inv_anti₀ (by linarith) h1
  have e2 : exp (-(1 / ρ * t)) ≤ ρ := by
    have h1 : 1 / ρ ≤ exp (1 / ρ * t) := by
      have h2 : 1 / ρ * 1 ≤ 1 / ρ * t := by gcongr
      linarith [add_one_le_exp (1 / ρ * t)]
    rw [exp_neg]
    calc _ ≤ (1 / ρ)⁻¹ := inv_anti₀ (by positivity) h1
      _ = ρ := by rw [one_div, inv_inv]
  have e3 : exp (-t) ≤ 1 / 2 ^ (j + 1) := by
    have h1 : (2 : ℝ) ^ (j + 1) ≤ exp t := by
      calc (2 : ℝ) ^ (j + 1) ≤ exp 1 ^ (j + 1) :=
            pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)]) _
        _ = exp (j + 1) := by rw [← exp_nat_mul]; push_cast; ring_nf
        _ ≤ _ := exp_le_exp.2 ht1
    rw [exp_neg, one_div]
    exact inv_anti₀ (by positivity) h1
  have e4 : exp (-(4 * t)) ≤ 1 / 32 := by
    have h1 : (32 : ℝ) ≤ exp (4 * t) := by
      calc (32 : ℝ) ≤ 2.7 ^ 4 := by norm_num
        _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
        _ = exp 4 := by rw [← exp_nat_mul]; norm_num
        _ ≤ _ := exp_le_exp.2 (by linarith)
    rw [exp_neg, one_div]
    exact inv_anti₀ (by positivity) h1
  have e : rest C (j + 1) = exp (-t) * (exp (-(1 / ρ * t)) * exp (-t) * exp (-(4 * t))) *
      exp (-(2 * B / rest C j)) := by
    have h1 : -C / rest C j = -(C * t) := by rw [ht]; ring
    have h2 : 2 * B / rest C j = 2 * B * t := by rw [ht]; ring
    rw [rest, h1, h2, ← exp_add, ← exp_add, ← exp_add, ← exp_add, hC]
    congr 1
    ring
  rw [e]
  calc _ ≤ rest C j * (ρ * (1 / 2 ^ (j + 1)) * (1 / 32)) * exp (-(2 * B / rest C j)) := by gcongr
    _ = _ := by ring

lemma tower_index (i : ℕ) : (i : ℝ) + 1 ≤ tower i := by
  induction i with
  | zero => simp [tower]
  | succ i ih => rw [tower]; push_cast; linarith [add_one_le_exp (tower i)]

/-- Polynomials in the logarithm are absorbed. -/
lemma absorb (a : ℝ) {b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ x ≥ exp T, a * T ^ 2 + √x ≤ b * x / T := by
  set δ := b / (a + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
  have h2 := (h1.eventually_lt_const (show (0 : ℝ) < δ / 8 by positivity))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 h2
  refine ⟨max 1 T₁, le_max_left _ _, fun T hT x hx => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have h3 : (T / 2) ^ 3 * exp (-(T / 2)) < δ / 8 := hT₁ T ((le_max_right _ _).trans hT)
  have hE := exp_pos (T / 2)
  have h4 : T ^ 3 ≤ δ * exp (T / 2) := by
    have h5 := mul_lt_mul_of_pos_right h3 hE
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h5
    nlinarith
  have hx0 : 0 < x := (exp_pos T).trans_le hx
  have h6 : exp (T / 2) ≤ √x := by
    refine le_sqrt_of_sq_le ?_
    rw [← exp_nat_mul]
    refine le_trans (le_of_eq ?_) hx
    congr 1; push_cast; ring
  have h7 : 1 ≤ √x := le_trans (one_le_exp (by linarith)) h6
  have h8 : √x ^ 2 = x := sq_sqrt hx0.le
  have h9 : T ^ 3 ≤ δ * √x := h4.trans (by gcongr)
  rw [le_div_iff₀ (by linarith)]
  have h10 : T ≤ T ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hT1) (sub_nonneg.2 hT1)]
  calc (a * T ^ 2 + √x) * T = a * T ^ 3 + √x * T := by ring
    _ ≤ a * (δ * √x) + √x * (δ * √x) := by
        gcongr
        exact h10.trans h9
    _ ≤ a * (δ * √x * √x) + √x * (δ * √x) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) h7
    _ = (a + 1) * δ * √x ^ 2 := by ring
    _ = b * x := by rw [h8, hδ]; field_simp

/-- The exponent of the failure probability once `n / w` is large. -/
lemma small_exponent {c κ p η T x a : ℝ} {n w r m N : ℕ} (hc0 : 0 < c) (hκ0 : 0 < κ) (p0 : 0 < p)
    (hη : η = c * p) (hη0 : 0 < η) (hT1 : 1 ≤ T) (hTm : (m : ℝ) + 1 ≤ T) (hpT : 1 / p ≤ T)
    (hnw : (n : ℝ) = x * w) (hw' : (1 : ℝ) ≤ w) (hx0 : 0 < x)
    (hNe : (N : ℝ) = (m + 1) * (2 * w + r)) (ha : a = 5 + ((r : ℝ) + 2) * (4 + 1 / c))
    (hmain : a * T ^ 2 + √x ≤ κ * c * x / T) :
    4 + T + N * (4 + 1 / η) - κ * η * n ≤ -√x := by
  set G := 4 + 1 / η with hG
  set Y := κ * η * n with hY
  have hη' : 0 < 1 / η := by positivity
  -- compare the exponents
  have hNle : (N : ℝ) ≤ (r + 2) * w * T := by
    have h3 : (2 * w + r : ℝ) ≤ (r + 2) * w := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    rw [hNe]
    calc ((m : ℝ) + 1) * (2 * w + r) ≤ T * ((r + 2) * w) := by gcongr
      _ = _ := by ring
  have hη2 : 1 / η ≤ 1 / c * T := by
    have h3 : 1 / η = 1 / c * (1 / p) := by rw [hη, one_div_mul_one_div]
    rw [h3]
    exact mul_le_mul_of_nonneg_left hpT (by positivity)
  have hGle : G ≤ (4 + 1 / c) * T := by
    rw [hG, add_mul]
    linarith
  have hYge : κ * c * x / T * w ≤ Y := by
    have h3 : 1 / T ≤ p := by
      rw [div_le_iff₀ (by linarith)]
      rwa [div_le_iff₀ p0, mul_comm] at hpT
    calc κ * c * x / T * w = κ * (c * (1 / T)) * (x * w) := by ring
      _ ≤ κ * (c * p) * (x * w) := by gcongr
      _ = Y := by rw [hY, hη, ← hnw]
  have h5 : 4 + T + N * G ≤ a * T ^ 2 * w := by
    have h6 : (N : ℝ) * G ≤ (r + 2) * w * T * ((4 + 1 / c) * T) := by gcongr
    have h7 : 4 + T ≤ 5 * T ^ 2 * w := by
      have : 4 + T ≤ 5 * T ^ 2 := by nlinarith
      nlinarith [sq_nonneg T]
    calc 4 + T + N * G ≤ 5 * T ^ 2 * w + (r + 2) * w * T * ((4 + 1 / c) * T) := by linarith
      _ = _ := by rw [ha]; ring
  have h8 := mul_le_mul_of_nonneg_right hmain (show (0 : ℝ) ≤ w by linarith)
  have h9 : √x ≤ √x * w := le_mul_of_one_le_right (sqrt_nonneg _) hw'
  linarith

/-- The explicit failure probability is small once `n / w` is large. -/
lemma small_total {A c κ p η T x a : ℝ} {n d w r m N : ℕ} (hA : 0 < A) (hc0 : 0 < c) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1 / (8 * A)) (hκ2 : κ ≤ 1 / 16) (hκ3 : κ ≤ rate (5 / 4)) (p0 : 0 < p)
    (hη : η = c * p) (hη0 : 0 < η) (hηp : η ≤ p) (hη1 : η ≤ 1) (hT1 : 1 ≤ T)
    (hTm : (m : ℝ) + 1 ≤ T) (hpT : 1 / p ≤ T) (hnd : (n : ℝ) ≤ A * d) (hnw : (n : ℝ) = x * w)
    (hw' : (1 : ℝ) ≤ w) (hx0 : 0 < x) (hNe : (N : ℝ) = (m + 1) * (2 * w + r))
    (ha : a = 5 + ((r : ℝ) + 2) * (4 + 1 / c)) (hmain : a * T ^ 2 + √x ≤ κ * c * x / T) :
    3 * 4 ^ N * exp (-(η / 8 * d)) + 33 ^ N * exp (-(n * rate (5 / 4))) +
      10 ^ N * exp (-(η / 16 * n)) + (1 + 2 / √η) ^ N * ((m + 1) * exp (-(n * p))) ≤
      exp (-√x) := by
  -- every exponent is at least `κ η n`
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set Y := κ * η * n with hY
  have y1 : Y ≤ η / 8 * d := by
    calc Y ≤ 1 / (8 * A) * η * (A * d) := by rw [hY]; gcongr
      _ = _ := by field_simp
  have y2 : Y ≤ n * rate (5 / 4) := by
    have : 0 ≤ rate (5 / 4) := hκ0.le.trans hκ3
    calc Y ≤ rate (5 / 4) * 1 * n := by rw [hY]; gcongr
      _ = _ := by ring
  have y3 : Y ≤ η / 16 * n := by
    calc Y ≤ 1 / 16 * η * n := by rw [hY]; gcongr
      _ = _ := by ring
  have y4 : Y ≤ n * p := by
    calc Y ≤ 1 * p * n := by rw [hY]; gcongr; linarith
      _ = _ := by ring
  -- every base is at most `exp (4 + 1 / η)`
  set G := 4 + 1 / η with hG
  have hη' : 0 < 1 / η := by positivity
  have g0 : (33 : ℝ) ≤ exp G := by
    calc (33 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 4 := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have g1 : 1 + 2 / √η ≤ exp G := by
    have h3 : 0 < √η := sqrt_pos.2 hη0
    have h4 : 2 / √η ≤ 1 + 1 / η := by
      have h5 : 1 / η = (1 / √η) ^ 2 := by rw [div_pow, sq_sqrt hη0.le, one_pow]
      rw [h5, show 2 / √η = 2 * (1 / √η) by ring]
      nlinarith [sq_nonneg (1 / √η - 1)]
    linarith [add_one_le_exp G]
  have g2 : (1 : ℝ) ≤ 1 + 2 / √η := by
    have : 0 ≤ 2 / √η := by positivity
    linarith
  have hsum : 3 * 4 ^ N * exp (-(η / 8 * d)) + 33 ^ N * exp (-(n * rate (5 / 4))) +
      10 ^ N * exp (-(η / 16 * n)) + (1 + 2 / √η) ^ N * ((m + 1) * exp (-(n * p))) ≤
      (5 + (m + 1)) * (exp G ^ N * exp (-Y)) := by
    have t1 : 3 * (4 : ℝ) ^ N * exp (-(η / 8 * d)) ≤ 3 * exp G ^ N * exp (-Y) := by
      gcongr; linarith
    have t2 : (33 : ℝ) ^ N * exp (-(n * rate (5 / 4))) ≤ exp G ^ N * exp (-Y) := by gcongr
    have t3 : (10 : ℝ) ^ N * exp (-(η / 16 * n)) ≤ exp G ^ N * exp (-Y) := by gcongr; linarith
    have t4 : (1 + 2 / √η) ^ N * ((m + 1) * exp (-(n * p))) ≤
        exp G ^ N * ((m + 1) * exp (-Y)) := by gcongr
    linarith
  refine hsum.trans ?_
  have hpre : (5 : ℝ) + (m + 1) ≤ exp (4 + T) := by linarith [add_one_le_exp (4 + T)]
  calc (5 + ((m : ℝ) + 1)) * (exp G ^ N * exp (-Y)) ≤ exp (4 + T) * (exp G ^ N * exp (-Y)) := by
        gcongr
    _ = exp (4 + T + N * G - Y) := by
        rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; ring
    _ ≤ _ := exp_le_exp.2 ?_
  exact small_exponent hc0 hκ0 p0 hη hη0 hT1 hTm hpT hnw hw' hx0 hNe ha hmain

/-- **Rounds, finite form.** If `m` is at most `log* (n / w)` minus a constant, then after `m`
rounds of width `w` each column of the fitted array has an entry near `z`, except with
probability at most `exp (-√(n / w))`. The constant depends on the aspect ratio, `r`, `z` and
the distance. -/
theorem rounds_bound (r : ℕ) {A D z ρ : ℝ} (hA : 0 < A) (hD : 0 < D) (hρ : 0 < ρ) :
    ∃ k : ℕ, ∀ n d w m : ℕ, (n : ℝ) ≤ A * d → (d : ℝ) ≤ D * n → tower (m + k) ≤ n / w →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (P : Procedure Ω n d w r) (l : Fin r),
        (μ.prod (gmat (Fin n) (Fin d))) {x | ∀ i, ρ ≤ |(x.2 * P.output m x.1 x.2) i l - z|} ≤
          ENNReal.ofReal (exp (-√(n / w))) := by
  -- a smaller tolerance
  set ρ' := min (ρ / 4) 1 with hρ'
  have r0 : 0 < ρ' := by positivity
  have r1 : ρ' ≤ 1 := min_le_right _ _
  have r2 : 3 * ρ' < ρ := by have := min_le_left (ρ / 4) 1; linarith
  -- constants
  set B := 2 * D + 2 * z ^ 2 with hB
  set C := 2 * B + 1 / ρ' + 6 with hC
  have hB0 : 0 ≤ B := by positivity
  have hC1 : 1 ≤ C := by have : 0 < 1 / ρ' := by positivity
                         linarith
  set c := ρ' ^ 2 / (10 + 8 * D + 4 * z ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 4 := by
    rw [hc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg z]
  set κ := min (min (1 / (8 * A)) (1 / 16)) (rate (5 / 4)) with hκ
  have hrate : 0 < rate (5 / 4) := rate_pos (by norm_num) (by norm_num)
  have hκ0 : 0 < κ := by positivity
  set a := 5 + ((r : ℝ) + 2) * (4 + 1 / c) with ha
  obtain ⟨T₀, hT0, habs⟩ := absorb a (show 0 ≤ a by positivity) (show 0 < κ * c by positivity)
  set k := max ⌈T₀⌉₊ ⌈4 * C⌉₊ with hk
  have hk1 : T₀ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hk2 : 4 * C ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨k + 2, fun n d w m hnd hdn hx Ω _ μ _ P l => ?_⟩
  set T := tower (k + (m + 1)) with hT
  set x := (n : ℝ) / w with hxdef
  have hTx : exp T ≤ x := by
    have : tower (m + (k + 2)) = exp T := by rw [show m + (k + 2) = k + (m + 1) + 1 by ring, tower]
    rwa [← this]
  have hTk : (k : ℝ) + 1 ≤ T := (tower_index k).trans (tower_mono (Nat.le_add_right _ _))
  have hTm : (m : ℝ) + 1 ≤ T := by
    have h1 := tower_index (m + 1)
    push_cast at h1
    linarith [tower_mono (Nat.le_add_left (m + 1) k)]
  have hT1 : 1 ≤ T := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hx0 : 0 < x := (exp_pos T).trans_le hTx
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [hxdef, h] at hx0; simp at hx0
    · exact h
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hnw : (n : ℝ) = x * w := by rw [hxdef]; field_simp
  have hn' : (0 : ℝ) < n := by rw [hnw]; positivity
  have hn : 0 < n := by exact_mod_cast hn'
  -- the last survival fraction
  obtain ⟨p0, p1⟩ := survival_tower hC1 (hk2.trans ((by linarith [tower_index k]) :
    (k : ℝ) ≤ tower k)) (rest C) rfl (fun j => rfl) (m + 1)
  set p := rest C (m + 1) with hp
  have hpT : 1 / p ≤ T := by
    refine le_trans ?_ p1
    gcongr; linarith
  have hp1 : p ≤ 1 := by
    have h1 := rest_index hC1 (m + 1)
    have h2 : 1 ≤ 1 / p := by push_cast at h1; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rwa [le_div_iff₀ p0, one_mul] at h2
  set η := c * p with hη
  have hη0 : 0 < η := by positivity
  have hηc : η ≤ c := mul_le_of_le_one_right hc0.le hp1
  have hηp : η ≤ p := mul_le_of_le_one_left p0.le (by linarith)
  have hη1 : √η ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (hηc.trans hc1)
  have hcρ : (10 + 8 * D + 4 * z ^ 2) * c = ρ' ^ 2 := by rw [hc]; field_simp
  have h1 : (10 + 8 * D) * η ≤ p * ρ' ^ 2 := by
    rw [← hcρ, hη]
    have : 0 ≤ 4 * z ^ 2 * c * p := by positivity
    linarith
  have h2 : 2 * |z| * √η ≤ ρ' := by
    refine abs_le_of_sq_le_sq' ?_ r0.le |>.2
    rw [mul_pow, mul_pow, sq_abs, sq_sqrt hη0.le, ← hcρ]
    have : 0 ≤ (10 + 8 * D) * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hηc (show 0 ≤ 4 * z ^ 2 by positivity)]
  have hms : MeasurableSet {x : Ω × Matrix (Fin n) (Fin d) ℝ |
      ∀ i, ρ ≤ |(x.2 * P.output m x.1 x.2) i l - z|} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_
    exact ((measurable_entry (measurable_mmul measurable_snd
      (P.measurable_output m measurable_fst measurable_snd)) i l).sub_const z).abs
  rw [Measure.prod_apply hms]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (exp (-√x))) fun ω => ?_).trans (by simp)
  refine (measure_mono fun X (hX : ∀ i, ρ ≤ |(X * P.output m ω X) i l - z|) i => r2.trans_le (hX i)).trans
    ((avoid_prob P m ω l hD hdn hn r0 r1 hη0 hη1 (rest C) rfl (rest_pos C)
      (fun j => rest_step hB0 r0 hC j) h1 h2).trans (ENNReal.ofReal_le_ofReal ?_))
  exact small_total hA hc0 hκ0 ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) p0 rfl hη0 hηp (by linarith)
    hT1 hTm hpT hnd hnw hw' hx0 (by simp [Procedure.total, Procedure.width]) rfl
    (habs T (by linarith) x hTx)

end Band
