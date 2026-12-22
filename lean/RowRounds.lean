import Growth
import Start
import Dims

/-! Rounds, upper bound: every law in the region, boundary included, is fitted in every row after `log* (n / w) + C`
rounds of width `w`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix Real
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- What the finished frame satisfies: its rows are within `a` of targets chosen from rows `U` whose
law is near `ν`. -/
def Fits {n r : ℕ} (ν : Measure (Fin r → ℝ)) (T : Mat n r → Mat n r) (ε a : ℝ) (Y : Mat n r) :
    Prop := ∃ U, W2 (rowLaw U) ν < ENNReal.ofReal ε ∧ ∀ i j, |Y i j - T U i j| ≤ a

/-- The targets of the first procedure come from rows `U` with a law near `ν`. -/
def Chosen {n r : ℕ} (ν : Measure (Fin r → ℝ)) (T : Mat n r → Mat n r) (ε : ℝ) (Y : Mat n r) :
    Prop := ∃ U, W2 (rowLaw U) ν < ENNReal.ofReal ε ∧ Y = T U

section finite
variable {n d d₀ r w : ℕ}

lemma fits_of {t e a M ε : ℝ} {k : ℕ} {ν : Measure (Fin r → ℝ)} {T : Mat n r → Mat n r}
    {x : State n d r} (h : Begun t e M (Chosen ν T ε) x) (ht : 0 ≤ t) (hta : t ≤ a / 2)
    (he : e = (tower k)⁻¹) (hend : √n ≤ a / 2 * tower k) : Fits ν T ε a x.2.1 := by
  obtain ⟨⟨U, hU, hY⟩, hn⟩ := h
  have hT0 := tower_pos k
  refine ⟨U, hU, fun i j => ?_⟩
  have h1 := near_rows (η := a / 2) hn ht (by linarith) (by
    have h2 : √n * e ≤ a / 2 := by
      rw [he, ← div_eq_mul_inv, div_le_iff₀ hT0]; exact hend
    calc (n : ℝ) * e ^ 2 = (√n * e) ^ 2 := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (by rw [he]; positivity)) h2 2) i j
  rw [← hY]
  linarith

/-- The two phases with all sizes chosen, for one matrix. -/
theorem fit_rounds (h : d₀ ≤ d) {F : Mat n d₀ → State n d₀ r} {m : ℕ} (hFl : Learn r m F)
    (hFr : ∀ X, Frame (F X).1 ∧ (F X).2.1 = X * (F X).1) {T : Mat n r → Mat n r}
    {ν : Measure (Fin r → ℝ)} {ε : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hrw : r ≤ w) {D J J' k : ℕ} (hD : d₀ + D + w ≤ d) (hJ : 8 * r * 2 ^ J ≤ D)
    (hJ' : 8 * r * 2 ^ J' ≤ w) {t₀ τ M L B L' B' : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ)
    (hτ1 : t₀ + τ + τ ≤ 1) (hM : 1 ≤ M)
    (hL : 0 < L) (hLn : 16 * n * r ≤ L * (ratio * D)) (hB1 : 5 ≤ B) (hB2 : 3 * M * L ≤ B)
    (hB3 : 768 * L ≤ B * τ ^ 2) (hk : 20 ≤ k) (hkB : B ^ 2 ≤ tower k)
    (hL' : 0 < L') (hLn' : 16 * n * r ≤ L' * (ratio * w)) (hB1' : 5 ≤ B')
    (hB2' : 3 * M * L' ≤ B') (hB3' : 768 * L' ≤ B' * τ ^ 2) (hkB' : B' ^ 2 ≤ tower (k + J))
    {a : ℝ} (hτa : t₀ + τ + τ ≤ a / 2) (hend : √n ≤ a / 2 * tower (k + J + J')) :
    ∃ P' : Procedure Unit n d w r,
      gmat (Fin n) (Fin d) {X | ¬ Fits ν T ε a (X * P'.output (m + 1 + J + 1) () X)} ≤
        4 * gmat (Fin n) (Fin d₀) {X | ¬ Begun t₀ (err k 0) M (Chosen ν T ε) (F X)} +
          2 * loss n r D k J τ L + loss n r w (k + J) J' τ L' := by
  obtain ⟨G, hG, hfr, hp⟩ := two_phases h (good := Chosen ν T ε) hFl hFr hd hr hrw hD hJ ht₀ hτ
    hτ1 hL hM hLn hB1 hB2 hB3 (fun j _ => tower_steps hk hkB j) hJ' hL' hLn' hB1' hB2' hB3'
    fun j _ => tower_steps (by omega) hkB' j
  obtain ⟨P', hP'⟩ := (hG.map measurable_fst).procedure fun X => (hfr X).1
  refine ⟨P', (measure_mono fun X hX => ?_).trans hp⟩
  intro h2
  refine hX ?_
  rw [hP' X, ← (hfr X).2]
  exact fits_of h2 (by linarith) hτa rfl hend

/-- The first phase alone, which is enough when the requests are narrow. -/
theorem fit_short (h : d₀ ≤ d) {F : Mat n d₀ → State n d₀ r} {m : ℕ} (hFl : Learn r m F)
    (hFr : ∀ X, Frame (F X).1 ∧ (F X).2.1 = X * (F X).1) {T : Mat n r → Mat n r}
    {ν : Measure (Fin r → ℝ)} {ε : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hrw : r ≤ w) {D J k : ℕ} (hD : d₀ + D ≤ d) (hJ : 8 * r * 2 ^ J ≤ D)
    {t₀ τ M L B : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (hτ1 : t₀ + τ ≤ 1) (hM : 1 ≤ M)
    (hL : 0 < L) (hLn : 16 * n * r ≤ L * (ratio * D)) (hB1 : 5 ≤ B) (hB2 : 3 * M * L ≤ B)
    (hB3 : 768 * L ≤ B * τ ^ 2) (hk : 20 ≤ k) (hkB : B ^ 2 ≤ tower k)
    {a : ℝ} (hτa : t₀ + τ ≤ a / 2) (hend : √n ≤ a / 2 * tower (k + J)) :
    ∃ P' : Procedure Unit n d w r,
      gmat (Fin n) (Fin d) {X | ¬ Fits ν T ε a (X * P'.output (m + 1 + J + 1) () X)} ≤
        2 * gmat (Fin n) (Fin d₀) {X | ¬ Begun t₀ (err k 0) M (Chosen ν T ε) (F X)} +
          loss n r D k J τ L := by
  obtain ⟨G, S, hG, -, -, hfr, hp⟩ := one_phase h (good := Chosen ν T ε) hFl hFr hd hr hrw hD hJ
    ht₀ hτ hτ1 hL hM hLn hB1 hB2 hB3 (fun j _ => tower_steps hk hkB j)
  obtain ⟨P', hP'⟩ := ((hG.mono (Nat.le_succ _)).map measurable_fst).procedure
    fun X => (hfr X).1
  refine ⟨P', (measure_mono fun X hX => ?_).trans hp⟩
  intro h2
  refine hX ?_
  rw [hP' X, ← (hfr X).2.1]
  exact fits_of h2 (by linarith) hτa rfl hend

end finite

lemma four_small {η : ℝ} (hη : 0 < η) {a b c : ℝ≥0∞} (h1 : a ≤ ENNReal.ofReal (η / 16))
    (h2 : b ≤ ENNReal.ofReal (η / 8)) (h3 : c ≤ ENNReal.ofReal (η / 4)) :
    4 * a + 2 * b + c ≤ ENNReal.ofReal η := by
  have e : ENNReal.ofReal η = 4 * ENNReal.ofReal (η / 16) + 2 * ENNReal.ofReal (η / 8) +
      ENNReal.ofReal (η / 2) := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by
      norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [e]
  gcongr
  exact h3.trans (ENNReal.ofReal_le_ofReal (by linarith))

lemma real_small {r : ℕ} (hr : 0 < r) {η x : ℝ} (hx : x ≤ η / r) :
    (r : ℝ≥0∞) * ENNReal.ofReal x ≤ ENNReal.ofReal η := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hr'.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc r * x ≤ r * (η / r) := by gcongr
    _ = η := by field_simp

/-- A procedure which ignores its data. -/
def still (n w : ℕ) {d r : ℕ} (hr : r ≤ d) : Procedure Unit n d w r where
  forward _ _ := 0
  backward _ _ := 0
  frame _ := Plan.spare d r
  forward_meas _ := measurable_const
  backward_meas _ := measurable_const
  frame_meas := measurable_const
  orth _ := Plan.spare_orth hr

lemma growing_fail {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, f k ≤ ENNReal.ofReal η :=
  (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).mono fun _ h => h.le

lemma top_exp (x : ℝ) (b : ℕ) : exp x ≤ tower (b + (logStar x + 2)) := by
  calc exp x ≤ exp (tower (logStar x)) := exp_le_exp.2 (le_tower_logStar x)
    _ = tower (logStar x + 1) := rfl
    _ ≤ _ := tower_mono (by omega)

/-- The tower above the first phase dominates every power of `x`. -/
lemma tower_top {K η : ℝ} (hη : 0 < η) : ∀ᶠ x : ℝ in atTop, ∀ b : ℕ,
    (K * x) ^ 2 ≤ tower (b + (logStar x + 2)) ∧ exp (-tower (b + (logStar x + 2))) ≤ η := by
  have h1 : Tendsto (fun x : ℝ => (K ^ 2) * (x ^ 2 * exp (-x))) atTop (𝓝 (K ^ 2 * 0)) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul _
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds one_pos),
    tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds hη)] with x hx1 hx2 b
  have h2 := top_exp x b
  constructor
  · refine le_trans ?_ h2
    have h3 : K ^ 2 * x ^ 2 * exp (-x) ≤ 1 := by rw [mul_assoc]; exact hx1
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos x), one_mul] at h3
    rw [mul_pow]; exact h3
  · refine le_trans (exp_le_exp.2 ?_) hx2
    linarith [add_one_le_exp x]

lemma sqrt_exp {c : ℝ} (hc : 0 < c) : ∀ᶠ y : ℝ in atTop, √y ≤ c * exp √y := by
  have h1 : Tendsto (fun y : ℝ => √y ^ 1 * exp (-√y)) atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_sqrt_atTop
  filter_upwards [h1.eventually (ge_mem_nhds hc)] with y hy
  rwa [pow_one, exp_neg, mul_inv_le_iff₀ (exp_pos _)] at hy

/-- The threshold for the towers in a phase. -/
def cap (M τ L : ℝ) : ℝ := 5 + 3 * M * L + 768 * L / τ ^ 2

lemma cap_spec {M τ L : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (hL : 0 < L) :
    5 ≤ cap M τ L ∧ 3 * M * L ≤ cap M τ L ∧ 768 * L ≤ cap M τ L * τ ^ 2 := by
  have h1 : 0 ≤ 3 * M * L := by positivity
  have h2 : 0 ≤ 768 * L / τ ^ 2 := by positivity
  unfold cap
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← div_le_iff₀ (by positivity)]
  linarith

lemma cap_scale {M τ L x : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (hL : 0 < L) (hx : 1 ≤ x) :
    5 ≤ cap M τ L * x ∧ 3 * M * (L * x) ≤ cap M τ L * x ∧
      768 * (L * x) ≤ cap M τ L * x * τ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := cap_spec hM hτ hL
  refine ⟨by nlinarith, ?_, ?_⟩
  · calc 3 * M * (L * x) = 3 * M * L * x := by ring
      _ ≤ _ := by gcongr
  · calc 768 * (L * x) = 768 * L * x := by ring
      _ ≤ cap M τ L * τ ^ 2 * x := by gcongr
      _ = _ := by ring

/-- Blocks with room for the corrections. -/
lemma room {A c Z q η : ℝ} {r Λ j E : ℕ} (hr : 0 < r) (hA : 0 < A) (hA1 : 1 / A = η / 24 / r)
    (hZ : Z = 2 ^ (Λ + 2)) (h : (2 * A * r + 8 * r) * Z ^ 2 ≤ c * q) (hj : j ≤ Λ + 2)
    (hE : c * q ≤ E) :
    8 * r * 2 ^ j ≤ E ∧ j * exp (-(E / (r * 2 ^ (j + 1)))) ≤ η / 24 / r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have e1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have e2 : (2 : ℝ) ^ j ≤ Z := by rw [hZ]; exact pow_le_pow_right₀ (by norm_num) hj
  have e3 : ((2 : ℝ) ^ j) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
  have e4 : (2 * A * r + 8 * r) * (2 ^ j) ^ 2 ≤ E :=
    (mul_le_mul_of_nonneg_left e3 (by positivity)).trans (h.trans hE)
  have e5 : (2 : ℝ) ^ j ≤ (2 ^ j) ^ 2 := by nlinarith
  have e6 : 0 ≤ 2 * A * r * ((2 : ℝ) ^ j) ^ 2 := by positivity
  have e7 : 0 ≤ 8 * r * ((2 : ℝ) ^ j) ^ 2 := by positivity
  have e8 : 8 * r * (2 : ℝ) ^ j ≤ 8 * r * (2 ^ j) ^ 2 := by gcongr
  refine ⟨?_, hA1 ▸ block_small hr hA (by linarith)⟩
  have : (8 : ℝ) * r * 2 ^ j ≤ E := by linarith
  exact_mod_cast this

/-- The loss of a phase is small when its three parts are. -/
lemma loss_small {n r D k J J₀ : ℕ} (hn : 0 < n) (hr : 0 < r) (hJ : 8 * r * 2 ^ J ≤ D)
    {τ L M B η : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hM : 1 ≤ M) (hB1 : 5 ≤ B) (hB2 : 3 * M * L ≤ B)
    (hB3 : 768 * L ≤ B * τ ^ 2) (hk : 20 ≤ k) (hkB : B ^ 2 ≤ tower k)
    (h1 : J * exp (-(D / (r * 2 ^ (J + 1)))) ≤ η / 24 / r) (h2 : fade n k J₀ ≤ η / 24 / r)
    (h3 : 136 * exp (-tower (k + J₀)) ≤ η / 24 / r) :
    loss n r D k J τ L ≤ ENNReal.ofReal (η / 8) := by
  refine (loss_le hn hr hJ hτ hL hM hB1 hB2 hB3
    (fun j _ => tower_steps hk hkB j) J₀).trans (real_small hr ?_)
  calc _ ≤ η / 24 / r + η / 24 / r + η / 24 / r := by gcongr
    _ = _ := by ring

/-- The bound for one matrix, when the number of points is large. -/
theorem one_size {n d d₀ w r D : ℕ} {F : Mat n d₀ → State n d₀ r} {m : ℕ} (hFl : Learn r m F)
    (hFr : ∀ X, Frame (F X).1 ∧ (F X).2.1 = X * (F X).1) {T : Mat n r → Mat n r} {ν : Measure (Fin r → ℝ)} {ε : ℝ} (hd : 0 < d)
    (hn : 0 < n) (hr : 0 < r) (hrw : r ≤ w) (hD1 : d₀ + D + w ≤ d) {t₀ τ M c a η A : ℝ}
    (ht₀ : 0 ≤ t₀) (hτ0 : 0 < τ) (hτ1 : t₀ + τ + τ ≤ 1) (hM : 1 ≤ M) (hc₁0 : 0 < c) (hD2 : c * n ≤ D) {b J₀ : ℕ} (hb20 : 20 ≤ b)
    (hbB : cap M τ (16 * r / (ratio * c)) ^ 2 ≤ tower b) (hτa : t₀ + τ + τ ≤ a / 2) (hη : 0 < η)
    (hA0 : 0 < A) (hA1 : 1 / A = η / 24 / r)
    (h1 : gmat (Fin n) (Fin d₀) {X | ¬ Begun t₀ (err b 0) M (Chosen ν T ε) (F X)} ≤
      ENNReal.ofReal (η / 16))
    (h2 : fade n b J₀ ≤ η / 24 / r) (hJ₀ : 136 * exp (-tower (b + J₀)) ≤ η / 24 / r)
    (hn1 : (1 : ℝ) ≤ n) (hx1 : (1 : ℝ) ≤ n / w)
    (h3 : (2 * A * r + 8 * r) / min c 1 * (2 ^ (logStar n + 2)) ^ 2 ≤ √n)
    (h4 : ∀ b : ℕ, (cap M τ (16 * r / ratio) * (n / w)) ^ 2 ≤ tower (b + (logStar (n / w) + 2)) ∧
      exp (-tower (b + (logStar (n / w) + 2))) ≤ η / 24 / r / 136)
    (h5 : √(n : ℝ) ≤ a / 2 * exp √n) :
    ∃ P' : Procedure Unit n d w r, gmat (Fin n) (Fin d) {X | ¬ Fits ν T ε a
      (X * P'.output (logStar (n / w) + (m + 4)) () X)} ≤ ENNReal.ofReal η := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hr.trans_le hrw
  have hw' : (0 : ℝ) < w := by linarith
  have hρ := ratio_pos
  set x : ℝ := n / w with hxdef
  set J := logStar x + 2 with hJ
  have hsq : √(n : ℝ) * √n = n := mul_self_sqrt hn'.le
  have hs1 : 1 ≤ √(n : ℝ) := by rw [← sqrt_one]; exact sqrt_le_sqrt hn1
  have hsn : √(n : ℝ) ≤ n := by nlinarith
  have hxn : logStar x ≤ logStar n := logStar_mono (div_le_self hn'.le hw1)
  have hmin : 0 < min c 1 := lt_min hc₁0 one_pos
  have hroom : (2 * A * r + 8 * r) * (2 ^ (logStar n + 2)) ^ 2 ≤ min c 1 * √n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hmin] at h3
    linarith
  obtain ⟨hJD, hJl⟩ := room (j := J) (E := D) hr hA0 hA1 rfl hroom (by omega) (by
    calc min c 1 * √n ≤ c * n := mul_le_mul (min_le_left _ _) hsn (sqrt_nonneg _) hc₁0.le
      _ ≤ _ := hD2)
  have hL0 : 0 < 16 * r / (ratio * c) := by positivity
  obtain ⟨hB1, hB2, hB3⟩ := cap_spec hM hτ0 hL0
  have hLn : 16 * (n : ℝ) * r ≤ 16 * r / (ratio * c) * (ratio * D) := by
    calc 16 * (n : ℝ) * r = 16 * r / (ratio * c) * (ratio * (c * n)) := by field_simp
      _ ≤ _ := by gcongr
  have hloss := loss_small hn hr hJD hτ0 hL0 hM hB1 hB2 hB3 hb20 hbB hJl h2 hJ₀
  have ek : m + 1 + J + 1 = logStar x + (m + 4) := by omega
  rcases le_or_gt √(n : ℝ) w with hc | hc
  · set J' := logStar (n : ℝ) + 1 with hJ'
    obtain ⟨hJw, hJl'⟩ := room (j := J') (E := w) hr hA0 hA1 rfl hroom (by omega) (by
      calc min c 1 * √n ≤ 1 * √n :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sqrt_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hc)
    have hl0 : 0 < 16 * r / ratio := by positivity
    have hlx : 0 < 16 * r / ratio * x := mul_pos hl0 (by linarith)
    obtain ⟨q1, q2, q3⟩ := cap_scale hM hτ0 hl0 hx1
    have q4 : 16 * (n : ℝ) * r ≤ 16 * r / ratio * x * (ratio * w) := by
      rw [hxdef]; field_simp; exact le_rfl
    have hloss' := loss_small (J₀ := 0) hn hr hJw hτ0 hlx hM q1 q2 q3 (by omega) (h4 b).1 hJl'
      (by simp only [fade, Finset.range_zero, Finset.sum_empty]; positivity) (by
        have := (h4 b).2
        rw [le_div_iff₀ (by norm_num)] at this
        rw [add_zero]; linarith)
    have hend : √(n : ℝ) ≤ a / 2 * tower (b + J + J') := h5.trans (by
      have : exp √(n : ℝ) ≤ tower (b + J + J') := by
        calc exp √(n : ℝ) ≤ exp (tower (logStar n)) :=
              exp_le_exp.2 (hsn.trans (le_tower_logStar _))
          _ = tower (logStar (n : ℝ) + 1) := rfl
          _ ≤ _ := tower_mono (by omega)
      have ha : 0 ≤ a / 2 := by linarith
      gcongr)
    obtain ⟨P', hP'⟩ := fit_rounds (n := n) (d := d) (d₀ := d₀) (w := w) (by omega) hFl
      hFr (T := T) (ν := ν) (ε := ε) hd hr hrw hD1 hJD hJw ht₀ hτ0 hτ1 hM hL0 hLn hB1 hB2 hB3 hb20 hbB
      hlx q4 q1 q2 q3 (h4 b).1 hτa hend
    rw [ek] at hP'
    exact ⟨P', hP'.trans (four_small hη h1 hloss
      (hloss'.trans (ENNReal.ofReal_le_ofReal (by linarith))))⟩
  · have hend : √(n : ℝ) ≤ a / 2 * tower (b + J) := h5.trans (by
      have : exp √(n : ℝ) ≤ tower (b + J) := by
        refine le_trans (exp_le_exp.2 ?_) (top_exp x b)
        rw [hxdef, le_div_iff₀ hw']
        calc √(n : ℝ) * w ≤ √n * √n := by gcongr
          _ = n := hsq
      have ha : 0 ≤ a / 2 := by linarith
      gcongr)
    obtain ⟨P', hP'⟩ := fit_short (n := n) (d := d) (d₀ := d₀) (w := w) (by omega) hFl
      hFr (T := T) (ν := ν) (ε := ε) hd hr hrw (by omega) hJD ht₀ hτ0 (by linarith) hM hL0 hLn hB1 hB2
      hB3 hb20 hbB (a := a) (by linarith) hend
    rw [ek] at hP'
    refine ⟨P', hP'.trans (le_trans ?_ (four_small hη h1 hloss
      (zero_le (a := ENNReal.ofReal (η / 4)))))⟩
    rw [add_zero]
    refine add_le_add ?_ ?_
    · gcongr; norm_num
    · exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- **Rounds, upper bound for all rows.** For a law in the region at `u` and targets close
to the rows, some procedures of width `w = o(n)` and `log* (n / w) + C` rounds bring every
row within `a` of its target, with probability tending to one. -/
theorem rows_rounds {r : ℕ} (hr : 0 < r) {u : ℝ} (hu' : 0 < u) {n d w : ℕ → ℕ}
    (h : Growing n d u) (hrd : ∀ k, r ≤ d k) (hrw : ∀ k, r ≤ w k)
    (hw : Tendsto (fun k => (w k / n k : ℝ)) atTop (𝓝 0)) {ν : Measure (Fin r → ℝ)}
    (hν : ν ∈ region r u) {T : ∀ k, Mat (n k) r → Mat (n k) r} (hT : ∀ k, Measurable (T k))
    (hclose : ∀ δ > 0, ∃ ε > 0, ∀ᶠ k in atTop, ∀ M : Mat (n k) r,
      W2 (rowLaw M) ν < ENNReal.ofReal ε → ‖M - T k M‖ ≤ δ * √(n k))
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (C : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) (w k) r),
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Fits ν (T k) ε a
        (X * (P k).output (logStar (n k / w k) + C) () X)}) atTop (𝓝 0) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- the tolerances
  set τ := min (a / 8) (1 / 4) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ1 : τ + τ + τ ≤ 1 := by linarith [min_le_right (a / 8) (1 / 4 : ℝ)]
  have hτa : τ + τ + τ ≤ a / 2 := by linarith [min_le_left (a / 8) (1 / 4 : ℝ)]
  obtain ⟨M, u₀, hM, hu₀, hu, hstart⟩ := start_any hu' hν hT hclose hτ0 hε
  -- the share of the columns which is kept for the first phase
  set β := 1 - (u₀ / u) ^ 2 with hβ
  have hq1 : (u₀ / u) ^ 2 < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one hu').2 hu) (by norm_num)
  have hβ0 : 0 < β := by linarith
  have hβu : (1 - β) * u ^ 2 = u₀ ^ 2 := by rw [hβ]; field_simp; ring
  obtain ⟨hgrow, hdims⟩ := split_dims (r := r) hu₀ hu' hβ0 hβu h hw
  set D : ℕ → ℕ := fun k => ⌊β * d k⌋₊ with hDdef
  set d₀ : ℕ → ℕ := fun k => max r (d k - D k - w k) with hd₀
  have hn := growing_points h hu'
  have hn0 : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast h.pos k
  have hw0 : ∀ k, (0 : ℝ) < w k := fun k => by exact_mod_cast hr.trans_le (hrw k)
  have hx : Tendsto (fun k => (n k / w k : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun k => (w k / n k : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hw, Eventually.of_forall fun k => div_pos (hw0 k) (hn0 k)⟩
    exact h1.inv_tendsto_nhdsGT_zero.congr fun k => by simp
  -- the constants
  have hρ := ratio_pos
  set c₁ := β * u ^ 2 / 2 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set L := 16 * r / (ratio * c₁) with hLdef
  have hL0 : 0 < L := by positivity
  set B := cap M τ L with hB
  obtain ⟨hB1, hB2, hB3⟩ := cap_spec hM hτ0 hL0
  obtain ⟨b, hb20, hbB⟩ : ∃ b : ℕ, 20 ≤ b ∧ B ^ 2 ≤ tower b := by
    obtain ⟨b, hb⟩ := exists_nat_ge (B ^ 2)
    exact ⟨max 20 b, le_max_left _ _, hb.trans (((by linarith [tower_index b] :
      (b : ℝ) ≤ tower b)).trans (tower_mono (le_max_right _ _)))⟩
  obtain ⟨m, F, hFl, hFr, hP₀⟩ := hstart d₀ hgrow (fun k => le_max_left _ _) (err b 0)
    (inv_pos.2 (tower_pos _))
  -- the constants of the second phase, in units of `n / w`
  set l := 16 * r / ratio with hl
  have hl0 : 0 < l := by positivity
  set B₂ := cap M τ l with hB₂
  refine ⟨m + 4, ?_⟩
  refine choose_sequence (A := fun k => Procedure Unit (n k) (d k) (w k) r)
    (f := fun k P => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Fits ν (T k) ε a
      (X * P.output (logStar (n k / w k) + (m + 4)) () X)})
    (fun k => still (n k) (w k) (hrd k)) fun η hη => ?_
  -- choose the level after which the first phase has a small loss
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℕ, 136 * exp (-tower (b + J₀)) ≤ η / 24 / r := by
    have h1 : Tendsto (fun j : ℕ => 136 * exp (-(j : ℝ))) atTop (𝓝 (136 * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 136
    rw [mul_zero] at h1
    obtain ⟨j, hj⟩ := (h1.eventually (ge_mem_nhds (show 0 < η / 24 / r by positivity))).exists
    refine ⟨j, le_trans ?_ hj⟩
    have h2 := tower_index (b + j)
    push_cast at h2
    have h3 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    gcongr
    linarith
  set A := 24 * r / η with hA
  have hA0 : 0 < A := by positivity
  have hA1 : 1 / A = η / 24 / r := by rw [hA]; field_simp
  have ev1 := (growing_fail hP₀ (show 0 < η / 16 by positivity))
  have ev2 := (fade_small b J₀ hn).eventually (ge_mem_nhds (show 0 < η / 24 / r by positivity))
  have ev3 := hn.eventually (logStar_small (K := (2 * A * r + 8 * r) / min c₁ 1) (by positivity))
  have ev4 := hx.eventually (tower_top (K := B₂) (η := η / 24 / r / 136) (by positivity))
  have ev5 := hn.eventually (sqrt_exp (c := a / 2) (by positivity))
  filter_upwards [hdims, ev1, ev2, ev3, ev4, ev5, hn.eventually_ge_atTop 1,
    hx.eventually_ge_atTop 1] with k hdim h1 h2 h3 h4 h5 hn1 hx1
  have hdk : 0 < d k := hr.trans_le (hrd k)
  obtain ⟨P', hP'⟩ := one_size (d₀ := d₀ k) (hFl k) (hFr k) (T := T k) (ν := ν) (ε := ε) hdk (h.pos k) hr
    (hrw k) hdim.1 hτ0.le hτ0 hτ1 hM hc₁0 hdim.2 hb20 hbB hτa hη hA0 hA1 h1 h2 hJ₀ hn1 hx1 h3 h4 h5
  exact ⟨P', hP'⟩

end Band
