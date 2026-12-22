import CalmStart

/-! `log* (n / w) + O(1)` rounds are enough for a stable procedure. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix Real
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- A matrix with orthonormal columns keeps the norm. -/
lemma norm_iso {a b l : ℕ} {S : Mat b a} (hS : Sᵀ * S = 1) (A : Mat a l) : ‖S * A‖ = ‖A‖ := by
  have h : ‖S * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← pairing_self, pairing_trace, ← pairing_self, pairing_trace, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Sᵀ, hS, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma logStar_tendsto : Tendsto (fun x : ℝ => logStar x) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_gt_atTop (tower j)] with x hx
  by_contra hno
  have h1 := (le_tower_logStar x).trans (tower_mono (by omega : logStar x ≤ j))
  linarith

section seeded
variable {n d d₀ : ℕ → ℕ} {r : ℕ} {u : ℝ}

/-- A stable start on the first columns gives stable frames. -/
lemma seed_calm (hg : Growing n d u) (hu : 0 < u) (h : ∀ k, d₀ k ≤ d k)
    {F : ∀ k, Mat (n k) (d₀ k) → State (n k) (d₀ k) r} (hF : Calm (fun k X => (F k X).1) fun _ => 1) :
    Calm (fun k X => (seed (h k) (F k) X).1) fun _ => 1 := by
  have h1 := calm_columns (d := d) (fun k => Fin.castLE_injective (h k)) hF
  refine calm_through hg hu h1 h1 (fun _ => one_pos) fun ε hε => ⟨ε, hε, fun _ => Set.univ, ?_, ?_⟩
  · simp
  · refine Eventually.of_forall fun k X _ X' _ _ h2 _ => ?_
    change ‖sel (Fin.castLE (h k)) * (F k (X.submatrix id (Fin.castLE (h k)))).1 -
      sel (Fin.castLE (h k)) * (F k (X'.submatrix id (Fin.castLE (h k)))).1‖ ≤ _
    rw [← Matrix.mul_sub, norm_iso (sel_gram (Fin.castLE_injective (h k)))]
    exact h2

lemma seed_goals (h : ∀ k, d₀ k ≤ d k) {F : ∀ k, Mat (n k) (d₀ k) → State (n k) (d₀ k) r}
    (hF : Calm (fun k X => (F k X).2.2) fun k => √(n k)) :
    Calm (fun k X => (seed (h k) (F k) X).2.2) fun k => √(n k) :=
  calm_columns (d := d) (F := fun k X => (F k X).2.2) (fun k => Fin.castLE_injective (h k)) hF

end seeded

lemma late_small {l B : ℝ} (hl0 : 0 < l) (hB : 0 < B) (r : ℕ) :
    Tendsto (fun x : ℝ => 4 * √r * (√(l * x) / (B * x))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 4 * √r * (√l / B) * (√x)⁻¹) atTop
      (𝓝 (4 * √r * (√l / B) * 0)) :=
    (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul _
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h2 : √x * √x = x := mul_self_sqrt hx.le
  have h3 : 0 < √x := sqrt_pos.2 hx
  rw [sqrt_mul hl0.le]
  nth_rewrite 3 [← h2]
  field_simp

lemma room_late {n w D : ℕ → ℕ} {r : ℕ} {c : ℝ} (hc : 0 < c) (hw1 : ∀ k, 1 ≤ w k)
    (hn : Tendsto (fun k => (n k : ℝ)) atTop atTop) (hD : ∀ᶠ k in atTop, c * n k ≤ D k) :
    ∀ᶠ k in atTop, 8 * r * 2 ^ (logStar (n k / w k : ℝ) + 2) ≤ D k := by
  filter_upwards [hD, hn.eventually_ge_atTop 1,
    hn.eventually (logStar_small (K := 8 * r / c) (by positivity))] with k k1 k2 k3
  have hw1 : (1 : ℝ) ≤ w k := by exact_mod_cast hw1 k
  have hmono : logStar (n k / w k : ℝ) ≤ logStar (n k : ℝ) := logStar_mono (div_le_self (Nat.cast_nonneg _) hw1)
  have hsn : √(n k : ℝ) ≤ n k := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h1 : (1 : ℝ) ≤ 2 ^ (logStar (n k : ℝ) + 2) := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (logStar (n k / w k : ℝ) + 2) ≤ (2 ^ (logStar (n k : ℝ) + 2)) ^ 2 :=
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hmono 2)).trans (by nlinarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at k3
  have h3 : (8 * r * 2 ^ (logStar (n k / w k : ℝ) + 2) : ℝ) ≤ D k :=
    calc (8 * r * 2 ^ (logStar (n k / w k : ℝ) + 2) : ℝ) ≤
          8 * r * (2 ^ (logStar (n k : ℝ) + 2)) ^ 2 := by gcongr
      _ ≤ √(n k) * c := k3
      _ ≤ c * n k := by rw [mul_comm]; gcongr
      _ ≤ D k := k1
  exact_mod_cast h3

/-- A start on the first columns, followed by a phase on reserved columns. -/
lemma stages_seed {n d d₀ D : ℕ → ℕ} {r b : ℕ} {t₀ τ L M B c : ℝ} (hr : 0 < r)
    (hdk : ∀ k, 0 < d k) (hdd : ∀ k, d₀ k ≤ d k) {m : ℕ}
    {F : ∀ k, Mat (n k) (d₀ k) → State (n k) (d₀ k) r} (hFl : ∀ k, Learn r m (F k))
    (hFr : ∀ k X, Frame (F k X).1 ∧ (F k X).2.1 = X * (F k X).1) {good : ∀ k, Mat (n k) r → Prop}
    (hP₀ : Tendsto (fun k => gmat (Fin (n k)) (Fin (d₀ k)) {X | ¬ Begun t₀ (err b 0) M (good k)
      (F k X)}) atTop (𝓝 0)) (hdims : ∀ᶠ k in atTop, d₀ k + D k ≤ d k ∧ c * n k ≤ D k) (hc : 0 < c)
    (ht₀ : 0 ≤ t₀) (hτ0 : 0 < τ) (hτ1 : t₀ + τ ≤ 1) (hL0 : 0 < L) (hM : 1 ≤ M)
    (hL : 16 * (r : ℝ) = L * (ratio * c)) (hB1 : 5 ≤ B) (hB2 : 3 * M * L ≤ B)
    (hB3 : 768 * L ≤ B * τ ^ 2) (hb20 : 20 ≤ b) (hbB : B ^ 2 ≤ tower b) :
    Stages d₀ D b t₀ τ L M B c (fun k => seed (hdd k) (F k)) fun k => firsts (d k) (d₀ k) where
  pos := hdk
  cols := hr
  meas := fun k => (learn_seed (w := r) (hdd k) (hFl k) le_rfl).measurable
  dep := fun k => seed_dep (hdd k)
  low := fun k c hc => (Finset.mem_filter.1 hc).2
  frame := fun k X => ⟨(seed_frame (hdd k) (hFr k) X).1, (seed_frame (hdd k) (hFr k) X).2,
    seed_off (hdd k) X⟩
  room := by filter_upwards [hdims] with k hk using hk.1
  many := by filter_upwards [hdims] with k hk using hk.2
  c_pos := hc
  t_nonneg := ht₀
  τ_pos := hτ0
  t_le := hτ1
  L_pos := hL0
  M_ge := hM
  long := by
    filter_upwards [hdims] with k hk
    calc 16 * (n k : ℝ) * r = L * (ratio * (c * n k)) := by linear_combination (n k : ℝ) * hL
      _ ≤ _ := by have := hk.2; have := ratio_pos; gcongr
  B1 := hB1
  B2 := hB2
  B3 := hB3
  high := hb20
  tall := hbB
  start := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP₀
      (fun _ => bot_le) fun k => ?_
    change _ ≤ gmat (Fin (n k)) (Fin (d₀ k)) _
    rw [← gmat_sel (n := n k) (Fin.castLE_injective (hdd k))]
    refine le_trans (measure_mono fun X hX => ?_) (Measure.le_map_apply
      (measurable_matrix fun i a => measurable_entry measurable_id _ _).aemeasurable _)
    exact fun h3 => hX fun c => h3.2 c

/-- Maps close to the last frame of a phase are stable, when the number of corrections grows. -/
theorem Stages.late {n d o D : ℕ → ℕ} {r b : ℕ} {t₀ τ L M B c u : ℝ}
    {F : ∀ k, Mat (n k) (d k) → State (n k) (d k) r} {S : ∀ k, Finset (Fin (d k))}
    (H : Stages o D b t₀ τ L M B c F S) (h : Growing n d u) (hu : 0 < u)
    (hQ : Calm (fun k X => (F k X).1) fun _ => 1)
    (hY : Calm (fun k X => (F k X).2.2) fun k => √(n k)) {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    (hroom : ∀ᶠ k in atTop, 8 * r * 2 ^ J k ≤ D k) {G : ∀ k, Mat (n k) (d k) → Mat (d k) r}
    {ζ : ℕ → ℝ} (hζ : Tendsto ζ atTop (𝓝 0)) (hG : ∀ᶠ k in atTop, ∀ X,
      ‖G k X - (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L (J k) X).1‖ ≤ ζ k) :
    Calm G fun _ => 1 := by
  have hB0 : 0 < B := by linarith [H.B1]
  refine calm_limit (fun _ => one_pos) fun ε hε => ?_
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 4 * √r * (√L / B) * (1 / 2) ^ j ≤ ε / 2 := by
    have h1 : Tendsto (fun j : ℕ => 4 * √r * (√L / B) * (1 / 2 : ℝ) ^ j) atTop
        (𝓝 (4 * √r * (√L / B) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h1
    exact (h1.eventually (ge_mem_nhds (show 0 < ε / 2 by positivity))).exists
  refine ⟨_, H.calm h hu hQ hY j, ?_⟩
  filter_upwards [hG, H.room, hroom, hζ.eventually (ge_mem_nhds (show 0 < ε / 2 by positivity)),
    hJ.eventually_ge_atTop j] with k k1 k2 k3 k4 k5 X
  obtain ⟨i, hi⟩ : ∃ i, J k = j + i := ⟨J k - j, by omega⟩
  obtain ⟨f1, f2, f3⟩ := H.frame k X
  have h2 := phase_move (F := F k) (S := S k) (H.pos k) H.cols (H.low k) k2 k3 (t₀ := t₀) H.τ_pos
    H.L_pos H.M_ge H.B1 H.B2 H.B3 (fun i _ => tower_steps H.high H.tall i) f1 f2 f3 (j := j)
    (i := i) hi.ge
  rw [← hi] at h2
  have h3 : (0 : ℝ) ≤ 4 * √r * (√L / B) := by positivity
  have h4 : 4 * √r * (√L / B) * ((1 / 2) ^ j - (1 / 2) ^ J k) ≤
      4 * √r * (√L / B) * (1 / 2) ^ j := by
    refine mul_le_mul_of_nonneg_left ?_ h3
    have : (0 : ℝ) < (1 / 2) ^ J k := by positivity
    linarith
  have h5 := k1 X
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L (J k) X).1 _).trans ?_
  linarith

/-- Choices with small values of `f` that also have a property `Q`. -/
lemma choose_linked {A : ℕ → Type*} {f : ∀ k, A k → ℝ≥0∞} {Q : ∀ k, A k → Prop} (a : ∀ k, A k)
    (h : ∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∃ x : A k, f k x ≤ ENNReal.ofReal η ∧ Q k x) :
    ∃ x : ∀ k, A k, Tendsto (fun k => f k (x k)) atTop (𝓝 0) ∧ ∀ᶠ k in atTop, Q k (x k) := by
  classical
  obtain ⟨x, hx⟩ := choose_sequence (A := fun k => {x : A k // (∃ y, Q k y) → Q k x})
    (f := fun k x => f k x.1)
    (fun k => if hk : ∃ y, Q k y then ⟨hk.choose, fun _ => hk.choose_spec⟩
      else ⟨a k, fun h => absurd h hk⟩) fun η hη => by
      filter_upwards [h η hη] with k ⟨y, h1, h2⟩
      exact ⟨⟨y, fun _ => h2⟩, h1⟩
  exact ⟨fun k => (x k).1, hx, (h 1 one_pos).mono fun k ⟨y, _, hy⟩ => (x k).2 ⟨y, hy⟩⟩

/-- **Rounds of stable procedures.** From a stable start, `log* (n / w) + C` rounds of width `w`
bring all rows within `a` of targets with the property `good`, by a stable procedure without a
seed. -/
theorem rounds_calm {r : ℕ} (hr : 0 < r) {u : ℝ} (hu' : 0 < u) {n d w : ℕ → ℕ}
    (h : Growing n d u) (hrd : ∀ k, r ≤ d k) (hrw : ∀ k, r ≤ w k)
    (hw : Tendsto (fun k => (w k / n k : ℝ)) atTop (𝓝 0)) {good : ∀ k, Mat (n k) r → Prop}
    (hstart : Starts n r u good) {a : ℝ} (ha : 0 < a) :
    ∃ (C : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) (w k) r),
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Reaches (good k) a
        (X * (P k).output (logStar (n k / w k) + C) () X)}) atTop (𝓝 0) ∧
      Calm (fun k X => (P k).output (logStar (n k / w k) + C) () X) fun _ => 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- the tolerances
  set τ := min (a / 8) (1 / 4) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ1 : τ + τ + τ ≤ 1 := by linarith [min_le_right (a / 8) (1 / 4 : ℝ)]
  have hτa : τ + τ + τ ≤ a / 2 := by linarith [min_le_left (a / 8) (1 / 4 : ℝ)]
  obtain ⟨M, u₀, hM, hu₀, hu, hstart⟩ := hstart τ hτ0
  -- the share of the columns which is kept for the first phase
  set β := 1 - (u₀ / u) ^ 2 with hβ
  have hq1 : (u₀ / u) ^ 2 < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one hu').2 hu) (by norm_num)
  have hβ0 : 0 < β := by linarith
  have hβu : (1 - β) * u ^ 2 = u₀ ^ 2 := by rw [hβ]; field_simp; ring
  obtain ⟨hgrow, hdims⟩ := split_dims (r := r) hu₀ hu' hβ0 hβu h hw
  set D : ℕ → ℕ := fun k => ⌊β * d k⌋₊ with hDdef
  set d₀ : ℕ → ℕ := fun k => max r (d k - D k - w k) with hd₀
  have hdd : ∀ k, d₀ k ≤ d k := fun k => max_le (hrd k) (by omega)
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
  obtain ⟨m, F, hFl, hFr, hP₀, hFc, hYc⟩ := hstart d₀ hgrow (fun k => le_max_left _ _) (err b 0)
    (inv_pos.2 (tower_pos _))
  set l := 16 * r / ratio with hl
  have hl0 : 0 < l := by positivity
  set B₂ := cap M τ l with hB₂
  have hB₂0 : 0 < B₂ := by linarith [(cap_spec hM hτ0 hl0).1]
  have hdk : ∀ k, 0 < d k := fun k => hr.trans_le (hrd k)
  -- one procedure for each size, close to the first phase
  have hdims' : ∀ᶠ k in atTop, d₀ k + D k ≤ d k ∧ c₁ * n k ≤ D k :=
    hdims.mono fun k hk => ⟨(Nat.le_add_right _ _).trans hk.1, hk.2⟩
  obtain ⟨P, hP, hPQ⟩ := choose_linked (fun k => still (n k) (w k) (hrd k)) fun η hη =>
    one_each hr hdk hdd h.pos hrw hFl hFr hP₀ hdims hn hx hτ0.le hτ0 hτ1 hM hc₁0 hb20 hbB hτa hη
  refine ⟨m + 4, P, hP, ?_⟩
  -- the first phase is stable after every fixed number of corrections
  have hS := stages_seed (t₀ := τ) hr hdk hdd hFl hFr hP₀ hdims' hc₁0 hτ0.le hτ0
    (by linarith) hL0 hM (show 16 * (r : ℝ) = L * (ratio * c₁) by rw [hLdef]; field_simp)
    hB1 hB2 hB3 hb20 hbB
  have k1 := seed_calm h hu' hdd hFc
  have k2 := seed_goals hdd hYc
  have k3 : Tendsto (fun k => logStar (n k / w k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right _ 2) (logStar_tendsto.comp hx)
  have k4 := room_late (r := r) hc₁0 (fun k => hr.trans_le (hrw k)) hn
    (hdims.mono fun k hk => hk.2)
  have k5 : Tendsto (fun k => 4 * √r * (√(l * (n k / w k)) / (B₂ * (n k / w k)))) atTop (𝓝 0) :=
    (late_small hl0 hB₂0 r).comp hx
  exact hS.late (J := fun k => logStar (n k / w k : ℝ) + 2) h hu' k1 k2 k3 k4 k5 hPQ

end Band
