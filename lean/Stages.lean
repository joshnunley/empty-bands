import Calm
import RowRounds

/-! Every fixed number of corrections with fresh columns keeps stability, and the later corrections
move the frame only a little. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix Real
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-! ### Fixed stages of a phase -/

/-- A sequence of starting states for a phase of corrections with columns `o k, ..., o k + D k - 1`
and constants that do not depend on the size. -/
structure Stages {n d : ℕ → ℕ} {r : ℕ} (o D : ℕ → ℕ) (b : ℕ) (t₀ τ L M B c : ℝ)
    (F : ∀ k, Mat (n k) (d k) → State (n k) (d k) r) (S : ∀ k, Finset (Fin (d k))) : Prop where
  pos : ∀ k, 0 < d k
  cols : 0 < r
  meas : ∀ k, Measurable (F k)
  dep : ∀ k, ∀ X X' : Mat (n k) (d k), (∀ i, ∀ j ∈ S k, X i j = X' i j) → F k X = F k X'
  low : ∀ k, ∀ a ∈ S k, (a : ℕ) < o k
  frame : ∀ k X, Frame (F k X).1 ∧ (F k X).2.1 = X * (F k X).1 ∧ ∀ a, a ∉ S k → ∀ i, (F k X).1 a i = 0
  room : ∀ᶠ k in atTop, o k + D k ≤ d k
  many : ∀ᶠ k in atTop, c * n k ≤ D k
  c_pos : 0 < c
  t_nonneg : 0 ≤ t₀
  τ_pos : 0 < τ
  t_le : t₀ + τ ≤ 1
  L_pos : 0 < L
  M_ge : 1 ≤ M
  long : ∀ᶠ k in atTop, 16 * n k * r ≤ L * (ratio * D k)
  B1 : 5 ≤ B
  B2 : 3 * M * L ≤ B
  B3 : 768 * L ≤ B * τ ^ 2
  high : 20 ≤ b
  tall : B ^ 2 ≤ tower b
  start : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Near t₀ (err b 0) M (F k X)})
    atTop (𝓝 0)

section stages
variable {n d o D : ℕ → ℕ} {r b : ℕ} {t₀ τ L M B c u : ℝ}
  {F : ∀ k, Mat (n k) (d k) → State (n k) (d k) r} {S : ∀ k, Finset (Fin (d k))}

lemma Stages.large (H : Stages o D b t₀ τ L M B c F S) (h : Growing n d u) (hu : 0 < u) (A : ℝ) :
    ∀ᶠ k in atTop, A ≤ D k := by
  filter_upwards [H.many, (growing_points h hu).eventually_ge_atTop (A / c)] with k h1 h2
  rw [div_le_iff₀ H.c_pos] at h2
  linarith

lemma Stages.blocks (H : Stages o D b t₀ τ L M B c F S) (h : Growing n d u) (hu : 0 < u) (J : ℕ) :
    ∀ᶠ k in atTop, 8 * r * 2 ^ J ≤ D k := by
  filter_upwards [H.large h hu ((8 * r * 2 ^ J : ℕ) : ℝ)] with k hk
  exact_mod_cast hk

/-- The failure probability of a fixed number of corrections tends to zero. -/
lemma Stages.loss_zero (H : Stages o D b t₀ τ L M B c F S) (h : Growing n d u) (hu : 0 < u) (J : ℕ) :
    Tendsto (fun k => loss (n k) r (D k) b J τ L) atTop (𝓝 0) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast H.cols
  refine ENNReal.tendsto_nhds_zero.2 fun θ hθ => ?_
  obtain ⟨η, -, hη0, hη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hθ
  have hη0 : 0 < η := ENNReal.ofReal_pos.1 hη0
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℕ, 136 * exp (-tower (b + J₀)) ≤ η / 3 / r := by
    have h1 : Tendsto (fun j : ℕ => 136 * exp (-(j : ℝ))) atTop (𝓝 (136 * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 136
    rw [mul_zero] at h1
    obtain ⟨j, hj⟩ := (h1.eventually (ge_mem_nhds (show 0 < η / 3 / r by positivity))).exists
    refine ⟨j, le_trans ?_ hj⟩
    have h2 := tower_index (b + j)
    push_cast at h2
    have h3 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    gcongr
    linarith
  have hn := growing_points h hu
  have hD : Tendsto (fun k => (D k : ℝ)) atTop atTop := tendsto_atTop.2 fun A => H.large h hu A
  have h1 : Tendsto (fun k => J * exp (-(D k / (r * 2 ^ (J + 1) : ℝ)))) atTop (𝓝 (J * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp (hD.atTop_div_const (by positivity))).const_mul _
  rw [mul_zero] at h1
  filter_upwards [H.blocks h hu J, h1.eventually (ge_mem_nhds (show 0 < η / 3 / r by positivity)),
    (fade_small b J₀ hn).eventually (ge_mem_nhds (show 0 < η / 3 / r by positivity))]
    with k k1 k2 k3
  refine ((loss_le (h.pos k) H.cols k1 H.τ_pos H.L_pos H.M_ge H.B1 H.B2 H.B3
    (fun j _ => tower_steps H.high H.tall j) J₀).trans (real_small H.cols (η := η) ?_)).trans hη.le
  calc _ ≤ η / 3 / r + η / 3 / r + η / 3 / r := by gcongr
    _ = _ := by ring

/-- After a fixed number of corrections the rows are near their targets with probability tending to
one. -/
lemma Stages.near (H : Stages o D b t₀ τ L M B c F S) (h : Growing n d u) (hu : 0 < u) (J : ℕ) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Near (level t₀ τ J) (err b J) M
      (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L J X)}) atTop (𝓝 0) := by
  have h1 := H.start.add (H.loss_zero h hu J)
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [H.blocks h hu J, H.room, H.long] with k k1 k2 k3
  exact (phase_near (H.meas k) (H.dep k) (H.pos k) H.cols (H.low k) k2 k1 H.t_nonneg H.τ_pos H.t_le
    H.L_pos H.M_ge k3 H.B1 H.B2 H.B3 fun j _ => tower_steps H.high H.tall j).1

/-- Every fixed stage has an exact frame with known rows. -/
lemma Stages.exact (H : Stages o D b t₀ τ L M B c F S) (h : Growing n d u) (hu : 0 < u) (j : ℕ) :
    ∀ᶠ k in atTop, ∀ X, Frame (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L j X).1 ∧
      (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L j X).2.1 =
        X * (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L j X).1 := by
  filter_upwards [H.blocks h hu j, H.room] with k k1 k2 X
  obtain ⟨h1, h2, h3⟩ := H.frame k X
  have h4 := chain_frame (θ := fun j => level t₀ τ j + rise τ j / 2) (s := stretch L b)
    (locate_new (H.pos k) H.cols k2 (fun i hi => (slot_ge H.cols k1 hi).1) (H.low k))
    (fun i hi => (sizes H.L_pos H.M_ge H.τ_pos H.B1 H.B2 H.B3
      (tower_steps H.high H.tall i)).2.2.1) h1 h2 h3 le_rfl
  exact ⟨h4.1, h4.2.1⟩

/-- The event for correction `j`. -/
lemma Stages.fair (H : Stages o D b t₀ τ L M B c F S) (h : Growing n d u) (hu : 0 < u) (j : ℕ) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Fair (locate (H.pos k) (o k) (D k) r j)
      (stretch L b j) ratio (wish (level t₀ τ j + rise τ j / 2) (stretch L b j)
        (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L j X)) X}) atTop (𝓝 0) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast H.cols
  have hrate : 0 < Exposure.rate ratio := rate_pos ratio_pos ratio_lt.ne
  -- the probability that a transpose product is short
  have hslot : Tendsto (fun k => (slot (D k) r j : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [H.blocks h hu (j + 1), H.large h hu (r * 2 ^ (j + 2) * A)] with k k1 k2
    have h1 := (slot_ge H.cols k1 (Nat.lt_succ_self j)).2
    exact le_of_mul_le_mul_left (k2.trans h1) (by positivity)
  have h1 : Tendsto (fun k => (r : ℝ≥0∞) * ENNReal.ofReal
      (exp (-(slot (D k) r j * Exposure.rate ratio)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => exp (-(slot (D k) r j * Exposure.rate ratio))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (hslot.atTop_mul_const hrate)
    have h3 := ENNReal.Tendsto.const_mul (a := (r : ℝ≥0∞)) (ENNReal.tendsto_ofReal h2)
      (Or.inr (ENNReal.natCast_ne_top r))
    simpa using h3
  have h2 := (H.near h hu j).add h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [H.blocks h hu (j + 1), H.room, H.long] with k k1 k2 k3
  have hdis := locate_new (H.pos k) H.cols k2 (fun i hi => (slot_ge H.cols k1 hi).1) (H.low k)
  have hj := Nat.lt_succ_self j
  obtain ⟨q1, q2, q3, q4, -, -⟩ := sizes H.L_pos H.M_ge H.τ_pos H.B1 H.B2 H.B3
    (tower_steps H.high H.tall j)
  have hsize := (phase_near (H.meas k) (H.dep k) (H.pos k) H.cols (H.low k) k2 k1 H.t_nonneg H.τ_pos
    H.t_le H.L_pos H.M_ge k3 H.B1 H.B2 H.B3 fun j _ => tower_steps H.high H.tall j).2 j hj
  have h4 := fair_prob (n := n k) (d := d k) (r := r) (m := slot (D k) r j) ratio_pos ratio_lt
    (W := fun X => wish (level t₀ τ j + rise τ j / 2) (stretch L b j)
      (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L j X))
    ((measurable_wish _ _).comp (chain_meas (H.meas k) j))
    (fun X X' hX => congrArg _ (chain_dep (H.dep k) j X X' hX))
    (fun a l l' hl => ((hdis j hj).1 a a l l' hl).2) (hdis j hj).2
  refine (measure_mono fun X hX => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl h4))
  by_contra hno
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
  obtain ⟨g1, g2⟩ := hno
  refine hX fun a => ?_
  obtain ⟨l1, l2⟩ := level_le (t₀ := t₀) H.τ_pos.le j
  have he0 : 0 < err b j := inv_pos.2 (tower_pos _)
  have he1 : err b j ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hrise : 0 ≤ rise τ j := by have := H.τ_pos; unfold rise; positivity
  have h5 := wish_sum g1 (H.t_nonneg.trans l1) (l2.trans H.t_le)
    (show level t₀ τ j ≤ level t₀ τ j + rise τ j / 2 by linarith) he0.le he1 H.M_ge q3 q4 a
  refine ⟨h5.trans ?_, h5.trans hsize, g2 a⟩
  have h6 : err b j ^ 2 ≤ 1 := pow_le_one₀ he0.le he1
  have h7 : (0 : ℝ) ≤ 4 * n k := by positivity
  exact mul_le_of_le_one_right h7 h6

/-- **Every fixed number of corrections keeps stability.** -/
theorem Stages.calm (H : Stages o D b t₀ τ L M B c F S) (h : Growing n d u) (hu : 0 < u)
    (hQ : Calm (fun k X => (F k X).1) fun _ => 1)
    (hY : Calm (fun k X => (F k X).2.2) fun k => √(n k)) (j : ℕ) :
    Calm (fun k X => (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L j X).1) fun _ => 1 := by
  induction j with
  | zero => exact hQ
  | succ j ih =>
    have hr' : (0 : ℝ) < r := by exact_mod_cast H.cols
    have hY' : Calm (fun k X => (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L j X).2.2)
        fun k => √(n k) := by
      have : (fun k X => (phase (F k) (H.pos k) (o k) (D k) b t₀ τ L j X).2.2) =
          fun k X => (F k X).2.2 := by
        funext k X; exact chain_goal _ _ _ _ j X
      rw [this]; exact hY
    obtain ⟨l1, -⟩ := level_le (t₀ := t₀) H.τ_pos.le j
    have hrise : 0 ≤ rise τ j := by have := H.τ_pos; unfold rise; positivity
    have h1 := H.t_nonneg
    refine next_calm (δ := ratio) (c := c / (r * 2 ^ (j + 2))) h hu (by linarith)
      (sizes H.L_pos H.M_ge H.τ_pos H.B1 H.B2 H.B3 (tower_steps H.high H.tall j)).2.1.le ratio_pos
      (div_pos H.c_pos (by positivity)) ?_ ?_ (H.exact h hu j) ih hY' (H.fair h hu j)
    · filter_upwards [H.blocks h hu (j + 1), H.room] with k k1 k2
      exact (locate_new (H.pos k) H.cols k2 (fun i hi => (slot_ge H.cols k1 hi).1) (H.low k) j
        (Nat.lt_succ_self j)).1
    · filter_upwards [H.blocks h hu (j + 1), H.many] with k k1 k2
      have h2 := (slot_ge H.cols k1 (Nat.lt_succ_self j)).2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith

end stages

end Band
