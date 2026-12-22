import Reserve
import Energy
import Settle
import Slack

/-! A starting point with a fixed number of rounds: rows that are within a small tolerance of their
targets, up to a small mean square error. It uses fewer columns than there are, for a law anywhere
in the region. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- A law in the region is close to laws in slightly smaller regions. -/
lemma region_shrink {r : ℕ} {u : ℝ} (hu : 0 < u) {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u)
    {ε v : ℝ} (hε : 0 < ε) (hv : v < u) : ∃ u₀, v < u₀ ∧ 0 < u₀ ∧ u₀ < u ∧
      ∃ ν₀ ∈ region r u₀, W2 ν₀ ν < ENNReal.ofReal ε := by
  obtain ⟨ν', ⟨J, S, D, hS, hD, rfl⟩, h2⟩ := hν.2 (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  set κ := min (min (u / 2) ((u - v) / 2)) (ε / (2 * (r + 1))) with hκ
  have hκ0 : 0 < κ := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  have hκ1 : κ ≤ u / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ (u - v) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ ε / (2 * (r + 1)) := min_le_right _ _
  have hin : outputLaw J S (u - κ) D ∈ outputs r (u - κ) := ⟨J, S, D, hS, hD, rfl⟩
  refine ⟨u - κ, by linarith, by linarith, by linarith, _, subset_closureW2 outputs_prob hin, ?_⟩
  have hP : IsProbabilityMeasure (outputLaw J S u D) := outputs_prob (u := u) _ ⟨J, S, D, hS, hD, rfl⟩
  have hlen : ∫ x, D x ⬝ᵥ D x ∂(inputs J S) ≤ r := by
    have h3 := integral_len_le (B := 0) (e := 0) hD.sq Matrix.PosSemidef.zero (fun a => by
      simpa using hD.total a)
    simpa using h3
  have hi : Integrable (fun x => D x ⬝ᵥ D x) (inputs J S) := by
    have h3 : ∀ a, Integrable (fun x => D x a * D x a) (inputs J S) := fun a => by
      have h4 := (hD.sq.eval a).integrable_sq
      exact h4.congr (Eventually.of_forall fun x => sq (D x a))
    exact integrable_finsetSum _ fun a _ => h3 a
  have h3 : W2 (outputLaw J S (u - κ) D) (outputLaw J S u D) ≤ ENNReal.ofReal (ε / 2) := by
    have hDm := hD.meas
    refine W2_map_le (by fun_prop) (by fun_prop) (by positivity) ?_
    have e : ∀ x : Input r J, (∑ j, x.2 j + (u - κ) • D x - (∑ j, x.2 j + u • D x)) ⬝ᵥ
        (∑ j, x.2 j + (u - κ) • D x - (∑ j, x.2 j + u • D x)) = κ ^ 2 * (D x ⬝ᵥ D x) := by
      intro x
      have : ∑ j, x.2 j + (u - κ) • D x - (∑ j, x.2 j + u • D x) = (-κ) • D x := by
        rw [sub_smul, neg_smul]; abel
      rw [this, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (dot_nonneg' _)), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc κ ^ 2 * _ ≤ (ε / (2 * (r + 1))) ^ 2 * r :=
          mul_le_mul (pow_le_pow_left₀ hκ0.le hκ3 2) hlen
            (integral_nonneg fun x => dot_nonneg' _) (by positivity)
      _ ≤ (ε / (2 * (r + 1))) ^ 2 * (r + 1) ^ 2 := by gcongr; nlinarith
      _ = _ := by field_simp
  calc W2 (outputLaw J S (u - κ) D) ν ≤ W2 (outputLaw J S (u - κ) D) (outputLaw J S u D) +
        W2 (outputLaw J S u D) ν := W2_triangle _ _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_of_le_of_lt (h3.trans_lt ENNReal.ofReal_lt_top).ne h3 (by rw [W2_symm]; exact h2)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

lemma growing_ratio {n d : ℕ → ℕ} {u v : ℝ} (hv : 0 < v) (hv1 : v ^ 2 < 2 * u ^ 2)
    (hv2 : u ^ 2 / 2 < v ^ 2) (h : Growing n d v) :
    (∀ᶠ k in atTop, u ^ 2 / 2 * n k ≤ d k ∧ (d k : ℝ) ≤ 2 * u ^ 2 * n k) ∧
      Tendsto (fun k => (n k : ℝ)) atTop atTop := by
  have hratio : Tendsto (fun k => (d k / n k : ℝ)) atTop (𝓝 (v ^ 2)) :=
    (h.ratio.pow 2).congr fun k => Real.sq_sqrt (by positivity)
  constructor
  · filter_upwards [hratio.eventually (le_mem_nhds hv2), hratio.eventually (ge_mem_nhds hv1)]
      with k h1 h2
    have hn : (0 : ℝ) < n k := by exact_mod_cast h.pos k
    exact ⟨(le_div_iff₀ hn).1 h1, (div_le_iff₀ hn).1 h2⟩
  · have hdl : Tendsto (fun k => (d k : ℝ) / (2 * v ^ 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp h.large).atTop_div_const (by positivity)
    refine tendsto_atTop_mono' _ ?_ hdl
    have hv3 : 0 < v ^ 2 := by positivity
    filter_upwards [hratio.eventually (ge_mem_nhds (show v ^ 2 < 2 * v ^ 2 by linarith))] with k hk
    have hn : (0 : ℝ) < n k := by exact_mod_cast h.pos k
    have := (div_le_iff₀ hn).1 hk
    rw [div_le_iff₀ (by positivity)]; linarith

/-- The rows after a fixed number of corrections, on one good matrix. -/
lemma begun_of {n d r : ℕ} (hn : 0 < n) {X : Mat n d} {L c η₀ : ℝ} (hL : 0 < L)
    (hX : Tame ((√n)⁻¹ • X) L c (η₀ * n)) {Y : Mat n r} {R : Mat d r} (hR : Frame R) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) (h : ‖resid a (X * R - Y)‖ ≤ δ * √n) {good : Mat n r → Prop}
    (hg : good Y) {M : ℝ} (hM : 2 * (L + δ + a) ≤ M) : Begun a δ M good (R, X * R, Y) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  refine ⟨hg, fun j => ?_⟩
  have h5 : ∑ i, shrink a ((X * R) i j - Y i j) ^ 2 ≤ n * δ ^ 2 := by
    refine (entry_resid ha.le le_rfl (X * R - Y) j).trans ?_
    calc _ ≤ (δ * √n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by rw [mul_pow, hsq]; ring
  refine ⟨h5, ?_⟩
  have h7 : ∑ i, (X * R) i j ^ 2 ≤ n * L ^ 2 := by
    have h8 := hX.upper fun a => R a j
    have h9 : ∑ a, R a j ^ 2 = 1 := by
      have h10 : (Rᵀ * R) j j = (1 : Matrix (Fin r) (Fin r) ℝ) j j := congrFun (congrFun hR j) j
      rw [Matrix.mul_apply, one_apply_eq] at h10
      rw [← h10]
      exact Finset.sum_congr rfl fun a _ => sq (R a j)
    rw [h9, mul_one] at h8
    have h11 : ∀ i, (((√n)⁻¹ • X) *ᵥ fun a => R a j) i ^ 2 = (n : ℝ)⁻¹ * (X * R) i j ^ 2 := by
      intro i
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hsq]
      rfl
    simp only [h11] at h8
    rw [← Finset.mul_sum, inv_mul_le_iff₀ hn'] at h8
    exact h8
  have h12 : ∀ i, Y i j ^ 2 ≤ 4 * (X * R) i j ^ 2 + 4 * shrink a ((X * R) i j - Y i j) ^ 2 +
      4 * a ^ 2 := fun i => by
    set x := (X * R) i j
    set z := shrink a (x - Y i j)
    have h13 := sub_shrink ha.le (x - Y i j)
    rw [Real.norm_eq_abs] at h13
    have h14 : (x - Y i j - z) ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h13 2
    nlinarith [sq_nonneg (x + z), sq_nonneg (x - (-(x - Y i j - z))), sq_nonneg (z - (x - Y i j - z)),
      sq_nonneg (x - (-z))]
  refine (Finset.sum_le_sum fun i _ => h12 i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h15 : (2 * (L + δ + a)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hM 2
  have h16 : 0 ≤ L * δ ∧ 0 ≤ L * a ∧ 0 ≤ δ * a := ⟨by positivity, by positivity, by positivity⟩
  calc _ ≤ 4 * (n * L ^ 2) + 4 * (n * δ ^ 2) + n * (4 * a ^ 2) := by gcongr
    _ = n * (4 * (L ^ 2 + δ ^ 2 + a ^ 2)) := by ring
    _ ≤ n * M ^ 2 := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h15) hn'.le
        nlinarith [h16.1, h16.2.1, h16.2.2]

lemma correct_frame {n d r : ℕ} (X : Mat n d) (Y : Mat n r) (a γ : ℝ) {Q : Mat d r} (hQ : Frame Q)
    (k : ℕ) : Frame (correct X Y a γ Q k) := by
  induction k with
  | zero => exact hQ
  | succ k ih => exact fix_frame ih _ _

lemma Near.weaken {n d r : ℕ} {t ε ε' M : ℝ} {x : State n d r} (h : Near t ε M x) (hε : 0 ≤ ε)
    (h1 : ε ≤ ε') : Near t ε' M x := fun k => ⟨(h k).1.trans (by gcongr), (h k).2⟩

/-- **The starting point.** For a law in the region at `u`, slightly fewer columns suffice to come
within a fixed tolerance `t₀` of the targets, up to a mean square error as small as desired. The
number of rounds does not depend on the size of the matrix. -/
theorem start_any {r : ℕ} {u : ℝ} (hu : 0 < u) {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u)
    {n : ℕ → ℕ} {T : ∀ k, Mat (n k) r → Mat (n k) r} (hT : ∀ k, Measurable (T k))
    (hclose : ∀ δ > 0, ∃ ε > 0, ∀ᶠ k in atTop, ∀ M : Mat (n k) r,
      W2 (rowLaw M) ν < ENNReal.ofReal ε → ‖M - T k M‖ ≤ δ * √(n k))
    {t₀ ε : ℝ} (ht₀ : 0 < t₀) (hε : 0 < ε) : ∃ M u₀ : ℝ, 1 ≤ M ∧ 0 < u₀ ∧ u₀ < u ∧
      ∀ d : ℕ → ℕ, Growing n d u₀ → (∀ k, r ≤ d k) → ∀ δ > 0,
        ∃ (m : ℕ) (F : ∀ k, Mat (n k) (d k) → State (n k) (d k) r), (∀ k, Learn r m (F k)) ∧
          (∀ k X, Frame (F k X).1 ∧ (F k X).2.1 = X * (F k X).1) ∧
          Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Begun t₀ δ M
            (fun Y => ∃ U, W2 (rowLaw U) ν < ENNReal.ofReal ε ∧ Y = T k U) (F k X)})
            atTop (𝓝 0) := by
  obtain ⟨L, c, η₀, κ, hc, hcL, hη₀, hκ, hev⟩ := tame_event hu
  have hL : 0 < L := hc.trans_le hcL
  obtain ⟨η, hη, ε₀, hε₀, hen⟩ := energy_small (region_moment hν) (show 0 < c / 4 by positivity)
  obtain ⟨δ₁, γ, q, hδ₁, hγ, hq0, hq1, hset⟩ := settle hc hcL hη₀ ht₀ hη
  obtain ⟨ε₁, hε₁, hcl⟩ := hclose (min δ₁ ε₀) (lt_min hδ₁ hε₀)
  set ε₂ := min ε (min ε₀ ε₁) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε (lt_min hε₀ hε₁)
  obtain ⟨u₀, hv, hu₀, hu₁, ν₀, hν₀, hνν⟩ := region_shrink hu hν (half_pos hε₂0)
    (show 3 / 4 * u < u by linarith)
  refine ⟨2 * (L + 1 + t₀), u₀, by linarith, hu₀, hu₁, fun d hg hr δ₀ hδ₀ => ?_⟩
  set δ := min δ₀ 1 with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ one_pos
  obtain ⟨j, hj⟩ : ∃ j : ℕ, q ^ j * δ₁ ≤ δ := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hδ0 hδ₁) hq1
    exact ⟨j, ((lt_div_iff₀ hδ₁).1 hj).le⟩
  obtain ⟨m, P, hP⟩ := products_attained hg hr hν₀ (half_pos hε₂0)
  let Q : ∀ k, Mat (n k) (d k) → Mat (d k) r := fun k X => (P k).output m () X
  let R : ∀ k, Mat (n k) (d k) → Mat (d k) r := fun k X =>
    correct X (T k (X * Q k X)) t₀ γ (Q k X) j
  have hQ : ∀ k X, Frame (Q k X) := fun k X => (P k).orth ((), (P k).replies () X m)
  refine ⟨m + 1 + j + 1, fun k X => (R k X, X * R k X, T k (X * Q k X)), fun k => ?_,
    fun k X => ⟨correct_frame _ _ _ _ (hQ k X) j, rfl⟩, ?_⟩
  · have h1 := (learn_output (P k) m).look le_rfl (φ := fun a => a) measurable_id
    have h2 := h1.map (φ := fun p : Mat (d k) r × Mat (n k) r => (p.1, T k p.2))
      (measurable_fst.prodMk ((hT k).comp measurable_snd))
    have h3 := (learn_correct le_rfl (Q := Q k) (Y := fun X => T k (X * Q k X)) h2 t₀ γ j).look
      le_rfl (φ := fun p : Mat (d k) r × Mat (n k) r => p.1) measurable_fst
    exact h3.map (φ := fun p : (Mat (d k) r × Mat (n k) r) × Mat (n k) r =>
        ((p.1.1, p.2, p.1.2) : State (n k) (d k) r))
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  · obtain ⟨hdim, hnlarge⟩ := growing_ratio (u := u) hu₀ (by nlinarith) (by nlinarith) hg
    have hsmall : Tendsto (fun k => ENNReal.ofReal (2 * Real.exp (-(κ * n k)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => 2 * Real.exp (-(κ * n k))) atTop (𝓝 (2 * 0)) :=
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (hnlarge.const_mul_atTop hκ))).const_mul 2
      simpa using ENNReal.tendsto_ofReal h1
    have hbad : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ¬ Tame ((√(n k))⁻¹ • X) L c (η₀ * n k)}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [hdim] with k hk
      exact hev (n k) (d k) (hg.pos k) hk.1 hk.2
    have hsum := hP.add hbad
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hcl] with k hk
    refine (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hno
    obtain ⟨h1, h2⟩ := hno
    have hn : (0 : ℝ) < n k := by exact_mod_cast hg.pos k
    have hpr : IsProbabilityMeasure ν₀ := hν₀.1
    have h3 : W2 (rowLaw (X * Q k X)) ν < ENNReal.ofReal ε₂ := by
      calc W2 (rowLaw (X * Q k X)) ν ≤ W2 (rowLaw (X * Q k X)) ν₀ + W2 ν₀ ν := W2_triangle _ _ _
        _ < ENNReal.ofReal (ε₂ / 2) + ENNReal.ofReal (ε₂ / 2) := ENNReal.add_lt_add h1 hνν
        _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have h4 : ∀ e, ε₂ ≤ e → W2 (rowLaw (X * Q k X)) ν < ENNReal.ofReal e := fun e he =>
      h3.trans_le (ENNReal.ofReal_le_ofReal he)
    have h5 := hk _ (h4 ε₁ ((min_le_right _ _).trans (min_le_right _ _)))
    have h6 := hen (n k) (hg.pos k) (X * Q k X) (T k (X * Q k X))
      (h4 ε₀ ((min_le_right _ _).trans (min_le_left _ _)))
      (h5.trans (by gcongr; exact min_le_right _ _))
    have h7 := (hset (n k) (d k) r X (T k (X * Q k X)) (Q k X) (hg.pos k) h2 (hQ k X) h6
      (h5.trans (by gcongr; exact min_le_left _ _)) j).2
    have h8 : ‖resid t₀ (X * R k X - T k (X * Q k X))‖ ≤ δ * √(n k) := by
      refine h7.trans ?_
      rw [← mul_assoc]
      gcongr
    have h9 := begun_of (hg.pos k) hL h2 (correct_frame X (T k (X * Q k X)) t₀ γ (hQ k X) j) ht₀
      hδ0.le h8 (good := fun Y => ∃ U, W2 (rowLaw U) ν < ENNReal.ofReal ε ∧ Y = T k U)
      ⟨_, h4 ε (min_le_left _ _), rfl⟩ (M := 2 * (L + 1 + t₀)) (by linarith [min_le_right δ₀ 1])
    exact hX ⟨h9.1, h9.2.weaken hδ0.le (min_le_left _ _)⟩

end Band
