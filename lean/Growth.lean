import RoundFail
import Phase

/-! The iterated logarithm grows more slowly than every power, and the losses of a phase of that
length vanish. -/

noncomputable section
open Filter Topology Real
open scoped ENNReal
namespace Band

lemma logStar_mono {x y : ℝ} (h : x ≤ y) : logStar x ≤ logStar y :=
  logStar_le (h.trans (le_tower_logStar y))

/-- Towers outrun powers. -/
lemma tower_power (j : ℕ) {k : ℕ} (hk : 20 ≤ k) : (64 : ℝ) ^ j ≤ tower (k + j) := by
  induction j with
  | zero =>
    have h1 : (1 : ℝ) ≤ tower k := tower_mono (Nat.zero_le k)
    simpa using h1
  | succ j ih =>
    have h1 : (21 : ℝ) ≤ tower (k + j) := by
      have h2 := tower_index (k + j)
      have h3 : (20 : ℝ) ≤ ((k + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ k + j)
      linarith
    set T := tower (k + j)
    have h4 := pow_div_factorial_le_exp T (by linarith) 3
    have h5 : 64 * T ≤ exp T := by
      refine le_trans ?_ h4
      rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial], le_div_iff₀ (by norm_num)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ T) (by nlinarith : 0 ≤ T ^ 2 - 384)]
    calc (64 : ℝ) ^ (j + 1) = 64 * 64 ^ j := by ring
      _ ≤ 64 * T := by gcongr
      _ ≤ _ := h5

/-- The towers used as thresholds in a phase. -/
lemma tower_steps {B : ℝ} {k : ℕ} (hk : 20 ≤ k) (h : B ^ 2 ≤ tower k) (j : ℕ) :
    B * 8 ^ j ≤ tower (k + j) := by
  have h1 : (B * 8 ^ j) ^ 2 ≤ tower (k + j) ^ 2 := by
    calc (B * 8 ^ j) ^ 2 = B ^ 2 * 64 ^ j := by
          rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]; norm_num
      _ ≤ tower (k + j) * tower (k + j) :=
          mul_le_mul (h.trans (tower_mono (Nat.le_add_right _ _))) (tower_power j hk)
            (by positivity) (tower_pos _).le
      _ = _ := (sq _).symm
  exact le_of_sq_le_sq h1 (tower_pos _).le

lemma logStar_pow {y : ℝ} (hy : 1 ≤ y) : ((2 : ℝ) ^ logStar y) ^ 6 ≤ 64 ^ 21 * y := by
  have e : ((2 : ℝ) ^ logStar y) ^ 6 = 64 ^ logStar y := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e]
  rcases le_or_gt (logStar y) 21 with h | h
  · calc (64 : ℝ) ^ logStar y ≤ 64 ^ 21 := pow_le_pow_right₀ (by norm_num) h
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hy
  · obtain ⟨j, hj⟩ : ∃ j, logStar y = 21 + j := ⟨logStar y - 21, by omega⟩
    have h1 := tower_lt (x := y) (k := 20 + j) (by omega)
    have h2 := tower_power j (k := 20) le_rfl
    rw [hj, pow_add]
    gcongr
    linarith

/-- Squares of `2 ^ log*` are negligible against the square root. -/
lemma logStar_small {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ y : ℝ in atTop, K * (2 ^ (logStar y + 2)) ^ 2 ≤ √y := by
  have h1 : ∀ᶠ y : ℝ in atTop, 16 * K * (16 * K * 8 ^ 21) ^ 2 ≤ √y :=
    tendsto_sqrt_atTop.eventually_ge_atTop _
  filter_upwards [h1, eventually_ge_atTop 1] with y hy hy1
  set z : ℝ := 2 ^ logStar y with hz
  have hz0 : 0 < z := by positivity
  have h2 : z ^ 3 ≤ 8 ^ 21 * √y := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (z ^ 3) ^ 2 = z ^ 6 := by ring
      _ ≤ 64 ^ 21 * y := logStar_pow hy1
      _ = _ := by rw [mul_pow, sq_sqrt (by linarith)]; norm_num
  have e : K * (2 ^ (logStar y + 2)) ^ 2 = 16 * K * z ^ 2 := by rw [pow_add]; ring
  rw [e]
  rcases le_total (16 * K * 8 ^ 21) z with h | h
  · have h3 : 16 * K * 8 ^ 21 * z ^ 2 ≤ z * z ^ 2 := by gcongr
    have h4 : (8 : ℝ) ^ 21 * (16 * K * z ^ 2) ≤ 8 ^ 21 * √y := by
      calc _ = 16 * K * 8 ^ 21 * z ^ 2 := by ring
        _ ≤ z * z ^ 2 := h3
        _ = z ^ 3 := by ring
        _ ≤ _ := h2
    exact le_of_mul_le_mul_left h4 (by positivity)
  · refine le_trans ?_ hy
    gcongr

/-- The first term of the loss is small when the block is large. -/
lemma block_small {A D : ℝ} {r J : ℕ} (hr : 0 < r) (hA : 0 < A)
    (h : 2 * A * r * (2 ^ J) ^ 2 ≤ D) : J * exp (-(D / (r * 2 ^ (J + 1)))) ≤ 1 / A := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (J : ℝ) ≤ 2 ^ J := by exact_mod_cast J.lt_two_pow_self.le
  have h2 : A * J ≤ D / (r * 2 ^ (J + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    calc A * J * (r * 2 ^ (J + 1)) ≤ A * 2 ^ J * (r * 2 ^ (J + 1)) := by gcongr
      _ = 2 * A * r * (2 ^ J) ^ 2 := by ring
      _ ≤ D := h
  have h3 : exp (-(D / (r * 2 ^ (J + 1)))) ≤ exp (-(A * J)) := exp_le_exp.2 (by linarith)
  have h4 : A * J * exp (-(A * J)) ≤ 1 := by
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (A * J)]
  rw [le_div_iff₀ hA]
  calc _ ≤ J * exp (-(A * J)) * A := by gcongr
    _ = A * J * exp (-(A * J)) := by ring
    _ ≤ 1 := h4

lemma fade_small (k J : ℕ) {n : ℕ → ℕ} (hn : Tendsto (fun i => (n i : ℝ)) atTop atTop) :
    Tendsto (fun i => fade (n i) k J) atTop (𝓝 0) := by
  have h : ∀ j ∈ Finset.range J, Tendsto (fun i =>
      4 * exp (-((n i : ℝ) * exp (-tower (k + j)) ^ 2 / 32)) +
        192 / ((n i : ℝ) * exp (-tower (k + j)) ^ 4)) atTop (𝓝 (4 * 0 + 0)) := by
    intro j _
    set c := exp (-tower (k + j)) with hc
    have hc0 : 0 < c := exp_pos _
    refine Tendsto.add (Tendsto.const_mul 4 ?_) ?_
    · refine tendsto_exp_neg_atTop_nhds_zero.comp ?_
      refine (hn.const_mul_atTop (show 0 < c ^ 2 / 32 by positivity)).congr fun i => by ring
    · exact (hn.atTop_mul_const (show 0 < c ^ 4 by positivity)).const_div_atTop 192
  have h1 := tendsto_finsetSum (Finset.range J) h
  simpa [fade] using h1

end Band
