import Blocks
import Survival

/-! A phase of corrections with explicit sizes. The error falls like the inverse of a tower of
exponentials, and the failure probability is a sum of a part for the block sizes, a part that
vanishes for many points and a remainder that is small uniformly. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal
namespace Band
open Access Access.Exposure

variable {n d r : ℕ}

/-- Removed radius before correction `j`. -/
def level (t₀ τ : ℝ) (j : ℕ) : ℝ := t₀ + τ * (1 - (1 / 2) ^ j)
/-- Increase of the radius in correction `j`. -/
def rise (τ : ℝ) (j : ℕ) : ℝ := τ * (1 / 2) ^ (j + 1)
/-- Length of the new part in correction `j`. -/
def stretch (L : ℝ) (k j : ℕ) : ℝ := √(L * 2 ^ j) / tower (k + j)
/-- Error before correction `j`. -/
def err (k j : ℕ) : ℝ := (tower (k + j))⁻¹

lemma err_succ (k j : ℕ) : err k (j + 1) = exp (-tower (k + j)) := by
  rw [err, ← add_assoc, tower, exp_neg]

lemma level_zero (t₀ τ : ℝ) : level t₀ τ 0 = t₀ := by simp [level]

lemma level_le {t₀ τ : ℝ} (hτ : 0 ≤ τ) (j : ℕ) : t₀ ≤ level t₀ τ j ∧ level t₀ τ j ≤ t₀ + τ := by
  have h1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) < (1 / 2) ^ j := by positivity
  unfold level
  constructor <;> nlinarith

/-- What the sizes satisfy when the tower is high enough. -/
lemma sizes {L M B τ : ℝ} {k j : ℕ} (hL : 0 < L) (hM : 1 ≤ M) (hτ : 0 < τ) (hB1 : 5 ≤ B)
    (hB2 : 3 * M * L ≤ B) (hB3 : 768 * L ≤ B * τ ^ 2) (hT : B * 8 ^ j ≤ tower (k + j)) :
    5 ≤ tower (k + j) ∧ 0 < stretch L k j ∧ stretch L k j ^ 2 ≤ 1 ∧ 3 * M * stretch L k j ^ 2 ≤ err k j ∧
      192 * tower (k + j) * stretch L k j ^ 2 ≤ rise τ j ^ 2 ∧
      stretch L k j ^ 2 = L * 2 ^ j * err k j ^ 2 := by
  set T := tower (k + j) with hTdef
  have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h8 : (8 : ℝ) ^ j = 2 ^ j * 4 ^ j := by rw [← mul_pow]; norm_num
  have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have h81 : (2 : ℝ) ^ j ≤ 8 ^ j := by rw [h8]; nlinarith
  have hT5 : 5 ≤ T := by nlinarith
  have hT0 : 0 < T := by linarith
  have e : stretch L k j ^ 2 = L * 2 ^ j / T ^ 2 := by
    rw [stretch, div_pow, Real.sq_sqrt (by positivity)]
  have h1 : 3 * M * (L * 2 ^ j / T ^ 2) ≤ T⁻¹ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : T⁻¹ * T ^ 2 = T := by field_simp
    rw [this]
    calc 3 * M * (L * 2 ^ j) = (3 * M * L) * 2 ^ j := by ring
      _ ≤ B * 8 ^ j := by gcongr
      _ ≤ T := hT
  refine ⟨hT5, by unfold stretch; exact div_pos (Real.sqrt_pos.2 (by positivity)) hT0, ?_, ?_, ?_, ?_⟩
  · rw [e]
    have h5 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h6 : 0 < L * 2 ^ j / T ^ 2 := by positivity
    nlinarith
  · rw [e]; exact h1
  · rw [e, rise, mul_pow]
    have h7 : ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 = 1 / (4 * 4 ^ j) := by
      rw [← pow_mul, mul_comm (j + 1) 2, pow_mul, pow_succ, _root_.one_div_pow, _root_.one_div_pow]
      norm_num
    have h9 : 192 * T * (L * 2 ^ j / T ^ 2) = 192 * L * 2 ^ j / T := by field_simp
    rw [h7, h9, mul_one_div, div_le_div_iff₀ hT0 (by positivity)]
    calc 192 * L * 2 ^ j * (4 * 4 ^ j) = 768 * L * 8 ^ j := by rw [h8]; ring
      _ ≤ B * τ ^ 2 * 8 ^ j := by gcongr
      _ = τ ^ 2 * (B * 8 ^ j) := by ring
      _ ≤ τ ^ 2 * T := by gcongr
  · rw [e, err, inv_pow, div_eq_mul_inv]

variable {F : Mat n d → State n d r} {S : Finset (Fin d)}

/-- The corrections of a phase. -/
def phase (F : Mat n d → State n d r) (hd : 0 < d) (o D k : ℕ) (t₀ τ L : ℝ) :
    ℕ → Mat n d → State n d r :=
  chain F (fun j => locate hd o D r j) (fun j => level t₀ τ j + rise τ j / 2) (stretch L k)

/-- The sum of the failure probabilities in a phase. -/
def loss (n r D k J : ℕ) (τ L : ℝ) : ℝ≥0∞ := ∑ j ∈ Finset.range J,
  r * cost n (slot D r j) ratio (stretch L k j) (rise τ j) (exp (-tower (k + j)))

theorem phase_prob (hF : Measurable F)
    (hS : ∀ X X' : Mat n d, (∀ i, ∀ j ∈ S, X i j = X' i j) → F X = F X') (hd : 0 < d) (hr : 0 < r)
    {o D J k : ℕ} (hSo : ∀ c ∈ S, (c : ℕ) < o) (hD : o + D ≤ d) (hJ : 8 * r * 2 ^ J ≤ D)
    {t₀ τ L M B : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (ht₁ : t₀ + τ ≤ 1) (hL : 0 < L) (hM : 1 ≤ M)
    (hLn : 16 * n * r ≤ L * (ratio * D)) (hB1 : 5 ≤ B) (hB2 : 3 * M * L ≤ B)
    (hB3 : 768 * L ≤ B * τ ^ 2) (hT : ∀ j < J, B * 8 ^ j ≤ tower (k + j)) :
    gmat (Fin n) (Fin d) {X | ¬ Near (t₀ + τ) (err k J) M (phase F hd o D k t₀ τ L J X)} ≤
      gmat (Fin n) (Fin d) {X | ¬ Near t₀ (err k 0) M (F X)} + loss n r D k J τ L := by
  have h1 := chain_prob (F := F) (e := fun j => locate hd o D r j)
    (θ := fun j => level t₀ τ j + rise τ j / 2) (s := stretch L k) hF hS (J := J)
    (locate_new hd hr hD (fun j hj => (slot_ge hr hJ hj).1) hSo) (t := level t₀ τ) (h := rise τ)
    (ε := err k) (M := M) (δ := ratio) hM ratio_pos ratio_lt
    (fun j _ => by
      obtain ⟨h2, h3⟩ := level_le (t₀ := t₀) hτ.le j
      refine ⟨ht₀.trans h2, h3.trans ht₁, ?_, rfl, by unfold rise; positivity⟩
      unfold level rise; rw [pow_succ]; ring)
    (fun j hj => by
      obtain ⟨h2, h3, h4, h5, -, h6⟩ := sizes hL hM hτ hB1 hB2 hB3 (hT j hj)
      have h7 : 0 < err k j := inv_pos.2 (tower_pos _)
      refine ⟨h7.le, inv_le_one_of_one_le₀ (by linarith), h3, h4, h5, ?_⟩
      have h8 := (slot_ge hr hJ hj).2
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      have h9 : 4 * (n : ℝ) ≤ L * 2 ^ j * (ratio * slot D r j) := by
        have h10 : 16 * (n : ℝ) * r ≤ L * (ratio * (r * 2 ^ (j + 2) * slot D r j)) :=
          hLn.trans (by have := ratio_pos; gcongr)
        have h11 : L * (ratio * (r * 2 ^ (j + 2) * slot D r j)) =
            4 * r * (L * 2 ^ j * (ratio * slot D r j)) := by rw [pow_add]; ring
        rw [h11] at h10
        have h12 : 4 * (r : ℝ) * (4 * n) ≤ 4 * r * (L * 2 ^ j * (ratio * slot D r j)) := by linarith
        exact le_of_mul_le_mul_left h12 (by positivity)
      rw [h6]
      calc 4 * n * err k j ^ 2 ≤ (L * 2 ^ j * (ratio * slot D r j)) * err k j ^ 2 := by gcongr
        _ = _ := by ring)
  rw [level_zero] at h1
  refine le_trans (measure_mono fun X hX => ?_) (h1.trans (add_le_add le_rfl (le_of_eq ?_)))
  · intro h2
    refine hX fun c => ⟨le_trans (Finset.sum_le_sum fun i _ => ?_) (h2 c).1, (h2 c).2⟩
    obtain ⟨h3, h4⟩ := level_le (t₀ := t₀) hτ.le J
    rw [← sq_abs, ← sq_abs (shrink (level t₀ τ J) _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, norm_shrink (by linarith), norm_shrink (by linarith)]
    exact max_le_max le_rfl (sub_le_sub_left h4 _)
  · unfold loss
    exact Finset.sum_congr rfl fun j _ => by rw [err_succ]

lemma tower_add (k j : ℕ) : tower k + j ≤ tower (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, tower]
    push_cast
    linarith [add_one_le_exp (tower (k + j))]

lemma tower_sum (k J : ℕ) :
    ∑ j ∈ Finset.range J, exp (-tower (k + j)) ≤ 2 * exp (-tower k) := by
  have h1 : ∀ j : ℕ, exp (-tower (k + j)) ≤ exp (-tower k) * (1 / 2) ^ j := by
    intro j
    have h2 : exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1 : ℝ)])
    calc exp (-tower (k + j)) ≤ exp (-(tower k + j)) := exp_le_exp.2 (neg_le_neg (tower_add k j))
      _ = exp (-tower k) * exp (-1) ^ j := by
          rw [← exp_nat_mul, ← exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ j ∈ Finset.range J, exp (-tower k) * (1 / 2) ^ j := Finset.sum_le_sum fun j _ => h1 j
    _ = exp (-tower k) * ∑ j ∈ Finset.range J, (1 / 2) ^ j := by rw [Finset.mul_sum]
    _ ≤ exp (-tower k) * 2 := by
        gcongr
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) < (1 / 2) ^ J := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        linarith
    _ = _ := by ring

/-- The part of the failure probability which vanishes as the number of points grows. -/
def fade (n k J : ℕ) : ℝ := ∑ j ∈ Finset.range J,
  (4 * exp (-(n * exp (-tower (k + j)) ^ 2 / 32)) + 192 / (n * exp (-tower (k + j)) ^ 4))

theorem loss_le (hn : 0 < n) (hr : 0 < r) {D J k : ℕ} (hJ : 8 * r * 2 ^ J ≤ D) {τ L M B : ℝ}
    (hτ : 0 < τ) (hL : 0 < L) (hM : 1 ≤ M) (hB1 : 5 ≤ B) (hB2 : 3 * M * L ≤ B)
    (hB3 : 768 * L ≤ B * τ ^ 2) (hT : ∀ j < J, B * 8 ^ j ≤ tower (k + j)) (J₀ : ℕ) :
    loss n r D k J τ L ≤ r * ENNReal.ofReal (J * exp (-(D / (r * 2 ^ (J + 1)))) + fade n k J₀ +
      136 * exp (-tower (k + J₀))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set f : ℕ → ℝ := fun j => 4 * exp (-(n * exp (-tower (k + j)) ^ 2 / 32)) +
    192 / (n * exp (-tower (k + j)) ^ 4) with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by simp only [hf]; positivity
  have h1 : ∀ j ∈ Finset.range J, cost n (slot D r j) ratio (stretch L k j) (rise τ j)
      (exp (-tower (k + j))) ≤ ENNReal.ofReal (exp (-(D / (r * 2 ^ (J + 1)))) +
        ((if j < J₀ then f j else 0) + if J₀ ≤ j then 68 * exp (-tower (k + j)) else 0)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨h2, h3, h4, -, h5, -⟩ := sizes hL hM hτ hB1 hB2 hB3 (hT j hj')
    have h6 : 0 < rise τ j := by unfold rise; positivity
    have h7 : exp (-(slot D r j : ℝ)) ≤ exp (-(D / (r * 2 ^ (J + 1)))) := by
      refine exp_le_exp.2 (neg_le_neg ?_)
      rw [div_le_iff₀ (by positivity)]
      refine (slot_ge hr hJ hj').2.trans ?_
      have h8 : (2 : ℝ) ^ (j + 2) ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc r * 2 ^ (j + 2) * (slot D r j : ℝ) ≤ r * 2 ^ (J + 1) * slot D r j := by gcongr
        _ = _ := by ring
    by_cases h : j < J₀
    · rw [if_pos h, if_neg (by omega), add_zero]
      refine (cost_early hn h2 h3 h4 h6 h5).trans ?_
      rw [← ENNReal.ofReal_add (exp_pos _).le (hf0 j)]
      exact ENNReal.ofReal_le_ofReal (add_le_add h7 le_rfl)
    · rw [if_neg h, if_pos (by omega), zero_add]
      refine (cost_late h2 h3 h4 h6 h5).trans ?_
      rw [← ENNReal.ofReal_add (exp_pos _).le (by positivity)]
      exact ENNReal.ofReal_le_ofReal (add_le_add h7 le_rfl)
  have h0 : ∀ j ∈ Finset.range J, 0 ≤ exp (-(D / (r * 2 ^ (J + 1)) : ℝ)) +
        ((if j < J₀ then f j else 0) + if J₀ ≤ j then 68 * exp (-tower (k + j)) else 0) := by
    intro j _
    have := hf0 j
    split_ifs <;> positivity
  unfold loss
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg h0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← add_assoc]
  refine add_le_add (add_le_add (le_of_eq (by simp)) ?_) ?_
  · unfold fade
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hf0 j
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  · rw [← Finset.sum_filter]
    have h2 : (Finset.range J).filter (fun j => J₀ ≤ j) ⊆
        (Finset.range J).image fun j => J₀ + j := by
      intro j hj
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hj
      have := Finset.mem_range.1 h3
      exact Finset.mem_image.2 ⟨j - J₀, Finset.mem_range.2 (by omega), by omega⟩
    calc _ ≤ ∑ j ∈ (Finset.range J).image fun j => J₀ + j, 68 * exp (-tower (k + j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg h2 fun j _ _ => by positivity
      _ = ∑ j ∈ Finset.range J, 68 * exp (-tower (k + (J₀ + j))) :=
          Finset.sum_image fun a _ b _ h => by simpa using h
      _ = 68 * ∑ j ∈ Finset.range J, exp (-tower (k + J₀ + j)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [add_assoc]
      _ ≤ 68 * (2 * exp (-tower (k + J₀))) := by gcongr; exact tower_sum _ _
      _ = _ := by ring

end Band
