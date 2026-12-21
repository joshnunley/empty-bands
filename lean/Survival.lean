import Counting

/-! Deterministic parts of the round lower bound. The conditional
Gaussian small-ball estimate and the binomial deviation are separate
probability inputs. -/
noncomputable section
namespace Band
open Finset Real

/-- The bound is on the sum over the surviving indices only. -/
theorem many_light {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) {B : ℝ} (hb : 0 < B)
    (energy : 2*∑ i ∈ s, a i ≤ s.card*B) :
    s.card ≤ 2*(s.filter (fun i => a i ≤ B)).card := by
  classical
  let good := s.filter fun i => a i ≤ B
  let bad := s.filter fun i => ¬ a i ≤ B
  have lb : (bad.card : ℝ) * B ≤ ∑ i ∈ s, a i := by
    calc
      _ = ∑ _i ∈ bad, B := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, a i := sum_le_sum fun i hi =>
        (lt_of_not_ge (mem_filter.mp hi).2).le
      _ ≤ ∑ i ∈ s, a i := sum_le_sum_of_subset_of_nonneg (filter_subset _ s)
        fun i _ _ => ha i
  have hc : (good.card : ℝ) + bad.card = s.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := s) (fun i => a i ≤ B)
  have goal : (s.card : ℝ) ≤ 2*good.card := by
    apply le_of_mul_le_mul_right _ hb
    linarith [congrArg (fun x : ℝ => x*B) hc]
  exact_mod_cast goal

/-- Every net survivor costs a positive error if the final frame avoids
the prescribed ball. -/
theorem cannot_escape {ι : Type*} (s : Finset ι) (err : ι → ℝ)
    {a : ℝ} (ha : 0 < a) (total : ∑ i ∈ s, err i ^ 2 < s.card * (a/2)^2) :
    ∃ i ∈ s, |err i| < a/2 := by
  by_contra! h
  apply total.not_ge
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  simpa using pow_le_pow_left₀ (by linarith : 0 ≤ a/2) (h i hi) 2

/-- The conditional success factor must cover the previous survivor
fraction p. -/
theorem expected_count {n p q N prob : ℝ} (hp : 0 < p) (hn : 0 ≤ n)
    (hN : n*p/2 ≤ N) (prob0 : 0 ≤ prob) (lower : 4*q/p ≤ prob) :
    2*n*q ≤ N*prob := by
  have hl := (div_le_iff₀ hp).mp lower
  linarith [mul_le_mul_of_nonneg_left hl hn,mul_le_mul_of_nonneg_right hN prob0]

def tower : ℕ → ℝ
  | 0 => 1
  | i+1 => exp (tower i)

theorem tower_pos (i : ℕ) : 0 < tower i := by
  cases i with
  | zero => exact zero_lt_one
  | succ j => exact exp_pos _

theorem tower_mono : Monotone tower := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tower]
  linarith [add_one_le_exp (tower n)]

/-- Track the reciprocals of the lower survivor fractions. -/
theorem survival_tower {C : ℝ} {k : ℕ} (hc : 1 ≤ C) (hk : 4*C ≤ tower k)
    (p : ℕ → ℝ) (h0 : p 0 = 1) (rec : ∀ j, p (j+1) = exp (-C/p j)) (i : ℕ) :
    0 < p i ∧ 2*C/p i ≤ tower (k+i) := by
  induction i with
  | zero => rw [h0,Nat.add_zero,div_one]; constructor <;> linarith
  | succ i ih =>
    rw [rec, Nat.add_succ,tower]
    refine ⟨exp_pos _, ?_⟩
    have h1 : 2*C ≤ exp (tower (k+i)/2) := by
      linarith [add_one_le_exp (tower (k+i)/2), tower_mono (Nat.le_add_right k i)]
    have h2 : exp (C/p i) ≤ exp (tower (k+i)/2) := by
      apply exp_le_exp.mpr
      have hl := ih.2
      rw [mul_div_assoc] at hl
      linarith
    rw [neg_div,exp_neg,div_inv_eq_mul]
    calc
      _ ≤ exp (tower (k+i)/2) * exp (tower (k+i)/2) :=
        mul_le_mul h1 h2 (exp_pos _).le (exp_pos _).le
      _ = _ := by rw [← exp_add,add_halves]

/-- The upper-bound iteration ignores the floor until it is first
crossed. A tower dominating the reciprocal error yields the stop. -/
theorem recovery_tower {k : ℕ} (hk : 4 ≤ tower k)
    (u : ℕ → ℝ) (hu : tower k ^ 4 ≤ u 0)
    (rec : ∀ j, u (j+1) = exp (Real.sqrt (u j))) (i : ℕ) :
    tower (k+i)^4 ≤ u i := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    rw [rec,Nat.add_succ,tower, ← exp_nat_mul,exp_le_exp]
    have h : tower k ≤ tower (k+i) := tower_mono (Nat.le_add_right k i)
    apply Real.le_sqrt_of_sq_le
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right (show 16 ≤ tower (k+i)^2 by nlinarith)
      (sq_nonneg (tower (k+i)))]

end Band
