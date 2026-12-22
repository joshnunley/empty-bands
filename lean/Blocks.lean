import CostBound

/-! Halving blocks of columns and explicit sizes for the corrections. The error after `j` corrections
is the inverse of a tower of exponentials. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal
namespace Band
open Access Access.Exposure

variable {n d r : ℕ}

/-- Number of columns of block `j` out of `D`. -/
def halves (D j : ℕ) : ℕ := D / 2 ^ (j + 1)

/-- Number of columns for one column of the frame, apart from the last one. -/
def slot (D r j : ℕ) : ℕ := halves D j / r - 1

/-- Column `l` for column `k` of the frame in correction `j`. -/
def locate (hd : 0 < d) (o D r j : ℕ) (k : Fin r) (l : Fin (slot D r j + 1)) : Fin d :=
  ⟨(o + halves D j + (k * (slot D r j + 1) + l)) % d, Nat.mod_lt _ hd⟩

lemma halves_succ (D j : ℕ) : 2 * halves D (j + 1) ≤ halves D j := by
  unfold halves
  rw [pow_succ 2 (j + 1), ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

lemma halves_zero (D : ℕ) : 2 * halves D 0 ≤ D := by
  unfold halves; rw [zero_add, pow_one]; exact Nat.mul_div_le _ _

lemma halves_le (D j : ℕ) : 2 * halves D j ≤ D := by
  induction j with
  | zero => exact halves_zero D
  | succ j ih => have := halves_succ D j; omega

lemma slot_mul {D j : ℕ} (hr : 0 < r) (h : r ≤ halves D j) :
    r * (slot D r j + 1) ≤ halves D j := by
  have h1 : 0 < halves D j / r := Nat.div_pos h hr
  rw [slot, Nat.sub_add_cancel h1]
  exact Nat.mul_div_le _ _

lemma pair_lt {r a : ℕ} (k : Fin r) (l : Fin a) : (k : ℕ) * a + l < r * a := by
  have h1 := k.2; have h2 := l.2
  calc (k : ℕ) * a + l < k * a + a := by omega
    _ = (k + 1) * a := by ring
    _ ≤ r * a := Nat.mul_le_mul_right _ h1

lemma pair_inj {r a : ℕ} {k k' : Fin r} {l l' : Fin a}
    (h : (k : ℕ) * a + l = k' * a + l') : k = k' ∧ l = l' := by
  have h1 := l.2; have h2 := l'.2
  have h3 : (k : ℕ) = k' := by
    have e1 : ((k : ℕ) * a + l) / a = k := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
    have e2 : ((k' : ℕ) * a + l') / a = k' := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
    rw [← e1, h, e2]
  exact ⟨Fin.ext h3, Fin.ext (by rw [h3] at h; omega)⟩

lemma locate_val (hd : 0 < d) {o D j : ℕ} (hr : 0 < r) (h : r ≤ halves D j) (hD : o + D ≤ d)
    (k : Fin r) (l : Fin (slot D r j + 1)) :
    (locate hd o D r j k l : ℕ) = o + halves D j + (k * (slot D r j + 1) + l) := by
  have h1 := pair_lt k l
  have h2 := slot_mul hr h
  have h3 := halves_le D j
  exact Nat.mod_eq_of_lt (by omega)

/-- The blocks do not meet. -/
lemma locate_new (hd : 0 < d) {o D J : ℕ} (hr : 0 < r) (hD : o + D ≤ d)
    (hJ : ∀ j < J, r ≤ halves D j) {S : Finset (Fin d)} (hS : ∀ c ∈ S, (c : ℕ) < o) :
    Separate S (fun j => locate hd o D r j) J := by
  have h1 : ∀ j, j ≤ J → ∀ c ∈ used S (fun j => locate hd o D r j) j,
      (c : ℕ) < o ∨ ∀ i, j ≤ i → o + 2 * halves D i ≤ c := by
    intro j
    induction j with
    | zero => intro _ c hc; exact Or.inl (hS c hc)
    | succ j ih =>
      intro hj c hc
      rcases Finset.mem_union.1 hc with h | h
      · rcases ih (by omega) c h with h | h
        · exact Or.inl h
        · exact Or.inr fun i hi => h i (by omega)
      · obtain ⟨⟨k, l⟩, -, rfl⟩ := Finset.mem_image.1 h
        right
        intro i hi
        rw [locate_val hd hr (hJ j (by omega)) hD]
        have h2 : 2 * halves D i ≤ halves D j := by
          obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
          induction a with
          | zero => exact halves_succ D j
          | succ a iha =>
            have := halves_succ D (j + 1 + a)
            have := iha (by omega)
            change 2 * halves D (j + 1 + a + 1) ≤ _
            omega
        omega
  intro j hj
  refine ⟨fun k k' l l' h => ?_, fun k l hc => ?_⟩
  · have h2 := congrArg Fin.val h
    simp only [locate_val hd hr (hJ j hj) hD] at h2
    exact pair_inj (by omega)
  · have h2 := pair_lt k l
    have h3 := slot_mul hr (hJ j hj)
    rcases h1 j hj.le _ hc with h | h
    · rw [locate_val hd hr (hJ j hj) hD] at h; omega
    · have := h j le_rfl
      rw [locate_val hd hr (hJ j hj) hD] at this
      omega

/-- The blocks are large enough. -/
lemma slot_ge {D J : ℕ} (hr : 0 < r) (hJ : 8 * r * 2 ^ J ≤ D) {j : ℕ} (hj : j < J) :
    r ≤ halves D j ∧ (D : ℝ) ≤ r * 2 ^ (j + 2) * slot D r j := by
  have h1 : 4 * r * 2 ^ (j + 1) ≤ D := by
    have : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right two_pos hj
    calc 4 * r * 2 ^ (j + 1) ≤ 8 * r * 2 ^ J := Nat.mul_le_mul (by omega) this
      _ ≤ D := hJ
  have h2 : 4 * r ≤ halves D j := (Nat.le_div_iff_mul_le (by positivity)).2 h1
  have h3 : 4 ≤ halves D j / r := (Nat.le_div_iff_mul_le hr).2 h2
  refine ⟨by omega, ?_⟩
  have h4 : D < (halves D j + 1) * 2 ^ (j + 1) := by
    unfold halves; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ D (by positivity)
  have h5 : halves D j < (halves D j / r + 1) * r := by
    rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hr
  have h6 : D ≤ r * 2 ^ (j + 2) * slot D r j := by
    have h7 : halves D j / r = slot D r j + 1 := by unfold slot; omega
    have h8 : 3 ≤ slot D r j := by unfold slot; omega
    rw [h7] at h5
    have h9 : halves D j + 1 ≤ (slot D r j + 2) * r := h5
    calc D ≤ (halves D j + 1) * 2 ^ (j + 1) := h4.le
      _ ≤ (slot D r j + 2) * r * 2 ^ (j + 1) := Nat.mul_le_mul_right _ h9
      _ ≤ (2 * slot D r j) * r * 2 ^ (j + 1) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by rw [pow_succ 2 (j + 1)]; ring
  exact_mod_cast h6

end Band
