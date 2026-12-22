import FullNear
import Phase

/-! The corrections of a phase move the frame by a small distance, and every stage has its own
radius. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

variable {n d r m : ℕ}

lemma next_move {e : Fin r → Fin (m + 1) → Fin d}
    (he : ∀ k k' l l', e k l = e k' l' → k = k' ∧ l = l') {θ s : ℝ} (hs : 0 ≤ s) (hs1 : s ^ 2 ≤ 1)
    {x : State n d r} (hx : Frame x.1) (X : Mat n d) :
    ‖(next e θ s x X).1 - x.1‖ ≤ 2 * √r * s := by
  have h1 : s ≤ 1 := by nlinarith
  have hc : 1 - s ≤ √(1 - s ^ 2) := by
    refine le_sqrt_of_sq_le ?_
    nlinarith
  have hc1 : √(1 - s ^ 2) ≤ 1 := sqrt_le_one.2 (by linarith [sq_nonneg s])
  have e1 : (next e θ s x X).1 - x.1 = (√(1 - s ^ 2) - 1) • x.1 +
      piece e s (wish θ s x) (Xᵀ * wish θ s x) := by
    simp only [next, sub_smul, one_smul]; abel
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [piece_norm he hs, norm_smul, norm_eq_abs, abs_of_nonpos (by linarith), frame_norm hx]
  have h2 : -(√(1 - s ^ 2) - 1) * √r ≤ s * √r :=
    mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  linarith

variable {F : Mat n d → State n d r} {S : Finset (Fin d)}

/-- Correction `j` of a phase. -/
lemma phase_succ (hd : 0 < d) (o D k : ℕ) (t₀ τ L : ℝ) (j : ℕ) (X : Mat n d) :
    phase F hd o D k t₀ τ L (j + 1) X = next (locate hd o D r j) (level t₀ τ j + rise τ j / 2)
      (stretch L k j) (phase F hd o D k t₀ τ L j X) X := rfl

lemma stretch_le {L B : ℝ} {k j : ℕ} (hB : 0 < B) (hT : B * 8 ^ j ≤ tower (k + j)) :
    stretch L k j ≤ √L / B * (1 / 2) ^ j := by
  have hT0 := tower_pos (k + j)
  rw [stretch, sqrt_mul' _ (by positivity), div_le_iff₀ hT0]
  have h1 : √((2 : ℝ) ^ j) ≤ 4 ^ j := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h2 : (1 / 2 : ℝ) ^ j * 8 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
  calc √L * √(2 ^ j) ≤ √L * 4 ^ j := by gcongr
    _ = √L / B * (1 / 2) ^ j * (B * 8 ^ j) := by rw [← h2]; field_simp
    _ ≤ _ := by gcongr

/-- The corrections after the first `j` move the frame by a small distance. -/
theorem phase_move (hd : 0 < d) (hr : 0 < r) {o D J k : ℕ} (hSo : ∀ c ∈ S, (c : ℕ) < o)
    (hD : o + D ≤ d) (hJ : 8 * r * 2 ^ J ≤ D) {t₀ τ L M B : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (hM : 1 ≤ M) (hB1 : 5 ≤ B) (hB2 : 3 * M * L ≤ B) (hB3 : 768 * L ≤ B * τ ^ 2)
    (hT : ∀ j < J, B * 8 ^ j ≤ tower (k + j)) {X : Mat n d} (h1 : Frame (F X).1)
    (h2 : (F X).2.1 = X * (F X).1) (h3 : ∀ c, c ∉ S → ∀ k, (F X).1 c k = 0) {j i : ℕ}
    (hi : j + i ≤ J) : ‖(phase F hd o D k t₀ τ L (j + i) X).1 - (phase F hd o D k t₀ τ L j X).1‖ ≤
      4 * √r * (√L / B) * ((1 / 2) ^ j - (1 / 2) ^ (j + i)) := by
  have hdis := locate_new hd hr hD (fun j hj => (slot_ge hr hJ hj).1) hSo
  have hs1 : ∀ j < J, stretch L k j ^ 2 ≤ 1 := fun j hj =>
    (sizes hL hM hτ hB1 hB2 hB3 (hT j hj)).2.2.1
  induction i with
  | zero => simp
  | succ i ih =>
    have hj : j + i < J := by omega
    have h4 := (chain_frame (θ := fun j => level t₀ τ j + rise τ j / 2) hdis hs1 h1 h2 h3
      hj.le).1
    have h5 := next_move (hdis (j + i) hj).1 (θ := level t₀ τ (j + i) + rise τ (j + i) / 2)
      (sizes hL hM hτ hB1 hB2 hB3 (hT _ hj)).2.1.le (hs1 _ hj) h4 X
    have h6 := stretch_le (L := L) (by linarith : 0 < B) (hT _ hj)
    rw [← add_assoc, phase_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (phase F hd o D k t₀ τ L (j + i) X).1 _).trans ?_
    have h7 : 2 * √r * stretch L k (j + i) ≤ 2 * √r * (√L / B * (1 / 2) ^ (j + i)) := by gcongr
    have h8 : (1 / 2 : ℝ) ^ (j + i + 1) = (1 / 2) ^ (j + i) / 2 := by rw [pow_succ]; ring
    rw [h8]
    have h9 := ih (by omega)
    have h10 : ‖(next (locate hd o D r (j + i)) (level t₀ τ (j + i) + rise τ (j + i) / 2)
        (stretch L k (j + i)) (phase F hd o D k t₀ τ L (j + i) X) X).1 -
          (phase F hd o D k t₀ τ L (j + i) X).1‖ ≤ 2 * √r * (√L / B * (1 / 2) ^ (j + i)) :=
      h5.trans h7
    linarith

/-- The state of a phase stays near its targets, with the radius of its stage. -/
theorem phase_near (hF : Measurable F)
    (hS : ∀ X X' : Mat n d, (∀ i, ∀ j ∈ S, X i j = X' i j) → F X = F X') (hd : 0 < d) (hr : 0 < r)
    {o D J k : ℕ} (hSo : ∀ c ∈ S, (c : ℕ) < o) (hD : o + D ≤ d) (hJ : 8 * r * 2 ^ J ≤ D)
    {t₀ τ L M B : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (ht₁ : t₀ + τ ≤ 1) (hL : 0 < L) (hM : 1 ≤ M)
    (hLn : 16 * n * r ≤ L * (ratio * D)) (hB1 : 5 ≤ B) (hB2 : 3 * M * L ≤ B)
    (hB3 : 768 * L ≤ B * τ ^ 2) (hT : ∀ j < J, B * 8 ^ j ≤ tower (k + j)) :
    gmat (Fin n) (Fin d) {X | ¬ Near (level t₀ τ J) (err k J) M (phase F hd o D k t₀ τ L J X)} ≤
        gmat (Fin n) (Fin d) {X | ¬ Near t₀ (err k 0) M (F X)} + loss n r D k J τ L ∧
      ∀ j < J, 4 * n * err k j ^ 2 ≤ stretch L k j ^ 2 * (ratio * slot D r j) := by
  have hsize : ∀ j < J, 4 * n * err k j ^ 2 ≤ stretch L k j ^ 2 * (ratio * slot D r j) := by
    intro j hj
    obtain ⟨h2, h3, h4, h5, -, h6⟩ := sizes hL hM hτ hB1 hB2 hB3 (hT j hj)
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
      _ = _ := by ring
  refine ⟨?_, hsize⟩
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
      exact ⟨h7.le, inv_le_one_of_one_le₀ (by linarith), h3, h4, h5, hsize j hj⟩)
  rw [level_zero] at h1
  refine h1.trans (add_le_add le_rfl (le_of_eq ?_))
  unfold loss
  exact Finset.sum_congr rfl fun j _ => by rw [err_succ]

end Band
