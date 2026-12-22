import Thinning

/-! Rows that stay near a prescribed point through all blocks of adaptive requests, for fixed
coefficients of the returned direction. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal

namespace Band

open Access Access.Exposure

variable {n d : ℕ}

/-- The requests of block `j`. -/
def block (W j : ℕ) : Finset ℕ := Finset.Ico (j * W) ((j + 1) * W)

lemma sum_blocks {A : Type*} [AddCommMonoid A] (W M : ℕ) (f : ℕ → A) :
    ∑ j ∈ Finset.range M, ∑ k ∈ block W j, f k = ∑ k ∈ Finset.range (M * W), f k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, block, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (Nat.mul_le_mul_right W (Nat.le_succ M))]

lemma block_le (W : ℕ) {M j : ℕ} (hj : j < M) (c : ℕ → ℝ) :
    ∑ k ∈ block W j, c k ^ 2 ≤ ∑ k ∈ Finset.range (M * W), c k ^ 2 := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
  exact Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le (Nat.mul_le_mul_right W hj))

section
variable (q : ℕ → Query (Fin n) (Fin d)) (W : ℕ) (c : ℕ → ℝ) (z ρ : ℝ)

/-- The contribution of a block to a row, minus its share of the target. -/
def share (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (j : ℕ) (i : Fin n) : ℝ :=
  (∑ k ∈ block W j, c k • ((ξ k).2 + √d • lft q ξ k)) i - z * ∑ k ∈ block W j, c k ^ 2

open Classical in
/-- The rows with all contributions near their targets before block `j`. -/
def alive (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ l < j, |share q W c z ξ l i| ≤ ρ / 2 ^ (l + 1)

/-- The shift of a block. -/
def shift (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (j : ℕ) (i : Fin n) : ℝ :=
  √d * (∑ k ∈ block W j, c k • lft q ξ k) i - z * ∑ k ∈ block W j, c k ^ 2

lemma share_eq (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (j : ℕ) (i : Fin n) :
    share q W c z ξ j i = (∑ k ∈ block W j, c k • (ξ k).2) i + shift q W c z ξ j i := by
  have h : ∑ k ∈ block W j, c k • ((ξ k).2 + √(d : ℝ) • lft q ξ k) =
      ∑ k ∈ block W j, c k • (ξ k).2 + √d • ∑ k ∈ block W j, c k • lft q ξ k := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_add, smul_comm (c k) √(d : ℝ)]
  rw [share, h, shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma share_congr {ξ ζ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} {j : ℕ}
    (h : ∀ l < (j + 1) * W, ξ l = ζ l) : share q W c z ξ j = share q W c z ζ j := by
  have e : ∑ k ∈ block W j, c k • ((ξ k).2 + √(d : ℝ) • lft q ξ k) =
      ∑ k ∈ block W j, c k • ((ζ k).2 + √(d : ℝ) • lft q ζ k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := (Finset.mem_Ico.1 hk).2
    rw [h k hk', lft_congr q fun l hl => h l (hl.trans hk')]
  funext i
  rw [share, share, e]

lemma alive_congr {ξ ζ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} {j : ℕ}
    (h : ∀ l < j * W, ξ l = ζ l) : alive q W c z ρ ξ j = alive q W c z ρ ζ j := by
  unfold alive
  refine Finset.filter_congr fun i _ => forall₂_congr fun l hl => ?_
  rw [share_congr q W c z fun k hk => h k (hk.trans_le (Nat.mul_le_mul_right W hl))]

open Classical in
lemma alive_succ (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (j : ℕ) :
    alive q W c z ρ ξ (j + 1) =
      (alive q W c z ρ ξ j).filter fun i => |share q W c z ξ j i| ≤ ρ / 2 ^ (j + 1) := by
  ext i
  simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · exact fun h => ⟨fun l hl => h l (Or.inl hl), h j (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ l (hl | rfl)
    · exact h1 l hl
    · exact h2

@[fun_prop] lemma measurable_share (j : ℕ) (i : Fin n) :
    Measurable fun ξ => share q W c z ξ j i := by
  have h : ∀ k, Measurable fun ξ => lft q ξ k i := fun k =>
    (measurable_pi_apply i).comp (measurable_lft q k)
  simp only [share, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  fun_prop

@[fun_prop] lemma measurable_alive (j : ℕ) :
    Measurable fun ξ => ((alive q W c z ρ ξ j).card : ℝ) := by
  classical
  simp only [alive, Finset.card_filter]
  push_cast
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    measurableSet_le (by fun_prop) measurable_const

variable {q W c z ρ}

/-- The total squared shift of a block. -/
lemma shift_energy {D : ℝ} (hD : (d : ℝ) ≤ D * n) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (j : ℕ)
    (hc : ∑ k ∈ block W j, c k ^ 2 ≤ 1) :
    ∑ i, shift q W c z ξ j i ^ 2 ≤ (∑ k ∈ block W j, c k ^ 2) * ((2 * D + 2 * z ^ 2) * n) := by
  set v := ∑ k ∈ block W j, c k ^ 2 with hv
  set x := ∑ k ∈ block W j, c k • lft q ξ k with hx
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ i, x i ^ 2 ≤ v := by
    have h2 := (frame_lft q ξ).sq_sum_le (block W j) c
    rw [← hx, dotProduct] at h2
    refine le_trans (le_of_eq ?_) h2
    exact Finset.sum_congr rfl fun i _ => sq _
  have hd : √(d : ℝ) ^ 2 = d := sq_sqrt (Nat.cast_nonneg d)
  calc ∑ i, shift q W c z ξ j i ^ 2 ≤ ∑ i, (2 * d * x i ^ 2 + 2 * (z * v) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [shift, ← hx, ← hv]
        nlinarith [sq_nonneg (√(d : ℝ) * x i + z * v)]
    _ = 2 * d * ∑ i, x i ^ 2 + n * (2 * (z * v) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 * (D * n) * v + n * (2 * (z ^ 2 * v)) := by
        have h3 : (z * v) ^ 2 ≤ z ^ 2 * v := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg z)
        have h4 : 2 * (d : ℝ) * ∑ i, x i ^ 2 ≤ 2 * (D * n) * v := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          exact mul_le_mul (by linarith) h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
        have h5 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
        linarith
    _ = _ := by ring

/-- The number of surviving rows after one more block. -/
lemma alive_step {D p p' : ℝ} (hDp : 0 < D) (hD : (d : ℝ) ≤ D * n) (j : ℕ)
    (hq : Known q (j * W) ((j + 1) * W)) (hc : ∑ k ∈ block W j, c k ^ 2 ≤ 1) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hp : 0 < p)
    (hp' : p' ≤ p * (ρ / 2 ^ (j + 1) / 32) * exp (-(2 * (2 * D + 2 * z ^ 2) / p))) :
    noise (Fin n) (Fin d) {ξ | ((alive q W c z ρ ξ (j + 1)).card : ℝ) < n * p'} ≤
      noise (Fin n) (Fin d) {ξ | ((alive q W c z ρ ξ j).card : ℝ) < n * p} +
        ENNReal.ofReal (exp (-(n * p'))) := by
  classical
  set s : Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) := {ξ | n * p ≤ ((alive q W c z ρ ξ j).card : ℝ) ∧
    ((alive q W c z ρ ξ (j + 1)).card : ℝ) < n * p'} with hs
  have hsm : MeasurableSet s :=
    (measurableSet_le measurable_const (measurable_alive q W c z ρ j)).inter
      (measurableSet_lt (measurable_alive q W c z ρ (j + 1)) measurable_const)
  have h1 : {ξ | ((alive q W c z ρ ξ (j + 1)).card : ℝ) < n * p'} ⊆
      {ξ | ((alive q W c z ρ ξ j).card : ℝ) < n * p} ∪ s := by
    intro ξ hξ
    rcases lt_or_ge ((alive q W c z ρ ξ j).card : ℝ) (n * p) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hξ⟩
  refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  have hρj : 0 < ρ / 2 ^ (j + 1) := by positivity
  have hρj1 : ρ / 2 ^ (j + 1) ≤ 1 :=
    (div_le_self hρ.le (one_le_pow₀ one_le_two)).trans hρ1
  refine measure_glue_le _ (j * W) hsm fun ξ => ?_
  by_cases hbig : n * p ≤ ((alive q W c z ρ ξ j).card : ℝ)
  · refine (measure_mono fun ζ hζ => ?_).trans
      (keep_block (d := d) (block W j) c (alive q W c z ρ ξ j) (shift q W c z ξ j) hc
        (B := 2 * D + 2 * z ^ 2) (by positivity) (shift_energy hD ξ j hc) hp hbig hρj hρj1 hp')
    have h2 : ((alive q W c z ρ (glue (j * W) (ξ, ζ)) (j + 1)).card : ℝ) < n * p' := hζ.2
    have h3 : alive q W c z ρ (glue (j * W) (ξ, ζ)) j = alive q W c z ρ ξ j :=
      alive_congr q W c z ρ fun l hl => glue_lt hl _
    rw [alive_succ, h3] at h2
    have h4 : ∀ i, share q W c z (glue (j * W) (ξ, ζ)) j i =
        (∑ k ∈ block W j, c k • (ζ k).2) i + shift q W c z ξ j i := by
      intro i
      have e1 : ∑ k ∈ block W j, c k • (glue (j * W) (ξ, ζ) k).2 =
          ∑ k ∈ block W j, c k • (ζ k).2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [glue_ge (Finset.mem_Ico.1 hk).1]
      have e2 : ∑ k ∈ block W j, c k • lft q (glue (j * W) (ξ, ζ)) k =
          ∑ k ∈ block W j, c k • lft q ξ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hq (glue (j * W) (ξ, ζ)) ξ (fun l hl => glue_lt hl _) k (Finset.mem_Ico.1 hk).2]
      rw [share_eq, e1, shift, e2, shift]
    simp only [h4] at h2
    exact h2
  · refine (le_of_eq ?_).trans zero_le
    convert measure_empty (μ := Measure.infinitePi fun _ : ℕ => (gv (Fin d)).prod (gv (Fin n)))
    refine Set.eq_empty_iff_forall_notMem.2 fun ζ hζ => hbig ?_
    have h2 := hζ.1
    rwa [alive_congr q W c z ρ (ζ := ξ) fun l hl => glue_lt hl _] at h2

/-- Many rows survive all blocks. -/
theorem alive_prob {D P : ℝ} (hDp : 0 < D) (hD : (d : ℝ) ≤ D * n) {M : ℕ}
    (hq : ∀ j < M, Known q (j * W) ((j + 1) * W))
    (hc : ∑ k ∈ Finset.range (M * W), c k ^ 2 ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (p : ℕ → ℝ)
    (h0 : p 0 = 1) (hp : ∀ j ≤ M, 0 < p j) (hP : ∀ j ≤ M, P ≤ p j)
    (hs : ∀ j < M, p (j + 1) ≤
      p j * (ρ / 2 ^ (j + 1) / 32) * exp (-(2 * (2 * D + 2 * z ^ 2) / p j))) :
    ∀ j ≤ M, noise (Fin n) (Fin d) {ξ | ((alive q W c z ρ ξ j).card : ℝ) < n * p j} ≤
      j * ENNReal.ofReal (exp (-(n * P))) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine (le_of_eq ?_).trans zero_le
    convert measure_empty (μ := noise (Fin n) (Fin d))
    refine Set.eq_empty_iff_forall_notMem.2 fun ξ hξ => ?_
    have h1 : ((alive q W c z ρ ξ 0).card : ℝ) < n * p 0 := hξ
    simp [alive, h0] at h1
  | succ j ih =>
    intro hj
    refine (alive_step hDp hD j (hq j hj) ((block_le W hj c).trans hc) hρ hρ1 (hp j (by omega))
      (hs j hj)).trans ?_
    push_cast
    rw [add_mul, one_mul]
    refine add_le_add (ih (by omega)) (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg ?_)))
    exact mul_le_mul_of_nonneg_left (hP _ hj) (Nat.cast_nonneg n)

/-- A surviving row ends near the target. -/
lemma alive_near (hρ : 0 < ρ) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) {M : ℕ} {i : Fin n}
    (hi : i ∈ alive q W c z ρ ξ M) :
    |(∑ k ∈ Finset.range (M * W), c k • ((ξ k).2 + √d • lft q ξ k)) i -
      z * ∑ k ∈ Finset.range (M * W), c k ^ 2| ≤ ρ := by
  classical
  have h1 := (Finset.mem_filter.1 hi).2
  have h2 : (∑ k ∈ Finset.range (M * W), c k • ((ξ k).2 + √d • lft q ξ k)) i -
      z * ∑ k ∈ Finset.range (M * W), c k ^ 2 = ∑ j ∈ Finset.range M, share q W c z ξ j i := by
    simp only [share]
    rw [← sum_blocks, ← sum_blocks, Finset.sum_sub_distrib, Finset.sum_apply, Finset.mul_sum]
  have h3 : ∀ M : ℕ, ∑ j ∈ Finset.range M, ρ / 2 ^ (j + 1) = ρ - ρ / 2 ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
  rw [h2]
  calc _ ≤ ∑ j ∈ Finset.range M, |share q W c z ξ j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range M, ρ / 2 ^ (j + 1) :=
        Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 hj)
    _ = ρ - ρ / 2 ^ M := h3 M
    _ ≤ ρ := by linarith [show 0 < ρ / 2 ^ M by positivity]

end

end Band
