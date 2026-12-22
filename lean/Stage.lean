import Renew
import Columns
import Pursue

/-! One correction of a frame with fresh columns, for all columns of the projected array, and a
sequence of such corrections. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal
namespace Band
open Access Access.Exposure

variable {n d r m : ℕ}

/-- A frame, its projected rows and their targets. -/
abbrev State (n d r : ℕ) := Mat d r × Mat n r × Mat n r

/-- The displacement which is requested from the fresh columns. -/
def wish (θ s : ℝ) (x : State n d r) : Mat n r :=
  fun i k => -shrink θ (√(1 - s ^ 2) * x.2.1 i k - x.2.2 i k)

/-- The new entries of column `k` of the frame, on its own block of fresh columns. -/
def entry (e : Fin r → Fin (m + 1) → Fin d) (s : ℝ) (E : Mat n r) (G : Mat d r) (k : Fin r) :
    Fin (m + 1) → ℝ := full s (∑ i, E i k ^ 2) fun l => G (e k l) k

/-- The new part of the frame. -/
def piece (e : Fin r → Fin (m + 1) → Fin d) (s : ℝ) (E : Mat n r) (G : Mat d r) : Mat d r :=
  fun c k => ∑ l, if e k l = c then entry e s E G k l else 0

/-- One correction. -/
def next (e : Fin r → Fin (m + 1) → Fin d) (θ s : ℝ) (x : State n d r) (X : Mat n d) :
    State n d r :=
  (√(1 - s ^ 2) • x.1 + piece e s (wish θ s x) (Xᵀ * wish θ s x),
    √(1 - s ^ 2) • x.2.1 + X * piece e s (wish θ s x) (Xᵀ * wish θ s x), x.2.2)

section algebra
variable (e : Fin r → Fin (m + 1) → Fin d) (s : ℝ) (E : Mat n r) (G : Mat d r)

lemma part_sum (g : Fin d → ℝ) (k : Fin r) :
    ∑ c, piece e s E G c k * g c = ∑ l, entry e s E G k l * g (e k l) := by
  simp only [piece, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp

lemma part_mul (X : Mat n d) (i : Fin n) (k : Fin r) :
    (X * piece e s E G) i k = (X.submatrix id (e k) *ᵥ entry e s E G k) i := by
  rw [Matrix.mul_apply]
  simp_rw [mul_comm (X i _)]
  rw [part_sum e s E G (fun c => X i c) k]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

lemma part_zero {c : Fin d} {k : Fin r} (h : ∀ l, e k l ≠ c) : piece e s E G c k = 0 :=
  Finset.sum_eq_zero fun l _ => if_neg (h l)

lemma part_gram (he : ∀ k k' l l', e k l = e k' l' → k = k' ∧ l = l') :
    (piece e s E G)ᵀ * piece e s E G = (s ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext k k'
  rw [Matrix.mul_apply]
  simp only [transpose_apply]
  rw [part_sum e s E G (fun c => piece e s E G c k') k, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases h : k = k'
  · subst h
    have h1 : ∀ l, piece e s E G (e k l) k = entry e s E G k l := by
      intro l
      rw [piece, Finset.sum_eq_single l]
      · simp
      · intro l' _ hl; exact if_neg fun h => hl (he _ _ _ _ h).2
      · simp
    simp only [h1, if_true, mul_one]
    have := full_sq s (∑ i, E i k ^ 2) fun l => G (e k l) k
    simpa [dotProduct, entry] using this
  · rw [if_neg h, mul_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [part_zero e s E G fun l' h' => h (he _ _ _ _ h').1.symm, mul_zero]

end algebra

/-- The correction keeps the frame exact. -/
lemma next_frame {e : Fin r → Fin (m + 1) → Fin d} {θ s : ℝ} (hs : s ^ 2 ≤ 1) {x : State n d r}
    (X : Mat n d) (hx : Frame x.1) (he : ∀ k k' l l', e k l = e k' l' → k = k' ∧ l = l')
    (h0 : ∀ k l k', x.1 (e k l) k' = 0) : Frame (next e θ s x X).1 := by
  set P := piece e s (wish θ s x) (Xᵀ * wish θ s x) with hP
  have h1 : Pᵀ * P = (s ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) := part_gram e s _ _ he
  have h2 : Pᵀ * x.1 = 0 := by
    ext k k'
    rw [Matrix.mul_apply]
    simp only [transpose_apply]
    rw [part_sum e s _ _ (fun c => x.1 c k') k]
    exact Finset.sum_eq_zero fun l _ => by rw [h0, mul_zero]
  have h3 : x.1ᵀ * P = 0 := by
    have := congrArg Matrix.transpose h2
    simpa using this
  have h4 : x.1ᵀ * x.1 = 1 := hx
  change (√(1 - s ^ 2) • x.1 + P)ᵀ * (√(1 - s ^ 2) • x.1 + P) = 1
  rw [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, h1, h2, h3, h4,
    smul_smul, Real.mul_self_sqrt (by linarith), smul_zero, add_zero, zero_add,
    ← add_smul]
  simp

lemma next_rows {e : Fin r → Fin (m + 1) → Fin d} {θ s : ℝ} {x : State n d r} {X : Mat n d}
    (hx : x.2.1 = X * x.1) : (next e θ s x X).2.1 = X * (next e θ s x X).1 := by
  simp only [next]
  rw [Matrix.mul_add, Matrix.mul_smul, hx]

lemma next_off {e : Fin r → Fin (m + 1) → Fin d} {θ s : ℝ} {x : State n d r} (X : Mat n d)
    {c : Fin d} (h : ∀ k l, e k l ≠ c) (hx : ∀ k, x.1 c k = 0) (k : Fin r) :
    (next e θ s x X).1 c k = 0 := by
  simp only [next, Matrix.add_apply, Matrix.smul_apply, hx, smul_zero, zero_add]
  exact part_zero e s _ _ (h k)

/-- Only the fresh columns matter. -/
lemma next_congr (e : Fin r → Fin (m + 1) → Fin d) (θ s : ℝ) (x : State n d r) {X X' : Mat n d}
    (h : ∀ i k l, X i (e k l) = X' i (e k l)) : next e θ s x X = next e θ s x X' := by
  have h1 : ∀ k, entry e s (wish θ s x) (Xᵀ * wish θ s x) k =
      entry e s (wish θ s x) (X'ᵀ * wish θ s x) k := by
    intro k
    unfold entry
    congr 1
    funext l
    simp only [Matrix.mul_apply, transpose_apply, h]
  have h2 : piece e s (wish θ s x) (Xᵀ * wish θ s x) = piece e s (wish θ s x) (X'ᵀ * wish θ s x) := by
    ext c k; simp only [piece, h1]
  have h3 : X * piece e s (wish θ s x) (Xᵀ * wish θ s x) =
      X' * piece e s (wish θ s x) (X'ᵀ * wish θ s x) := by
    ext i k
    rw [part_mul, part_mul, h1]
    simp only [mulVec, dotProduct, submatrix_apply, h, id]
  unfold next
  rw [h3, h2]

/-- The projected rows after a correction. -/
lemma next_entry (e : Fin r → Fin (m + 1) → Fin d) (θ s : ℝ) (x : State n d r) (X : Mat n d)
    (i : Fin n) (k : Fin r) : (next e θ s x X).2.1 i k = √(1 - s ^ 2) * x.2.1 i k +
      (X.submatrix id (e k) *ᵥ full s (∑ i, wish θ s x i k ^ 2)
        ((X.submatrix id (e k))ᵀ *ᵥ fun i => wish θ s x i k)) i := by
  simp only [next, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [part_mul]
  rfl

section measurability

lemma measurable_wish (θ s : ℝ) : Measurable (wish θ s : State n d r → Mat n r) := by
  refine measurable_matrix fun i k => ?_
  exact ((measurable_shrink θ).comp ((measurable_const.mul
    (measurable_entry (measurable_fst.comp measurable_snd) i k)).sub
      (measurable_entry (measurable_snd.comp measurable_snd) i k))).neg

lemma measurable_part {α : Type*} [MeasurableSpace α] (e : Fin r → Fin (m + 1) → Fin d) (s : ℝ)
    {E : α → Mat n r} {G : α → Mat d r} (hE : Measurable E) (hG : Measurable G) :
    Measurable fun x => piece e s (E x) (G x) := by
  have h1 : ∀ k, Measurable fun x => entry e s (E x) (G x) k := by
    intro k
    have h2 : Measurable fun x => ∑ i, E x i k ^ 2 :=
      Finset.measurable_fun_sum _ fun i _ => (measurable_entry hE i k).pow_const 2
    have h3 : Measurable fun x (l : Fin (m + 1)) => G x (e k l) k :=
      measurable_pi_iff.2 fun l => measurable_entry hG (e k l) k
    unfold entry
    exact measurable_full s h2 h3
  refine measurable_matrix fun c k => Finset.measurable_fun_sum _ fun l _ => ?_
  by_cases h : e k l = c
  · simp only [h, if_true]; exact measurable_pi_iff.1 (h1 k) l
  · simp only [h, if_false]; exact measurable_const

lemma measurable_step (e : Fin r → Fin (m + 1) → Fin d) (θ s : ℝ) :
    Measurable fun p : State n d r × Mat n d => piece e s (wish θ s p.1) (p.2ᵀ * wish θ s p.1) := by
  have h1 : Measurable fun p : State n d r × Mat n d => wish θ s p.1 :=
    (measurable_wish θ s).comp measurable_fst
  have h2 : Measurable fun p : State n d r × Mat n d => p.2ᵀ := measurable_mtrans measurable_snd
  have h3 : Measurable fun p : State n d r × Mat n d => p.2ᵀ * wish θ s p.1 := measurable_mmul h2 h1
  exact measurable_part e s h1 h3

lemma measurable_next (e : Fin r → Fin (m + 1) → Fin d) (θ s : ℝ) :
    Measurable fun p : State n d r × Mat n d => next e θ s p.1 p.2 := by
  have h2 := measurable_step (n := n) e θ s
  have h3 : Measurable fun p : State n d r × Mat n d => √(1 - s ^ 2) • p.1.1 :=
    measurable_smulm (measurable_fst.comp measurable_fst) _
  have h4 : Measurable fun p : State n d r × Mat n d => √(1 - s ^ 2) • p.1.2.1 :=
    measurable_smulm (measurable_fst.comp (measurable_snd.comp measurable_fst)) _
  have h5 : Measurable fun p : State n d r × Mat n d => p.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have h6 : Measurable fun p : State n d r × Mat n d =>
      p.2 * piece e s (wish θ s p.1) (p.2ᵀ * wish θ s p.1) := measurable_mmul measurable_snd h2
  unfold next
  exact (measurable_madd h3 h2).prodMk ((measurable_madd h4 h6).prodMk h5)

end measurability

end Band
