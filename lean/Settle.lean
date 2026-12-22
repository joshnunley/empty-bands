import RowCorrection
import Learn

/-! A fixed number of corrections on the original matrix. The error outside a small ball in every row
falls by a fixed factor in each round. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix Module
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- The residual scales. -/
lemma resid_scale {n r : ℕ} {c : ℝ} (hc : 0 < c) (a : ℝ) (V : Mat n r) :
    resid (c * a) (c • V) = c • resid a V := by
  ext i j
  have h1 : √(∑ k, (c • V) i k ^ 2) = c * √(∑ k, V i k ^ 2) := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  change max 0 (1 - c * a / √(∑ k, (c • V) i k ^ 2)) * (c * V i j) =
    c * (max 0 (1 - a / √(∑ k, V i k ^ 2)) * V i j)
  rw [h1, mul_div_mul_left _ _ hc.ne']
  ring

/-- An entry outside a larger interval is at most the length of the row outside the ball. -/
lemma entry_resid {n r : ℕ} {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (V : Mat n r) (j : Fin r) :
    ∑ i, shrink t (V i j) ^ 2 ≤ ‖resid a V‖ ^ 2 := by
  rw [norm_rows]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : |V i j| ≤ ‖row V i‖ := by
    have := EuclideanSpace.norm_sq_eq (row V i)
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [this]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun j => ‖row V i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [← sq_abs, ← Real.norm_eq_abs, row_resid, norm_shrink (ha.trans hat), norm_shrink ha]
  refine pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl ?_) 2
  rw [Real.norm_eq_abs]; linarith

/-- Corrections with known targets cost one round each. -/
lemma learn_correct {n d r w m : ℕ} (hr : r ≤ w) {Q : Mat n d → Mat d r} {Y : Mat n d → Mat n r}
    (h : Learn w m fun X => (Q X, Y X)) (a γ : ℝ) (j : ℕ) :
    Learn w (m + j) fun X => (correct X (Y X) a γ (Q X) j, Y X) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have h1 := ih.round hr (φ := fun p : Mat d r × Mat n r => p.1) measurable_fst
      (ψ := fun p : (Mat d r × Mat n r) × Mat n r =>
        (√(n : ℝ))⁻¹ • ask (a / √n) ((√(n : ℝ))⁻¹ • p.1.2) ((√(n : ℝ))⁻¹ • p.2))
      (measurable_smulm (measurable_resid (measurable_msub (measurable_smulm measurable_snd _)
        (measurable_smulm (measurable_snd.comp measurable_fst) _)) _) _)
    have h2 := h1.map (φ := fun p : (Mat d r × Mat n r) × Mat n r × Mat d r =>
        (fix γ p.1.1 p.2.2, p.1.2))
      ((measurable_fix (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_snd) γ).prodMk (measurable_snd.comp measurable_fst))
    have e : ∀ X : Mat n d, correct X (Y X) a γ (Q X) (j + 1) =
        fix γ (correct X (Y X) a γ (Q X) j) (Xᵀ * ((√(n : ℝ))⁻¹ • ask (a / √n)
          ((√(n : ℝ))⁻¹ • Y X) ((√(n : ℝ))⁻¹ • (X * correct X (Y X) a γ (Q X) j)))) := by
      intro X
      rw [correct, patch, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      rfl
    simp only [e]
    exact h2

end Band
