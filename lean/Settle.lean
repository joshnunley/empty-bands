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

/-- The corrections of Lemma 4 reduce the error by a fixed factor in each step. -/
theorem settle {L c η₀ : ℝ} (hc : 0 < c) (hcL : c ≤ L) (hη₀ : 0 < η₀) {a η : ℝ} (ha : 0 < a)
    (hη : 0 < η) : ∃ δ γ q : ℝ, 0 < δ ∧ 0 < γ ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ (n d r : ℕ) (X : Mat n d) (Y : Mat n r) (Q : Mat d r), 0 < n →
        Tame ((√n)⁻¹ • X) L c (η₀ * n) → Frame Q →
        (∀ I : Finset (Fin n), (I.card : ℝ) ≤ η * n →
          ∑ i ∈ I, ∑ j, Y i j ^ 2 ≤ (c / 4) ^ 2 * n) →
        ‖X * Q - Y‖ ≤ δ * √n → ∀ k : ℕ, Frame (correct X Y a γ Q k) ∧
          ‖resid a (X * correct X Y a γ Q k - Y)‖ ≤ q ^ k * (δ * √n) := by
  have hL : 0 < L := hc.trans_le hcL
  set η' := min η η₀ with hη'
  have hη'0 : 0 < η' := lt_min hη hη₀
  set s := min (min 1 (c / 4)) (a * √η') with hs
  have hs0 : 0 < s := lt_min (lt_min one_pos (by positivity)) (by positivity)
  set γ := 1 / (2 * L + 4 * L ^ 2) with hγ
  have hγ0 : 0 < γ := by positivity
  set δ := s / (1 + 16 * L ^ 2 / c ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hγ1 : γ * (2 * L + 4 * L ^ 2) ≤ 1 := by
    rw [hγ, one_div, inv_mul_cancel₀ (by positivity)]
  have hγc : 0 < γ * c ^ 2 := by positivity
  have hγc1 : γ * c ^ 2 ≤ 1 := by
    calc γ * c ^ 2 ≤ γ * (2 * L + 4 * L ^ 2) := by
          gcongr
          have : c ^ 2 ≤ L ^ 2 := by gcongr
          nlinarith
      _ ≤ 1 := hγ1
  refine ⟨δ, γ, 1 - γ * c ^ 2 / 8, hδ0, hγ0, by linarith, by linarith,
    fun n d r X Y Q hn hX hQ hY hstart k => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hin : 0 < (√(n : ℝ))⁻¹ := inv_pos.2 hsn
  have hA : Tame ((√n)⁻¹ • X) L c (η' * n) :=
    hX.mono (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le)
  have hscale : ∀ R : Mat d r, (√n)⁻¹ • X * R - (√n)⁻¹ • Y = (√n)⁻¹ • (X * R - Y) := by
    intro R; rw [Matrix.smul_mul, smul_sub]
  have hnorm : ∀ M : Mat n r, ‖(√(n : ℝ))⁻¹ • M‖ = ‖M‖ / √n := by
    intro M
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, div_eq_inv_mul]
  have hstart' : ‖(√n)⁻¹ • X * Q - (√n)⁻¹ • Y‖ ≤ δ := by
    rw [hscale, hnorm, div_le_iff₀ hsn]; exact hstart
  have hy : ∀ I : Finset (Fin n), (I.card : ℝ) ≤ η' * n →
      ∑ i ∈ I, ∑ j, ((√n)⁻¹ • Y) i j ^ 2 ≤ (c / 4) ^ 2 := by
    intro I hI
    have h1 := hY I (hI.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le))
    have h2 : ∑ i ∈ I, ∑ j, ((√n)⁻¹ • Y) i j ^ 2 = (n : ℝ)⁻¹ * ∑ i ∈ I, ∑ j, Y i j ^ 2 := by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hn'.le,
        Finset.mul_sum]
    rw [h2, inv_mul_le_iff₀ hn']; linarith
  obtain ⟨h1, -, h3⟩ := patch_all (y := (√n)⁻¹ • Y) (Q := Q) (s := s) (c₀ := c / 4) hA hc hcL
    (τ := a / √n) (by positivity) hγ0 hγ1 hQ hy (by positivity)
    ((min_le_left _ _).trans (min_le_left _ _)) (by
      have h4 : s ^ 2 ≤ (a * √η') ^ 2 := pow_le_pow_left₀ hs0.le (min_le_right _ _) 2
      refine h4.trans (le_of_eq ?_)
      rw [mul_pow, div_pow, Real.sq_sqrt hη'0.le, Real.sq_sqrt hn'.le]; field_simp)
    (by have := (min_le_left (min 1 (c / 4)) (a * √η')).trans (min_le_right _ _); linarith)
    (by
      calc _ ≤ (1 + 16 * L ^ 2 / c ^ 2) * (s / (1 + 16 * L ^ 2 / c ^ 2)) := by gcongr
        _ = s := by field_simp) k
  refine ⟨h1, ?_⟩
  have e1 : a / √(n : ℝ) = (√n)⁻¹ * a := div_eq_inv_mul _ _
  have h5 : ‖resid (a / √n) ((√n)⁻¹ • X * correct X Y a γ Q k - (√n)⁻¹ • Y)‖ ≤
      (1 - γ * c ^ 2 / 8) ^ k * δ :=
    h3.trans (mul_le_mul_of_nonneg_left hstart' (pow_nonneg (by linarith) k))
  rw [hscale, e1, resid_scale hin, hnorm, div_le_iff₀ hsn] at h5
  linarith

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
