import Rows
import Geometry

/-! Columns of a Gaussian matrix which have not been used stay Gaussian given everything computed
from the others. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
namespace Band
open Access Access.Exposure

variable {n d k : ℕ}

/-- Selected coordinates of a Gaussian vector. -/
lemma gv_sel {J A : Type*} [Fintype J] [Fintype A] {e : A → J} (he : Function.Injective e) :
    (gv J).map (fun x a => x (e a)) = gv A := by
  have h1 : iIndepFun (fun (j : J) (x : J → ℝ) => x j) (gv J) :=
    iIndepFun_pi (μ := fun _ : J => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id.aemeasurable
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map
    fun a => (measurable_pi_apply (e a)).aemeasurable).1 (h1.precomp he)
  rw [h2]
  have h3 : ∀ j : J, (gv J).map (fun x => x j) = gaussianReal 0 1 := fun j =>
    (measurePreserving_eval (fun _ : J => gaussianReal 0 1) j).map_eq
  simp only [h3]
  rfl

/-- Selected columns of a Gaussian matrix. -/
lemma gmat_sel {e : Fin k → Fin d} (he : Function.Injective e) :
    (gmat (Fin n) (Fin d)).map (fun X => X.submatrix id e) = gmat (Fin n) (Fin k) := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => gv (Fin d))
    (f := fun _ x a => x (e a)) fun _ => (by fun_prop : Measurable _).aemeasurable
  simp only [gv_sel he] at h
  exact h

/-- The columns of a Gaussian matrix are independent. -/
lemma columns_indep : iIndepFun (fun (j : Fin d) (X : Mat n d) (i : Fin n) => X i j)
    (gmat (Fin n) (Fin d)) := by
  have hm : ∀ j : Fin d, Measurable fun (X : Mat n d) (i : Fin n) => X i j := fun j =>
    measurable_pi_iff.2 fun i => measurable_entry measurable_id i j
  refine (iIndepFun_iff_map_fun_eq_pi_map fun j => (hm j).aemeasurable).2 ?_
  have h1 : (gmat (Fin n) (Fin d)).map (fun X j i => X i j) = gm (Fin d) (Fin n) :=
    gm_swap (Fin n) (Fin d)
  have h2 : ∀ j : Fin d, (gmat (Fin n) (Fin d)).map (fun X i => X i j) = gv (Fin n) := by
    intro j
    have h3 : (fun (X : Mat n d) (i : Fin n) => X i j) =
        (fun Y : Fin d → Fin n → ℝ => Y j) ∘ fun (X : Mat n d) j i => X i j := rfl
    rw [h3, ← Measure.map_map (measurable_pi_apply j) (measurable_pi_iff.2 hm), h1]
    exact (measurePreserving_eval (fun _ : Fin d => gv (Fin n)) j).map_eq
  simp only [h2]
  exact h1

/-- What holds with small failure probability for every fixed value of the past also holds for the
random one, if the past is computed from other columns. -/
theorem fresh_bound {α : Type*} [MeasurableSpace α] {S : Finset (Fin d)} {f : Mat n d → α}
    (hf : Measurable f) (hS : ∀ X X' : Mat n d, (∀ i, ∀ j ∈ S, X i j = X' i j) → f X = f X')
    {e : Fin k → Fin d} (he : Function.Injective e) (hd : ∀ a, e a ∉ S)
    {B : Set (α × Mat n k)} (hB : MeasurableSet B) {p : ℝ≥0∞}
    (hp : ∀ a, gmat (Fin n) (Fin k) {Z | (a, Z) ∈ B} ≤ p) :
    gmat (Fin n) (Fin d) {X | (f X, X.submatrix id e) ∈ B} ≤ p := by
  classical
  set T : Finset (Fin d) := Finset.univ.image e with hT
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro j hj h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
    exact hd a hj
  have hm : ∀ j : Fin d, Measurable fun (X : Mat n d) (i : Fin n) => X i j := fun j =>
    measurable_pi_iff.2 fun i => measurable_entry measurable_id i j
  have h1 := (columns_indep (n := n) (d := d)).indepFun_finset S T hdis hm
  let F : (S → Fin n → ℝ) → α := fun x => f fun i j => if h : j ∈ S then x ⟨j, h⟩ i else 0
  have hF : Measurable F := by
    refine hf.comp (measurable_matrix fun i j => ?_)
    by_cases h : j ∈ S
    · simp only [h, dite_true]; fun_prop
    · simp only [h, dite_false]; exact measurable_const
  let G : (T → Fin n → ℝ) → Mat n k := fun x i a =>
    x ⟨e a, Finset.mem_image_of_mem e (Finset.mem_univ a)⟩ i
  have hG : Measurable G := measurable_matrix fun i a => by fun_prop
  have h2 : IndepFun f (fun X : Mat n d => X.submatrix id e) (gmat (Fin n) (Fin d)) := by
    have h3 := h1.comp hF hG
    have e1 : F ∘ (fun (X : Mat n d) (j : S) (i : Fin n) => X i j) = f := by
      funext X
      refine hS _ _ fun i j hj => ?_
      simp [hj]
    have e2 : G ∘ (fun (X : Mat n d) (j : T) (i : Fin n) => X i j) =
        fun X : Mat n d => X.submatrix id e := rfl
    rw [e1, e2] at h3
    exact h3
  have hg : Measurable fun X : Mat n d => X.submatrix id e :=
    measurable_matrix fun i a => measurable_entry measurable_id _ _
  have h4 := h2.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  rw [gmat_sel he] at h4
  have h5 : gmat (Fin n) (Fin d) {X | (f X, X.submatrix id e) ∈ B} =
      ((gmat (Fin n) (Fin d)).map f).prod (gmat (Fin n) (Fin k)) B := by
    rw [← h4, Measure.map_apply (hf.prodMk hg) hB]
    rfl
  have := Measure.isProbabilityMeasure_map (μ := gmat (Fin n) (Fin d)) hf.aemeasurable
  rw [h5, Measure.prod_apply hB]
  calc ∫⁻ a, gmat (Fin n) (Fin k) (Prod.mk a ⁻¹' B) ∂((gmat (Fin n) (Fin d)).map f)
      ≤ ∫⁻ _, p ∂((gmat (Fin n) (Fin d)).map f) := lintegral_mono fun a => hp a
    _ = p := by rw [lintegral_const, measure_univ, mul_one]

end Band
