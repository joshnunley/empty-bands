import RowEnergy
import Mathlib.Analysis.Convex.Birkhoff

/-! Lists of the same length can be matched by a permutation at the cost of an optimal coupling. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access Access.Exposure

section count
variable {E : Type*} [DecidableEq E] {n : ℕ}

/-- The number of times the value at `i` occurs in a list. -/
def times (B : Fin n → E) (i : Fin n) : ℝ := (Finset.univ.filter fun j => B j = B i).card

lemma times_pos (B : Fin n → E) (i : Fin n) : 0 < times B i := by
  have : 0 < (Finset.univ.filter fun j => B j = B i).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  unfold times
  exact_mod_cast this

lemma sum_times (B : Fin n → E) (f : E → ℝ) :
    ∑ j, f (B j) / times B j = ∑ v ∈ Finset.univ.image B, f v := by
  refine (Finset.sum_image' _ fun i _ => ?_).symm
  have h : ∀ j ∈ Finset.univ.filter (fun j => B j = B i), f (B j) / times B j =
      f (B i) / times B i := by
    intro j hj
    have h1 := (Finset.mem_filter.1 hj).2
    simp only [times, h1]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  change _ = times B i * _
  field_simp [(times_pos B i).ne']

end count

section match_lists
variable {n r : ℕ} [DecidableEq (Fin r → ℝ)]

lemma law_single {E : Type*} [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (b : Fin n → E) (i : Fin n) : ((unif n).map b).real {b i} = times b i / n := by
  have h1 : Measurable b := measurable_of_countable _
  have h2 : ((unif n).map b).real {b i} = (unif n).real {j | b j = b i} := by
    rw [measureReal_def, Measure.map_apply h1 (measurableSet_singleton _)]
    rfl
  have h3 := integral_unif (n := n) (fun j => if b j = b i then (1 : ℝ) else 0)
  have h4 : ∫ j, (if b j = b i then (1 : ℝ) else 0) ∂unif n = (unif n).real {j | b j = b i} := by
    rw [← integral_indicator_one (Set.toFinite _).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun j => ?_)
    simp [Set.indicator_apply]
  rw [h2, ← h4, h3, times, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    nsmul_eq_mul, mul_one, div_eq_inv_mul]

lemma rowLaw_single (B : Mat n r) (i : Fin n) :
    (rowLaw B).real {B i} = times (fun j => B j) i / n := law_single (fun j => B j) i

lemma rowLaw_range (B : Mat n r) :
    rowLaw B (↑(Finset.univ.image fun j => B j) : Set (Fin r → ℝ))ᶜ = 0 := by
  have h1 : Measurable fun j : Fin n => B j := measurable_of_countable _
  rw [rowLaw, Measure.map_apply h1 (Finset.measurableSet _).compl]
  convert measure_empty (μ := unif n)
  ext j
  simp

variable {γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))} {A B : Mat n r}

/-- The mass of a pair of values, shared equally among the pairs of positions with these values. -/
def spread (γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))) (A B : Mat n r) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => n * (γ.real {(A i, B j)} / times (fun j => B j) j) / times (fun i => A i) i

lemma spread_symm : spread (γ.map Prod.swap) B A = (spread γ A B)ᵀ := by
  ext i j
  have h : (γ.map Prod.swap).real {(B i, A j)} = γ.real {(A j, B i)} := by
    rw [measureReal_def, Measure.map_apply measurable_swap (measurableSet_singleton _)]
    congr 2
    ext p
    simp [Prod.ext_iff, and_comm]
  rw [transpose_apply, spread, spread, h]
  ring

lemma spread_row (hn : 0 < n) [IsProbabilityMeasure γ] (h1 : γ.map Prod.fst = rowLaw A)
    (h2 : γ.map Prod.snd = rowLaw B) (i : Fin n) : ∑ j, spread γ A B i j = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S := Finset.univ.image fun j => B j with hS
  have h3 : ∑ j, spread γ A B i j = n * (∑ v ∈ S, γ.real {(A i, v)}) / times (fun i => A i) i := by
    simp only [spread]
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_times (fun j => B j) fun v => γ.real {(A i, v)}]
  have h4 : ∑ v ∈ S, γ.real {(A i, v)} = γ.real (Prod.fst ⁻¹' {A i}) := by
    have h5 : ∑ v ∈ S, γ.real {(A i, v)} = ∑ p ∈ S.image fun v => (A i, v), γ.real {p} := by
      rw [Finset.sum_image fun v _ v' _ h => (Prod.ext_iff.1 h).2]
    rw [h5, sum_measureReal_singleton]
    refine measureReal_congr ?_
    have h6 : γ (Prod.snd ⁻¹' (↑S : Set (Fin r → ℝ))ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd (Finset.measurableSet _).compl, h2]
      exact rowLaw_range B
    have h7 : ∀ᵐ p ∂γ, p.2 ∈ (↑S : Set (Fin r → ℝ)) := by
      rw [ae_iff]; exact h6
    filter_upwards [h7] with p hp
    refine propext ?_
    change p ∈ (↑(S.image fun v => (A i, v)) : Set _) ↔ p.1 = A i
    simp only [Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨v, -, rfl⟩; rfl
    · intro h; exact ⟨p.2, hp, Prod.ext h.symm rfl⟩
  have h8 : γ.real (Prod.fst ⁻¹' {A i}) = times (fun i => A i) i / n := by
    rw [← rowLaw_single, ← h1, measureReal_def, measureReal_def,
      Measure.map_apply measurable_fst (measurableSet_singleton _)]
  have h9 := times_pos (fun i => A i) i
  rw [h3, h4, h8]
  field_simp

lemma spread_cost (f : (Fin r → ℝ) × (Fin r → ℝ) → ℝ) :
    ∑ i, ∑ j, spread γ A B i j * f (A i, B j) =
      n * ∑ p ∈ (Finset.univ.image fun i => A i) ×ˢ (Finset.univ.image fun j => B j),
        γ.real {p} * f p := by
  have h1 : ∀ i, ∑ j, spread γ A B i j * f (A i, B j) =
      n * ((∑ v ∈ Finset.univ.image fun j => B j, γ.real {(A i, v)} * f (A i, v)) /
        times (fun i => A i) i) := by
    intro i
    rw [← sum_times (fun j => B j) fun v => γ.real {(A i, v)} * f (A i, v), Finset.sum_div,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [spread]; ring
  simp only [h1]
  rw [← Finset.mul_sum, sum_times (fun i => A i) fun u =>
    ∑ v ∈ Finset.univ.image fun j => B j, γ.real {(u, v)} * f (u, v), Finset.sum_product]

end match_lists

lemma coupling_prob {n r : ℕ} (hn : 0 < n) {A : Mat n r}
    {γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))} (h1 : γ.map Prod.fst = rowLaw A) :
    IsProbabilityMeasure γ := by
  have hA := rowLaw_prob hn A
  refine ⟨?_⟩
  have h5 := measure_univ (μ := rowLaw A)
  rwa [← h1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h5

/-- **Matching by a permutation.** Some permutation costs at most as much as a given coupling. -/
theorem perm_cost {n r : ℕ} (hn : 0 < n) (A B : Mat n r) [DecidableEq (Fin r → ℝ)]
    {γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))} (h1 : γ.map Prod.fst = rowLaw A)
    (h2 : γ.map Prod.snd = rowLaw B) (f : (Fin r → ℝ) × (Fin r → ℝ) → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∑ i, f (A i, B (σ i)) ≤
      n * ∑ p ∈ (Finset.univ.image fun i => A i) ×ˢ (Finset.univ.image fun j => B j),
        γ.real {p} * f p := by
  have hP := coupling_prob hn h1
  have hD : spread γ A B ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => ?_, spread_row hn h1 h2, fun j => ?_⟩
    · have := times_pos (fun i => A i) i
      have := times_pos (fun j => B j) j
      unfold spread
      positivity
    · have hP' : IsProbabilityMeasure (γ.map Prod.swap) :=
        Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
      have h7 := spread_row (γ := γ.map Prod.swap) (A := B) (B := A) hn
        (by rw [Measure.map_map measurable_fst measurable_swap, ← h2]; rfl)
        (by rw [Measure.map_map measurable_snd measurable_swap, ← h1]; rfl) j
      rw [spread_symm] at h7
      exact h7
  obtain ⟨w, hw0, hw1, hw2⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  rw [← spread_cost f]
  set K := ∑ i, ∑ j, spread γ A B i j * f (A i, B j) with hK
  have h8 : ∑ σ, w σ * ∑ i, f (A i, B (σ i)) = K := by
    have h10 : ∀ i j, spread γ A B i j = ∑ σ, w σ * if σ i = j then 1 else 0 := by
      intro i j
      rw [← hw2, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      simp [Equiv.toPEquiv_apply, eq_comm]
    simp only [hK, h10, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp
  by_contra hc
  push Not at hc
  have h11 : K < ∑ σ, w σ * ∑ i, f (A i, B (σ i)) := by
    calc K = ∑ σ, w σ * K := by rw [← Finset.sum_mul, hw1, one_mul]
      _ < _ := by
        refine Finset.sum_lt_sum (fun σ _ => mul_le_mul_of_nonneg_left (hc σ).le (hw0 σ)) ?_
        by_contra h12
        push Not at h12
        have h13 : ∀ σ, w σ = 0 := fun σ => by
          by_contra h14
          have h15 := lt_of_le_of_ne (hw0 σ) (Ne.symm h14)
          exact absurd (mul_lt_mul_of_pos_left (hc σ) h15) (not_lt.2 (h12 σ (Finset.mem_univ σ)))
        simp [h13] at hw1
  exact absurd h8 h11.ne'

/-- Matching for the quadratic distance. -/
theorem exists_perm {n r : ℕ} (hn : 0 < n) (A B : Mat n r) {e : ℝ}
    (h : W2 (rowLaw A) (rowLaw B) < ENNReal.ofReal e) : ∃ σ : Equiv.Perm (Fin n),
      ∑ i, (A i - B (σ i)) ⬝ᵥ (A i - B (σ i)) ≤ n * e ^ 2 := by
  classical
  have he : 0 < e := ENNReal.ofReal_pos.1 (bot_le.trans_lt h)
  obtain ⟨γ, h1, h2, h3⟩ := exists_cost h
  have hP := coupling_prob hn h1
  let f : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p => (p.1 - p.2) ⬝ᵥ (p.1 - p.2)
  have hf0 : ∀ p, 0 ≤ f p := fun p => dot_nonneg' _
  have h4 : ∫⁻ p, ENNReal.ofReal (f p) ∂γ < ENNReal.ofReal (e ^ 2) := by
    have h5 := ENNReal.rpow_lt_rpow h3 (z := 2) (by norm_num)
    rw [Access.cost, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg he.le (by norm_num), Real.rpow_two] at h5
    simpa only [elen_sq] using h5
  obtain ⟨σ, hσ⟩ := perm_cost hn A B h1 h2 f
  refine ⟨σ, hσ.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_trans ?_ h4.le)
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg measureReal_nonneg (hf0 p)]
  set S := (Finset.univ.image fun i => A i) ×ˢ (Finset.univ.image fun j => B j) with hS
  calc ∑ p ∈ S, ENNReal.ofReal (γ.real {p} * f p) = ∑ p ∈ S, ENNReal.ofReal (f p) * γ {p} := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_comm, ENNReal.ofReal_mul (hf0 p), ofReal_measureReal]
    _ = ∫⁻ p in (↑S : Set _), ENNReal.ofReal (f p) ∂γ := (lintegral_finset _ _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

end Band
