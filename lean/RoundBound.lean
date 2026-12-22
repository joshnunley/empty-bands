import RoundFit

/-! The probability that a procedure keeps one fitted column away from a prescribed point. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal

namespace Band

open Access Access.Exposure

variable {n d : ℕ}

/-- The exponent of the length bound is quadratic in the tolerance. -/
lemma rate_small {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) :
    τ ^ 2 / 8 ≤ min (min (rate ((1 + τ) ^ 2)) (rate (1 - τ))) (τ * (1 - τ) / 4) := by
  refine le_min (le_min ?_ ?_) (by nlinarith)
  · rw [rate, log_pow]
    have := log_le_sub_one_of_pos (show 0 < 1 + τ by linarith)
    push_cast
    nlinarith
  · set s := √(1 - τ) with hs
    have h2 : s ^ 2 = 1 - τ := sq_sqrt (by linarith)
    have h3 : 0 < s := sqrt_pos.2 (by linarith)
    have h4 : s ≤ 1 := sqrt_le_one.2 (by linarith)
    have h5 : τ / 2 ≤ 1 - s := by nlinarith
    rw [rate, ← h2, log_pow]
    have := log_le_sub_one_of_pos h3
    push_cast
    nlinarith

/-- **Failure of a procedure, explicit form.** -/
lemma avoid_prob {Ω : Type*} [MeasurableSpace Ω] {w r : ℕ} (P : Procedure Ω n d w r) (m : ℕ) (ω : Ω)
    (l : Fin r) {D η z ρ : ℝ} (hDp : 0 < D) (hD : (d : ℝ) ≤ D * n) (hn : 0 < n) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hη : 0 < η) (hη1 : √η ≤ 1 / 2) (p : ℕ → ℝ) (h0 : p 0 = 1) (hp : ∀ j, 0 < p j)
    (hs : ∀ j, p (j + 1) ≤
      p j * (ρ / 2 ^ (j + 1) / 32) * exp (-(2 * (2 * D + 2 * z ^ 2) / p j)))
    (h1 : (10 + 8 * D) * η ≤ p (m + 1) * ρ ^ 2) (h2 : 2 * |z| * √η ≤ ρ) :
    gmat (Fin n) (Fin d) {X | ∀ i, 3 * ρ < |(X * P.output m ω X) i l - z|} ≤
      ENNReal.ofReal (3 * 4 ^ P.total m * exp (-(η / 8 * d)) +
        33 ^ P.total m * exp (-(n * rate (5 / 4))) + 10 ^ P.total m * exp (-(η / 16 * n)) +
        (1 + 2 / √η) ^ P.total m * ((m + 1) * exp (-(n * p (m + 1))))) := by
  classical
  set q := P.machine m ω with hq
  set W := P.width with hW
  have hN : P.total m = (m + 1) * W := rfl
  rw [hN]
  have hη0 : 0 < √η := sqrt_pos.2 hη
  have hη2 : √η ^ 2 = η := sq_sqrt hη.le
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_mesh ((m + 1) * W) zero_le_one hη0
  -- the profile of survival fractions decreases
  have hanti : Antitone p := antitone_nat_of_succ_le fun j => by
    refine (hs j).trans ?_
    have e1 : ρ / 2 ^ (j + 1) / 32 ≤ 1 := by
      have : ρ / 2 ^ (j + 1) ≤ 1 := (div_le_self hρ.le (one_le_pow₀ one_le_two)).trans hρ1
      linarith
    have e2 : exp (-(2 * (2 * D + 2 * z ^ 2) / p j)) ≤ 1 := by
      have := hp j
      exact exp_le_one_iff.2 (by simp only [neg_nonpos]; positivity)
    have := hp j
    calc _ ≤ p j * 1 * 1 := by gcongr
      _ = p j := by ring
  have hSm : MeasurableSet {Y : Matrix (Fin n) (Fin r) ℝ | ∀ i, 3 * ρ < |Y i l - z|} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_entry measurable_id i l).sub_const z).abs
  refine (fit_law P m ω hSm).trans ?_
  let L := {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ) |
    ¬ ∀ k < (m + 1) * W, lft q ξ k ≠ 0 → |len q ξ k - √d| ≤ √η * √d}
  let C := {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ) | ¬ ∀ a : ℕ → ℝ,
    (∑ k ∈ Finset.range ((m + 1) * W), a k • (ξ k).2) ⬝ᵥ
      (∑ k ∈ Finset.range ((m + 1) * W), a k • (ξ k).2) ≤
        (1 + 1 / 2) * n * ∑ k ∈ Finset.range ((m + 1) * W), a k ^ 2}
  let T := {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ) | ¬ ∀ a : ℕ → ℝ,
    stair (lft q ξ) (fun k => (ξ k).2) ((m + 1) * W) a ⬝ᵥ
      stair (lft q ξ) (fun k => (ξ k).2) ((m + 1) * W) a ≤
        η * n * ∑ k ∈ Finset.range ((m + 1) * W), a k ^ 2}
  let A : (ℕ → ℝ) → Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) := fun c =>
    {ξ | ((alive q W c z ρ ξ (m + 1)).card : ℝ) < n * p (m + 1)}
  have hsub : {ξ | (sim q ξ (P.total m)).2.2 * P.output m ω (sim q ξ (P.total m)).2.2 ∈
      {Y : Matrix (Fin n) (Fin r) ℝ | ∀ i, 3 * ρ < |Y i l - z|}} ⊆
      ((L ∪ C) ∪ T) ∪ ⋃ c ∈ F, A c := by
    intro ξ hξ
    by_contra hcon
    simp only [L, C, T, A, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not, not_lt] at hcon
    obtain ⟨⟨⟨hlen, hcol⟩, hstair⟩, halive⟩ := hcon
    have ha : ∀ k, (rgt q ξ k ⬝ᵥ rgt q ξ k) * P.coeff m ω ξ k l = P.coeff m ω ξ k l := fun k =>
      congrFun (P.coeff_unit m ω ξ k) l
    have ha1 : ∑ k ∈ Finset.range ((m + 1) * W), P.coeff m ω ξ k l ^ 2 = 1 := by
      have h3 := congrFun (congrFun (P.coeff_gram m ω ξ) l) l
      rw [Matrix.sum_apply, one_apply_eq] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun k _ => by rw [vecMulVec_apply, sq]
    obtain ⟨i, hi⟩ := some_near (z := z) ξ hD hn (hp (m + 1)) hρ hη.le h1 h2 hF1 hF3 hlen hcol
      hstair (fun c hc => halive c hc) (fun k => P.coeff m ω ξ k l) ha ha1
    have h4 : 3 * ρ < |((sim q ξ (P.total m)).2.2 *
      P.output m ω (sim q ξ (P.total m)).2.2) i l - z| := hξ i
    rw [P.output_rows m ω ξ i, Finset.sum_apply] at h4
    exact absurd hi (not_le.2 h4)
  have bL : noise (Fin n) (Fin d) L ≤
      ENNReal.ofReal (3 * 4 ^ ((m + 1) * W) * exp (-(η / 8 * d))) := by
    refine (bad_len q _ hη0 (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := rate_small hη0 hη1
    rw [hη2] at h3
    gcongr
  have bC : noise (Fin n) (Fin d) C ≤
      ENNReal.ofReal (33 ^ ((m + 1) * W) * exp (-(n * rate (5 / 4)))) := by
    refine (bad_col (n := n) (d := d) ((m + 1) * W) (τ := 1 / 2) (by norm_num)
      (by norm_num)).trans (le_of_eq ?_)
    norm_num
  have bT : noise (Fin n) (Fin d) T ≤
      ENNReal.ofReal (10 ^ ((m + 1) * W) * exp (-(η / 16 * n))) := bad_stair q _ hη
  have bA : ∀ c ∈ F, noise (Fin n) (Fin d) (A c) ≤
      ENNReal.ofReal ((m + 1) * exp (-(n * p (m + 1)))) := by
    intro c hc
    have h3 := alive_prob (q := q) (W := W) (c := c) (z := z) (ρ := ρ) (P := p (m + 1)) hDp hD
      (fun j hj => P.known_block m ω hj) (by simpa using hF1 c hc) hρ hρ1 p h0 (fun j _ => hp j)
      (fun j hj => hanti hj) (fun j _ => hs j) (m + 1) le_rfl
    refine h3.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  have bF : noise (Fin n) (Fin d) (⋃ c ∈ F, A c) ≤
      ENNReal.ofReal ((1 + 2 / √η) ^ ((m + 1) * W) * ((m + 1) * exp (-(n * p (m + 1))))) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum bA).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa using hF2
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ bF))
  exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add bL bC)) bT)

end Band
