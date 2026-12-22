import RowRounds
import Success

/-! Theorem 2 of the paper: the number of rounds needed to clear a band. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- Strictly above the height some law in the region avoids a strictly larger band. -/
lemma strict_law {a u : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu : peak (1 / a ^ 2) < u ^ 2) :
    ∃ θ > 0, ∃ ν ∈ region 1 u, ∀ᵐ x ∂ν, (1 + θ) * a ≤ |x 0| := by
  have h1 : √(peak (1 / a ^ 2)) < u := (Real.sqrt_lt' hu0).2 hu
  set s := (√(peak (1 / a ^ 2)) + u) / 2 with hs
  have hs0 : 0 < s := by have := Real.sqrt_nonneg (peak (1 / a ^ 2)); positivity
  have hsu : s < u := by linarith
  have hbs : least a ≤ s ^ 2 := by
    rw [least]
    exact (Real.sqrt_le_left hs0.le).1 (by linarith)
  have hθ0 : 0 < (u - s) / (1 + s) := div_pos (by linarith) (by linarith)
  have hθu : (u - s) / (1 + s) + (1 + (u - s) / (1 + s)) * s = u := by
    have : (1 + s) ≠ 0 := by linarith
    field_simp; ring
  exact ⟨_, hθ0, attained ha hu0 hθ0.le hs0 hbs hθu⟩

lemma measurable_clears' {n d w : ℕ} (a : ℝ) (m : ℕ) (P : Procedure Unit n d w 1) :
    MeasurableSet {X : Mat n d | Clears a (X * P.output m () X)} := by
  have h : Measurable fun X : Mat n d => X * P.output m () X :=
    measurable_mmul measurable_id (P.measurable_output m measurable_const measurable_id)
  have e : {X : Mat n d | Clears a (X * P.output m () X)} =
      ⋂ i, {X | a ≤ |(X * P.output m () X) i 0|} := by
    ext X; simp [Clears]
  rw [e]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const (measurable_norm.comp (measurable_entry h i 0))

/-- **Rounds, upper bound.** Below the capacity for matrix products, `log* (n / w) + C` rounds of
width `w = o(n)` clear the band with probability tending to one. -/
theorem rounds_suffice {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (hcap : α < 1 / peak (1 / a ^ 2))
    {n d w : ℕ → ℕ} (hp : ∀ k, 0 < n k ∧ 0 < d k) (h : Proportional atTop n d α)
    (hw1 : ∀ k, 1 ≤ w k) (hw : Tendsto (fun k => (w k : ℝ) / n k) atTop (𝓝 0)) :
    ∃ (C : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) (w k) 1),
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | Clears a
        (X * (P k).output (logStar (n k / w k) + C) () X)}) atTop (𝓝 1) := by
  have hpos : 0 < peak (1 / a ^ 2) := peak_pos (by positivity)
  have hg := Proportional.growing hα hp h
  have hu0 : 0 < √(1 / α) := Real.sqrt_pos.2 (by positivity)
  have hu2 : √(1 / α) ^ 2 = 1 / α := Real.sq_sqrt (by positivity)
  have h1 : √(peak (1 / a ^ 2)) < √(1 / α) :=
    Real.sqrt_lt_sqrt hpos.le ((lt_one_div hpos hα).2 hcap)
  obtain ⟨θ, hθ, ν, hν, hout⟩ := strict_law ha hu0 ((Real.sqrt_lt' hu0).1 h1)
  obtain ⟨C, P, hP⟩ := rows_rounds one_pos hu0 hg (fun k => (hp k).2) hw1 hw hν
    (T := fun k => targets ((1 + θ) * a)) (fun k => measurable_targets _ (n k))
    (fun δ hδ => ⟨δ, hδ, Eventually.of_forall fun k M hM => targets_close hδ (hp k).1 hout hM⟩)
    (show 0 < θ * a by positivity) one_pos
  refine ⟨C, P, ?_⟩
  set m : ℕ → ℕ := fun k => logStar (n k / w k) + C with hm
  have h2 : ∀ k, gmat (Fin (n k)) (Fin (d k)) {X | Clears a (X * (P k).output (m k) () X)} =
      1 - gmat (Fin (n k)) (Fin (d k)) {X | ¬ Clears a (X * (P k).output (m k) () X)} := by
    intro k
    have h3 := prob_compl_eq_one_sub (μ := gmat (Fin (n k)) (Fin (d k)))
      (measurable_clears' a (m k) (P k)).compl
    rw [compl_compl] at h3
    exact h3
  have h4 : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ¬ Clears a (X * (P k).output (m k) () X)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
      (fun _ => bot_le) fun k => measure_mono fun X hX => ?_
    rintro ⟨M, -, hM⟩
    refine hX fun i => ?_
    have h5 : (1 + θ) * a ≤ |targets ((1 + θ) * a) M i 0| := clear_out _ _
    have h6 := abs_sub_abs_le_abs_sub (targets ((1 + θ) * a) M i 0)
      ((X * (P k).output (m k) () X) i 0)
    rw [abs_sub_comm] at h6
    have h7 := hM i 0
    linarith
  change Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
    {X | Clears a (X * (P k).output (m k) () X)}) atTop (𝓝 1)
  simp_rw [h2]
  have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop (α := ℕ)))
    h4 (Or.inl ENNReal.one_ne_top)
  rwa [tsub_zero] at h3

end Band
