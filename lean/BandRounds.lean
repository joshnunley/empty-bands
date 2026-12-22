import CalmRounds
import Success

/-! Theorem 2 of the paper, upper bound, and the procedure of Theorem 1: below the capacity one
procedure without a seed is stable, uses few matrix products and clears the band in
`log* (n / w) + O(1)` rounds. -/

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

/-- Targets outside the band change little with the rows. -/
lemma evades_even {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a / 2) {ν : Measure (Fin 1 → ℝ)}
    [IsFiniteMeasure ν] (hν : ν {x | x 0 = t} = 0) {η : ℝ} (hη : 0 < η) :
    ∃ θ > 0, ∀ n : ℕ, 0 < n → ∀ M M' : Mat n 1, W2 (rowLaw M) ν < ENNReal.ofReal θ →
      ‖M - M'‖ ≤ θ * √n → ‖evades a t M - evades a t M'‖ ≤ η * √n := by
  obtain ⟨s, hs, ε, hε, hfew⟩ := few_hits hν (show 0 < η ^ 2 / (72 * a ^ 2) by positivity)
  set B := 2 + 18 * a ^ 2 / s ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have hθ : 0 < min ε (η / (2 * √B)) := lt_min hε (by positivity)
  refine ⟨_, hθ, fun n hn M M' hM hMM => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := hfew n hn M (hM.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have h3 := evades_dist ha.le ht hta hs M M'
  have h4 : ‖M - M'‖ ^ 2 ≤ (η / (2 * √B) * √n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (hMM.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))) 2
  have h6 : B * (η / (2 * √B) * √n) ^ 2 = η ^ 2 * n / 4 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hB0.le, Real.sq_sqrt hn'.le]; field_simp; norm_num
  have h7 : 18 * a ^ 2 * (η ^ 2 / (72 * a ^ 2) * n) = η ^ 2 * n / 4 := by field_simp; norm_num
  have h8 := mul_le_mul_of_nonneg_left h4 hB0.le
  have h9 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 18 * a ^ 2 by positivity)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hn'.le]
  have : 0 < η ^ 2 * n := by positivity
  linarith

/-- A stable starting point for clearing a band. -/
theorem starts_band {A u : ℝ} (hA : 0 < A) (hu : 0 < u) {ν : Measure (Fin 1 → ℝ)}
    (hν : ν ∈ region 1 u) (hout : ∀ᵐ x ∂ν, A ≤ |x 0|) {n : ℕ → ℕ} (hn0 : ∀ k, 0 < n k) :
    Starts n 1 u fun _ M => ∀ i, A ≤ |M i 0| := by
  have hνP : IsProbabilityMeasure ν := hν.1
  refine starts_aims hu hν fun δ hδ => ⟨δ / 6, by positivity, fun ν' hν'p _ hνν U => ?_⟩
  obtain ⟨t, ht, hta, hνt⟩ := exists_cut ν' hA
  refine ⟨fun k => evades A t, ⟨fun k => measurable_evades A t (n k), fun k M i => evade_out t _,
    ⟨δ / 6, by positivity, Eventually.of_forall fun k M hM => ?_⟩, fun η hη => ?_⟩⟩
  · have h2 : W2 (rowLaw M) ν < ENNReal.ofReal (δ / 3) := by
      refine (W2_triangle _ ν' _).trans_lt ?_
      rw [show δ / 3 = δ / 6 + δ / 6 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.add_lt_add hM.1 hνν
    refine (evades_close ht hta (by positivity) (hn0 k) hout h2).trans (le_of_eq ?_)
    ring
  · obtain ⟨θ, hθ, h⟩ := evades_even hA ht hta hνt hη
    exact ⟨θ, hθ, Eventually.of_forall fun k M M' hM _ hMM => h (n k) (hn0 k) M M' hM.1 hMM⟩

/-- Events whose complements vanish have probability tending to one. -/
lemma tendsto_one {n d : ℕ → ℕ} {E : ∀ k, Set (Mat (n k) (d k))} (hE : ∀ k, MeasurableSet (E k))
    (h : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (E k)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (E k)) atTop (𝓝 1) := by
  have h2 : ∀ k, gmat (Fin (n k)) (Fin (d k)) (E k) = 1 - gmat (Fin (n k)) (Fin (d k)) (E k)ᶜ := by
    intro k
    have h3 := prob_compl_eq_one_sub (μ := gmat (Fin (n k)) (Fin (d k))) (hE k).compl
    rwa [compl_compl] at h3
  simp_rw [h2]
  have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop (α := ℕ)))
    h (Or.inl ENNReal.one_ne_top)
  rwa [tsub_zero] at h3

/-- Events with probability tending to one have vanishing complements. -/
lemma tendsto_zero {n d : ℕ → ℕ} {E : ∀ k, Set (Mat (n k) (d k))} (hE : ∀ k, MeasurableSet (E k))
    (h : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (E k)) atTop (𝓝 1)) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (E k)ᶜ) atTop (𝓝 0) := by
  simp_rw [fun k => prob_compl_eq_one_sub (μ := gmat (Fin (n k)) (Fin (d k))) (hE k)]
  have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop (α := ℕ)))
    h (Or.inl ENNReal.one_ne_top)
  rwa [tsub_self] at h3

/-- **Theorem 2, upper bound.** Below the capacity, `log* (n / w) + C` rounds of width `w = o(n)`
clear the band with probability tending to one, by procedures that are noise-stable and use no
seed. -/
theorem rounds_suffice {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (hcap : α < 1 / peak (1 / a ^ 2))
    {n d w : ℕ → ℕ} (hp : ∀ k, 0 < n k ∧ 0 < d k) (h : Proportional atTop n d α)
    (hw1 : ∀ k, 1 ≤ w k) (hw : Tendsto (fun k => (w k : ℝ) / n k) atTop (𝓝 0)) :
    ∃ (C : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) (w k) 1),
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | Clears a
        (X * (P k).output (logStar (n k / w k) + C) () X)}) atTop (𝓝 1) ∧
      Stable (fun _ => Measure.dirac ())
        fun k ω X => (P k).output (logStar (n k / w k) + C) ω X := by
  have hpos : 0 < peak (1 / a ^ 2) := peak_pos (by positivity)
  have hg := Proportional.growing hα hp h
  have hu0 : 0 < √(1 / α) := Real.sqrt_pos.2 (by positivity)
  have h1 : √(peak (1 / a ^ 2)) < √(1 / α) :=
    Real.sqrt_lt_sqrt hpos.le ((lt_one_div hpos hα).2 hcap)
  obtain ⟨θ, hθ, ν, hν, hout⟩ := strict_law ha hu0 ((Real.sqrt_lt' hu0).1 h1)
  obtain ⟨C, P, hP, hcalm⟩ := rounds_calm one_pos hu0 hg (fun k => (hp k).2) hw1 hw
    (starts_band (show 0 < (1 + θ) * a by positivity) hu0 hν hout hg.pos)
    (show 0 < θ * a by positivity)
  refine ⟨C, P, tendsto_one (fun k => measurable_clears a _ (P k)) ?_, stable_of_steady
    (fun k ω X => (P k).orth _) hcalm⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
    (fun _ => bot_le) fun k => measure_mono fun X hX => ?_
  rintro ⟨G, hG, hM⟩
  refine hX fun i => ?_
  have h6 := abs_sub_abs_le_abs_sub (G i 0) ((X * (P k).output (logStar (n k / w k) + C) () X) i 0)
  rw [abs_sub_comm] at h6
  linarith [hM i 0, hG i]

/-- `log* n + C` requests with a bounded number of columns use `o(n)` columns in total. -/
lemma few_columns {n : ℕ → ℕ} (hn : Tendsto (fun k => (n k : ℝ)) atTop atTop) {d : ℕ → ℕ} {α : ℝ}
    (h : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (r C : ℕ) :
    Tendsto (fun k => ((logStar (n k / r) + C : ℕ) + 1 : ℝ) * (r + 1) / d k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => (((logStar (n k / r) + C : ℕ) + 1 : ℝ) * (r + 1)) / n k) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun k => (√(n k : ℝ))⁻¹ * (1 + (√(n k : ℝ))⁻¹ * ((C + 1) * (r + 1)))) atTop
        (𝓝 (0 * (1 + 0 * ((C + 1) * (r + 1))))) := by
      have h3 := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)
      exact h3.mul ((h3.mul_const _).const_add 1)
    rw [zero_mul] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun k => by positivity) ?_
    filter_upwards [hn.eventually (logStar_small (K := r + 1) (by positivity)),
      hn.eventually_ge_atTop 1] with k k1 k2
    have hn0 : (0 : ℝ) < n k := by linarith
    have hs : 0 < √(n k : ℝ) := Real.sqrt_pos.2 hn0
    have h4 : (logStar (n k / r : ℝ) : ℝ) ≤ logStar (n k : ℝ) := by
      refine Nat.cast_le.2 (logStar_mono ?_)
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · exact div_le_self hn0.le (by exact_mod_cast hr)
    have h5 : (logStar (n k : ℝ) : ℝ) ≤ (2 ^ (logStar (n k : ℝ) + 2)) ^ 2 := by
      have h6 : (logStar (n k : ℝ) : ℝ) < 2 ^ logStar (n k : ℝ) := by
        exact_mod_cast Nat.lt_two_pow_self
      have h7 : (2 : ℝ) ^ logStar (n k : ℝ) ≤ 2 ^ (logStar (n k : ℝ) + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h8 : (1 : ℝ) ≤ 2 ^ (logStar (n k : ℝ) + 2) := one_le_pow₀ (by norm_num)
      nlinarith
    rw [div_le_iff₀ hn0]
    have h9 : (√(n k : ℝ))⁻¹ * (1 + (√(n k : ℝ))⁻¹ * ((C + 1) * (r + 1))) * n k =
        √(n k) + (C + 1) * (r + 1) := by
      nth_rewrite 3 [← Real.mul_self_sqrt hn0.le]
      field_simp
    rw [h9]
    push_cast
    have h10 : (logStar (n k / r : ℝ) : ℝ) * (r + 1) ≤ √(n k) :=
      le_trans (by rw [mul_comm]; gcongr; exact h4.trans h5) k1
    linarith
  have h2 := h1.mul h
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  field_simp

/-- **Theorem 1, one procedure for both restrictions.** Below the capacity `1 / 𝔥` some procedures
with a total of `o(d)` matrix product columns and without a seed are noise-stable and clear the band
with probability tending to one. -/
theorem both_restrictions {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (hcap : α < 1 / peak (1 / a ^ 2))
    {n d : ℕ → ℕ} (hp : ∀ k, 0 < n k ∧ 0 < d k) (h : Proportional atTop n d α) :
    ∃ (m : ℕ → ℕ) (P : ∀ k, Procedure Unit (n k) (d k) 1 1),
      Tendsto (fun k => ((m k : ℝ) + 1) * 2 / d k) atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | Clears a (X * (P k).output (m k) () X)}) atTop (𝓝 1) ∧
      Stable (fun _ => Measure.dirac ()) fun k ω X => (P k).output (m k) ω X := by
  have hn := growing_points (Proportional.growing hα hp h) (Real.sqrt_pos.2 (by positivity))
  obtain ⟨C, P, h1, h2⟩ := rounds_suffice (w := fun _ => 1) ha hα hcap hp h (fun _ => le_rfl)
    (by simpa using hn.const_div_atTop 1)
  refine ⟨fun k => logStar (n k / (1 : ℕ)) + C, P, ?_, h1, h2⟩
  refine (few_columns hn h.ratio 1 C).congr fun k => ?_
  norm_num

end Band
