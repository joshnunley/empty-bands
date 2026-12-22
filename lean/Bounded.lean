import Lists
import RowRounds

/-! The distance `W∞` and the upper bound for prescribed lists. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- The least essential supremum of the Euclidean distance over all couplings. -/
def Winf {r : ℕ} (μ ν : Measure (Fin r → ℝ)) : ℝ≥0∞ :=
  ⨅ γ ∈ {γ : Measure ((Fin r → ℝ) × (Fin r → ℝ)) | γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν},
    essSup (fun p => elen (p.1 - p.2)) γ

section basic
variable {r : ℕ} {μ ν : Measure (Fin r → ℝ)} {c : ℝ}

lemma Winf_lt (h : Winf μ ν < ENNReal.ofReal c) : ∃ γ : Measure ((Fin r → ℝ) × (Fin r → ℝ)),
    γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      ∀ᵐ p ∂γ, √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ c := by
  have hc : 0 < c := ENNReal.ofReal_pos.1 (bot_le.trans_lt h)
  simp only [Winf, iInf_lt_iff] at h
  obtain ⟨γ, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨γ, h1, h2, ?_⟩
  filter_upwards [ae_le_essSup (μ := γ) (f := fun p => elen (p.1 - p.2))] with p hp
  exact (ENNReal.ofReal_le_ofReal_iff hc.le).1 (hp.trans h3.le)

lemma Winf_le {γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))} (h1 : γ.map Prod.fst = μ)
    (h2 : γ.map Prod.snd = ν) (h : ∀ᵐ p ∂γ, √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ c) :
    Winf μ ν ≤ ENNReal.ofReal c :=
  iInf₂_le_of_le γ (show _ ∧ _ from ⟨h1, h2⟩)
    (essSup_le_of_ae_le _ (h.mono fun _ hp => ENNReal.ofReal_le_ofReal hp))

lemma len_add_le (x y : Fin r → ℝ) : √((x + y) ⬝ᵥ (x + y)) ≤ √(x ⬝ᵥ x) + √(y ⬝ᵥ y) := by
  have h := elen_add_le x y
  unfold elen at h
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

lemma memLp_of_len {E : Type*} [MeasurableSpace E] {π : Measure E} {f : E → Fin r → ℝ}
    (hf : Measurable f) (h : ∫⁻ x, ENNReal.ofReal (f x ⬝ᵥ f x) ∂π ≠ ∞) : MemLp f 2 π := by
  refine memLp_pi_iff.2 fun i => ?_
  have hi : Measurable fun x => f x i := (measurable_pi_apply i).comp hf
  refine (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2
    ⟨(hi.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) h.lt_top
  rw [sq]
  exact Finset.single_le_sum (f := fun j => f x j * f x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- A law near the law of some rows has a finite second moment. -/
lemma moment_of_near {n : ℕ} (hn : 0 < n) {Y : Mat n r} {e : ℝ} (he : 0 < e)
    (h : W2 (rowLaw Y) ν < ENNReal.ofReal e) : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞ := by
  rw [W2_symm] at h
  have h3 := transfer measurable_len dot_self (fun x y => by
    have h4 : x = y + (x - y) := by abel
    have h5 : ∀ v w : Fin r → ℝ, (v + w) ⬝ᵥ (v + w) ≤ 2 * (v ⬝ᵥ v) + 2 * (w ⬝ᵥ w) := by
      intro v w
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i - w i)]
    calc x ⬝ᵥ x = (y + (x - y)) ⬝ᵥ (y + (x - y)) := by rw [← h4]
      _ ≤ _ := h5 _ _) he h
  rw [lintegral_rowLaw hn Y measurable_len dot_self] at h3
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩) h3

end basic

section lists
variable {n r : ℕ}

lemma Winf_rows {A B : Mat n r} {c : ℝ} (σ : Equiv.Perm (Fin n))
    (h : ∀ i, √((A i - B (σ i)) ⬝ᵥ (A i - B (σ i))) ≤ c) :
    Winf (rowLaw A) (rowLaw B) ≤ ENNReal.ofReal c := by
  have m1 : Measurable fun i : Fin n => (A i, B (σ i)) := measurable_of_countable _
  refine Winf_le (γ := (unif n).map fun i => (A i, B (σ i))) ?_ ?_ ?_
  · rw [Measure.map_map measurable_fst m1]; rfl
  · rw [Measure.map_map measurable_snd m1, ← rowLaw_perm B σ]; rfl
  · rw [ae_map_iff m1.aemeasurable (measurableSet_le (by unfold dotProduct; fun_prop)
      measurable_const)]
    exact Eventually.of_forall h

/-- **Lists are matched by a permutation, also for the largest distance.** -/
theorem Winf_rows_iff (hn : 0 < n) {A B : Mat n r} {c : ℝ} (hc : 0 ≤ c) :
    Winf (rowLaw A) (rowLaw B) ≤ ENNReal.ofReal c ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i, √((A i - B (σ i)) ⬝ᵥ (A i - B (σ i))) ≤ c := by
  classical
  refine ⟨fun h => ?_, fun ⟨σ, hσ⟩ => Winf_rows σ hσ⟩
  have key : ∀ b, c < b → ∃ σ : Equiv.Perm (Fin n), ∀ i,
      √((A i - B (σ i)) ⬝ᵥ (A i - B (σ i))) ≤ b := by
    intro b hb
    obtain ⟨γ, h1, h2, h3⟩ := Winf_lt (h.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hb)).2 hb))
    let f : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p =>
      if √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ b then 0 else 1
    have hf : ∀ p, 0 ≤ f p := fun p => by simp only [f]; split_ifs <;> norm_num
    obtain ⟨σ, hσ⟩ := perm_cost hn A B h1 h2 f
    have h4 : ∀ p, γ.real {p} * f p = 0 := by
      intro p
      by_cases hp : √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ b
      · rw [show f p = 0 from if_pos hp, mul_zero]
      · have h5 : γ {p} = 0 := measure_mono_null (fun q hq => by
          rw [Set.mem_singleton_iff.1 hq]; exact hp) (ae_iff.1 h3)
        rw [measureReal_def, h5, ENNReal.toReal_zero, zero_mul]
    simp only [h4, Finset.sum_const_zero, mul_zero] at hσ
    refine ⟨σ, fun i => ?_⟩
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hf _).1
      (le_antisymm hσ (Finset.sum_nonneg fun i _ => hf _)) i (Finset.mem_univ i)
    by_contra h7
    rw [show f (A i, B (σ i)) = 1 from if_neg h7] at h6
    exact one_ne_zero h6
  by_contra hno
  push Not at hno
  choose i hi using hno
  obtain ⟨τ, hτ⟩ := Finite.exists_min fun σ : Equiv.Perm (Fin n) =>
    √((A (i σ) - B (σ (i σ))) ⬝ᵥ (A (i σ) - B (σ (i σ))))
  obtain ⟨b, hb1, hb2⟩ := exists_between (hi τ)
  obtain ⟨σ, hσ⟩ := key b hb1
  exact absurd ((hτ σ).trans (hσ (i σ))) (not_le.2 hb2)

end lists

/-- **Theorem 3, upper bound.** For lists `Y` with laws tending to `ν` and every tolerance above
the least distance `W∞` between `ν` and the region, some procedures of width `w = o(n)` with
`log* (n / w) + C` rounds bring all rows within the tolerance of the list. -/
theorem lists_fit {r : ℕ} (hr : 0 < r) {u : ℝ} (hu : 0 < u) {n d w : ℕ → ℕ}
    (h : Growing n d u) (hrd : ∀ k, r ≤ d k) (hrw : ∀ k, r ≤ w k)
    (hw : Tendsto (fun k => (w k / n k : ℝ)) atTop (𝓝 0)) {ν : Measure (Fin r → ℝ)}
    [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc : ⨅ μ ∈ region r u, Winf μ ν < ENNReal.ofReal c) :
    ∃ (C : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) (w k) r),
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Winf (rowLaw (X *
        (P k).output (logStar (n k / w k) + C) () X)) (rowLaw (Y k)) ≤ ENNReal.ofReal c})
        atTop (𝓝 0) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨c', hc'0, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  have hc0 : 0 < c := ENNReal.ofReal_pos.1 (bot_le.trans_lt hc2)
  have hcc : c' < c := (ENNReal.ofReal_lt_ofReal_iff hc0).1 hc2
  simp only [iInf_lt_iff] at hc1
  obtain ⟨μ, hμ, hd⟩ := hc1
  have hμP : IsProbabilityMeasure μ := hμ.1
  obtain ⟨π, h1, h2, h3⟩ := Winf_lt hd
  have hπ : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have h5 := measure_univ (μ := μ)
    rwa [← h1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h5
  -- second moments
  have hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞ := by
    obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hY) (ENNReal.ofReal 1) (by simp)).exists
    exact moment_of_near (h.pos k) two_pos
      (hk.trans_lt ((ENNReal.ofReal_lt_ofReal_iff two_pos).2 (by norm_num)))
  have m1 : MemLp Prod.fst 2 π := memLp_of_len measurable_fst (by
    have h6 := region_moment hμ
    rwa [← h1, lintegral_map measurable_len.ennreal_ofReal measurable_fst] at h6)
  have m2 : MemLp Prod.snd 2 π := memLp_of_len measurable_snd (by
    rwa [← h2, lintegral_map measurable_len.ennreal_ofReal measurable_snd] at hν)
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 (growing_points h hu)
  obtain ⟨Z, hZ1, hZ2⟩ := exists_lists h3 m1 m2 h.pos hn (Y := Y) (by rwa [h2])
  rw [h1] at hZ2
  obtain ⟨T, hT, hTp, hTc⟩ := exists_targets h.pos hZ2
  have ha : 0 < (c - c') / √r := div_pos (by linarith) (Real.sqrt_pos.2 hr')
  obtain ⟨C, P, hP⟩ := rows_rounds hr hu h hrd hrw hw hμ hT hTc ha one_pos
  refine ⟨C, P, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
    (fun _ => bot_le) fun k => measure_mono fun X hX => ?_⟩
  rintro ⟨U, -, hU⟩
  refine hX ?_
  set A := X * (P k).output (logStar (n k / w k) + C) () X with hA
  obtain ⟨σ, hσ⟩ := hTp k U
  refine Winf_rows σ fun i => ?_
  have e1 : A i - Y k (σ i) = (A i - T k U i) + (Z k (σ i) - Y k (σ i)) := by rw [hσ i]; abel
  rw [e1]
  refine (len_add_le _ _).trans ?_
  have e2 : √((A i - T k U i) ⬝ᵥ (A i - T k U i)) ≤ c - c' := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    calc (A i - T k U i) ⬝ᵥ (A i - T k U i) ≤ ∑ _j : Fin r, ((c - c') / √r) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Pi.sub_apply, ← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hU i j) 2
      _ = (c - c') ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            Real.sq_sqrt hr'.le]
          field_simp
  linarith [hZ1 k (σ i)]

end Band
