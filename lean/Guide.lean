import Partner

/-! Good lists of points and partners. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix unitInterval
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

lemma vanish_union {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] {P : ∀ n, Measure (E n)}
    {A B : ∀ n, Set (E n)} (hA : Tendsto (fun n => P n (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n => P n (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => P n (A n ∪ B n)) atTop (𝓝 0) := by
  have h := hA.add hB
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun n => measure_union_le _ _

lemma dot_le_norm {r : ℕ} (v : Fin r → ℝ) : v ⬝ᵥ v ≤ r * ‖v‖ ^ 2 := by
  calc v ⬝ᵥ v ≤ ∑ _j : Fin r, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v j) 2
    _ = _ := by simp

lemma norm_sq_le_dot {r : ℕ} (v : Fin r → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have h : ‖v‖ ≤ √(v ⬝ᵥ v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [Real.sq_sqrt (dot_nonneg' v)] at h1

lemma dist_le_dot {r : ℕ} (a b : (Fin r → ℝ) × I) :
    dist a b ^ 2 ≤ (vecCons (a.2 : ℝ) a.1 - vecCons (b.2 : ℝ) b.1 : Fin (r + 1) → ℝ) ⬝ᵥ
      (vecCons (a.2 : ℝ) a.1 - vecCons (b.2 : ℝ) b.1) := by
  have h1 : (vecCons (a.2 : ℝ) a.1 - vecCons (b.2 : ℝ) b.1 : Fin (r + 1) → ℝ) ⬝ᵥ
      (vecCons (a.2 : ℝ) a.1 - vecCons (b.2 : ℝ) b.1) =
      ((a.2 : ℝ) - b.2) ^ 2 + (a.1 - b.1) ⬝ᵥ (a.1 - b.1) := by
    simp [dotProduct, Fin.sum_univ_succ, sq]
  have h2 := norm_sq_le_dot (a.1 - b.1)
  have h3 := dot_nonneg' (a.1 - b.1)
  rw [h1, Prod.dist_eq]
  rcases max_cases (dist a.1 b.1) (dist a.2 b.2) with h | h
  · rw [h.1, dist_eq_norm]
    nlinarith [sq_nonneg ((a.2 : ℝ) - b.2)]
  · rw [h.1, Subtype.dist_eq, Real.dist_eq, sq_abs]
    linarith

/-- The change of a function that is close to a function with bounded slope. -/
lemma change_le {r : ℕ} {F g : (Fin r → ℝ) × I → Fin r → ℝ} {ε K : ℝ} (hK : 0 ≤ K)
    (h : ∀ a b, ‖g a - g b‖ ^ 2 ≤ ε + K * dist a b ^ 2) (a b : (Fin r → ℝ) × I) :
    (F a - F b) ⬝ᵥ (F a - F b) ≤ 3 * r * (‖F a - g a‖ ^ 2 + ‖F b - g b‖ ^ 2 + ε +
      K * ((vecCons (a.2 : ℝ) a.1 - vecCons (b.2 : ℝ) b.1 : Fin (r + 1) → ℝ) ⬝ᵥ
        (vecCons (a.2 : ℝ) a.1 - vecCons (b.2 : ℝ) b.1))) := by
  have h1 : ‖F a - F b‖ ≤ ‖F a - g a‖ + ‖g a - g b‖ + ‖F b - g b‖ := by
    have e : F a - F b = (F a - g a) + (g a - g b) - (F b - g b) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖F a - g a‖ + ‖g a - g b‖ + ‖F b - g b‖) ^ 2 ≤
      3 * (‖F a - g a‖ ^ 2 + ‖g a - g b‖ ^ 2 + ‖F b - g b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖F a - g a‖ - ‖g a - g b‖), sq_nonneg (‖F a - g a‖ - ‖F b - g b‖),
      sq_nonneg (‖g a - g b‖ - ‖F b - g b‖)]
  have h4 := (h a b).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (dist_le_dot a b) hK))
  calc _ ≤ r * ‖F a - F b‖ ^ 2 := dot_le_norm _
    _ ≤ r * (3 * (‖F a - g a‖ ^ 2 + ‖F b - g b‖ ^ 2 + ε +
      K * ((vecCons (a.2 : ℝ) a.1 - vecCons (b.2 : ℝ) b.1 : Fin (r + 1) → ℝ) ⬝ᵥ
        (vecCons (a.2 : ℝ) a.1 - vecCons (b.2 : ℝ) b.1)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)
    _ = _ := by ring

/-- **Good lists.** Let the pairs of a point `x` of `μ` and `F (x, U)`, for a uniform variable `U`,
have mean square distance below `e`. There are lists of points and uniform entries with the right
joint laws, for which `F` changes little in mean square when the points and entries change little,
and whose points can be used again with new uniform entries. -/
theorem exists_guides {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    {F : (Fin r → ℝ) × I → Fin r → ℝ} (hF : Measurable F) (h1 : MemLp (fun x => x) 2 μ)
    (h2 : MemLp F 2 (μ.prod volume)) {e : ℝ}
    (he : ∫ p, (p.1 - F p) ⬝ᵥ (p.1 - F p) ∂(μ.prod volume) < e) :
    ∃ z : ∀ n, Fin n → (Fin r → ℝ) × I,
      (∀ δ > 0, ∀ᶠ n in atTop, W2 (rowLaw fun i => (z n i).1) μ < ENNReal.ofReal δ) ∧
      (∀ δ > 0, ∀ᶠ n in atTop, W2 (rowLaw (tagged (fun i => (z n i).1) fun i => (z n i).2))
        (tagLaw μ) < ENNReal.ofReal δ) ∧
      (∀ δ > 0, ∀ᶠ n in atTop, W2 (rowLaw fun i => F (z n i)) ((μ.prod volume).map F) <
        ENNReal.ofReal δ) ∧
      (∀ᶠ n : ℕ in atTop, ∑ i, ((z n i).1 - F (z n i)) ⬝ᵥ ((z n i).1 - F (z n i)) ≤ n * e) ∧
      (∀ ε > 0, ∃ K, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ α β : Equiv.Perm (Fin n),
        ∑ i, (F (z n (α i)) - F (z n (β i))) ⬝ᵥ (F (z n (α i)) - F (z n (β i))) ≤
          n * ε + K * ∑ i, (tagged (fun i => (z n i).1) (fun i => (z n i).2) (α i) -
            tagged (fun i => (z n i).1) (fun i => (z n i).2) (β i)) ⬝ᵥ
            (tagged (fun i => (z n i).1) (fun i => (z n i).2) (α i) -
              tagged (fun i => (z n i).1) (fun i => (z n i).2) (β i))) ∧
      (∀ δ > 0, ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n => (volume : Measure I))
        {U | ENNReal.ofReal δ ≤ W2 (rowLaw (tagged (fun i => (z n i).1) U)) (tagLaw μ)} ≤
          ENNReal.ofReal δ) := by
  let ρ : Measure ((Fin r → ℝ) × I) := μ.prod volume
  let t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have ht : ∀ m, 0 < t m := fun m => by positivity
  have htl : ∀ δ > 0, ∃ m, t m < δ := fun δ hδ => exists_nat_one_div_lt hδ
  choose g hgc hgs hg2 hgF using fun m => exists_smooth (μ := μ) h2 (ht m)
  have m3 : MemLp (fun p : (Fin r → ℝ) × I => p.1) 2 ρ :=
    h1.comp_measurePreserving measurePreserving_fst
  have hfst : ρ.map Prod.fst = μ := measurePreserving_fst.map_eq
  let c1 : (Fin r → ℝ) × I → ℝ := fun p => (p.1 - F p) ⬝ᵥ (p.1 - F p)
  let c2 : ℕ → (Fin r → ℝ) × I → ℝ := fun m p => ‖F p - g m p‖ ^ 2
  have i1 : Integrable c1 ρ := integrable_len (m3.sub h2)
  have hc1 : Measurable c1 := measurable_len.comp (measurable_fst.sub hF)
  have i2 : ∀ m, Integrable (c2 m) ρ := fun m => (h2.sub (hg2 m)).integrable_norm_pow two_ne_zero
  have hc2 : ∀ m, Measurable (c2 m) := fun m => (hF.sub (hgc m).measurable).norm.pow_const 2
  let P : ∀ n : ℕ, Measure (Fin n → (Fin r → ℝ) × I) := fun n => Measure.pi fun _ => ρ
  have b1 := fun m => empirical_prob ρ measurable_fst m3 (ht m)
  have b2 := fun m => empirical_prob ρ measurable_vecCons (memLp_tagged h1) (ht m)
  have b3 := fun m => empirical_prob ρ hF h2 (ht m)
  have b4 := fun m => average_prob ρ hc1 i1 (ht m)
  have b5 := fun m => average_prob ρ (hc2 m) (i2 m) (ht m)
  have b6 := fun m => second_sample μ h1 (ht m)
  obtain ⟨z, hz⟩ := exists_good P (fun m => vanish_union (b1 m) (vanish_union (b2 m)
    (vanish_union (b3 m) (vanish_union (b4 m) (vanish_union (b5 m) (b6 m))))))
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hz
  have small : ∀ {a : ℝ≥0∞} {m : ℕ} {δ : ℝ}, t m < δ → a < ENNReal.ofReal (t m) →
      a < ENNReal.ofReal δ := fun h k => k.trans_le (ENNReal.ofReal_le_ofReal h.le)
  refine ⟨z, fun δ hδ => ?_, fun δ hδ => ?_, fun δ hδ => ?_, ?_, fun ε hε => ?_, fun δ hδ => ?_⟩
  · obtain ⟨m, hm⟩ := htl δ hδ
    filter_upwards [hz m] with n hn
    have h3 := small hm hn.1
    rwa [hfst] at h3
  · obtain ⟨m, hm⟩ := htl δ hδ
    filter_upwards [hz m] with n hn
    exact small hm hn.2.1
  · obtain ⟨m, hm⟩ := htl δ hδ
    filter_upwards [hz m] with n hn
    exact small hm hn.2.2.1
  · obtain ⟨m, hm⟩ := htl _ (sub_pos.2 he)
    filter_upwards [hz m, eventually_gt_atTop 0] with n hn hn0
    have h3 := (abs_lt.1 hn.2.2.2.1).2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h4 : (n : ℝ)⁻¹ * ∑ i, c1 (z n i) ≤ e := by linarith
    rwa [inv_mul_le_iff₀ hn'] at h4
  · obtain ⟨m, hm⟩ := htl (ε / (24 * (r + 1))) (by positivity)
    obtain ⟨K, hK, hslope⟩ := exists_slope (hgc m) (hgs m)
      (show 0 < ε / (6 * (r + 1)) by positivity)
    refine ⟨3 * r * K, by positivity, ?_⟩
    filter_upwards [hz m, eventually_gt_atTop 0] with n hn hn0 α β
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h3 := (abs_lt.1 hn.2.2.2.2.1).2
    have h4 : (n : ℝ)⁻¹ * ∑ i, c2 m (z n i) ≤ 2 * t m := by linarith [hgF m]
    rw [inv_mul_le_iff₀ hn'] at h4
    have h5 : ∀ α : Equiv.Perm (Fin n), ∑ i, ‖F (z n (α i)) - g m (z n (α i))‖ ^ 2 ≤
        n * (2 * t m) := fun α => by
      rw [Equiv.sum_comp α fun i => ‖F (z n i) - g m (z n i)‖ ^ 2]
      exact h4
    have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      change_le hK hslope (F := F) (z n (α i)) (z n (β i))
    refine h6.trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h7 : 3 * (r : ℝ) * (n * (2 * t m) + n * (2 * t m) + n * (ε / (6 * (r + 1)))) ≤ n * ε := by
      have h8 : 4 * t m + ε / (6 * (r + 1)) ≤ ε / (3 * (r + 1)) := by
        have h9 : 4 * (ε / (24 * (r + 1))) + ε / (6 * (r + 1)) = ε / (3 * ((r : ℝ) + 1)) := by
          field_simp; ring
        linarith
      calc 3 * (r : ℝ) * (n * (2 * t m) + n * (2 * t m) + n * (ε / (6 * (r + 1)))) =
            n * (3 * r * (4 * t m + ε / (6 * (r + 1)))) := by ring
        _ ≤ n * (3 * (r + 1) * (ε / (3 * (r + 1)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hn'.le
          refine mul_le_mul (by linarith) h8 ?_ (by positivity)
          have := ht m
          positivity
        _ = n * ε := by field_simp
    have h8 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h5 α) (h5 β))
      (le_refl ((n : ℝ) * (ε / (6 * (r + 1)))))) (show 0 ≤ 3 * (r : ℝ) by positivity)
    have h9 : ∀ S : ℝ, 3 * (r : ℝ) * K * S = 3 * r * (K * S) := fun S => by ring
    rw [h9, mul_add (3 * (r : ℝ))]
    exact add_le_add (h8.trans h7) le_rfl
  · obtain ⟨m, hm⟩ := htl δ hδ
    filter_upwards [hz m] with n hn
    refine le_trans (measure_mono fun U hU => ?_) (small hm hn.2.2.2.2.2).le
    exact (ENNReal.ofReal_le_ofReal hm.le).trans hU

end Band
