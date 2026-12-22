import Bounded
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Couplings of bounded distance have limits. When the second marginals converge in quadratic
distance, so do the first ones, along an ultrafilter. Thus the least distance `W∞` to the region is
attained, and laws near the region cannot come closer. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access

section moments
variable {r : ℕ}

/-- The root of the second moment. -/
def root (μ : Measure (Fin r → ℝ)) : ℝ≥0∞ := (∫⁻ x, elen x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)

lemma measurable_elen : Measurable (elen : (Fin r → ℝ) → ℝ≥0∞) := by
  unfold elen dotProduct; fun_prop

lemma root_le (μ ν : Measure (Fin r → ℝ)) : root μ ≤ W2 μ ν + root ν := by
  by_contra h
  rw [not_le] at h
  obtain ⟨γ, h1, h2, h3⟩ := exists_cost (lt_tsub_iff_right.2 h)
  refine absurd (lt_tsub_iff_right.1 h3) (not_lt.2 ?_)
  have e1 : root μ = (∫⁻ p, elen p.1 ^ (2 : ℝ) ∂γ) ^ (1 / 2 : ℝ) := by
    rw [root, ← h1, lintegral_map (measurable_elen.pow_const _) measurable_fst]
  have e2 : root ν = (∫⁻ p, elen p.2 ^ (2 : ℝ) ∂γ) ^ (1 / 2 : ℝ) := by
    rw [root, ← h2, lintegral_map (measurable_elen.pow_const _) measurable_snd]
  rw [e1, e2, Access.cost]
  refine le_trans ?_ (ENNReal.lintegral_Lp_add_le (p := 2)
    (f := fun p : (Fin r → ℝ) × (Fin r → ℝ) => elen (p.1 - p.2)) (g := fun p => elen p.2)
    (measurable_elen.comp (measurable_fst.sub measurable_snd)).aemeasurable
    (measurable_elen.comp measurable_snd).aemeasurable (by norm_num))
  refine ENNReal.rpow_le_rpow (lintegral_mono fun p => ENNReal.rpow_le_rpow ?_ (by norm_num))
    (by norm_num)
  have h5 : p.1 = (p.1 - p.2) + p.2 := by abel
  conv_lhs => rw [h5]
  exact elen_add_le _ _

lemma continuous_len : Continuous fun x : Fin r → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop

lemma integral_root (μ : Measure (Fin r → ℝ)) : ∫ x, x ⬝ᵥ x ∂μ = (root μ ^ 2).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => dot_self x)
    continuous_len.aestronglyMeasurable]
  congr 1
  rw [root, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  exact lintegral_congr fun x => by rw [← elen_sq]; norm_num

lemma root_ne_top {ν : Measure (Fin r → ℝ)} (hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞) :
    root ν ≠ ∞ := by
  refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
  simpa only [elen_sq] using hν

/-- Second moments converge with the quadratic distance. -/
lemma moment_tendsto {μ : ℕ → Measure (Fin r → ℝ)} {ν : Measure (Fin r → ℝ)}
    (hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞)
    (h : Tendsto (fun k => W2 (μ k) ν) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, x ⬝ᵥ x ∂(μ k)) atTop (𝓝 (∫ x, x ⬝ᵥ x ∂ν)) := by
  have h0 := root_ne_top hν
  have h1 : Tendsto (fun k => root (μ k)) atTop (𝓝 (root ν)) := by
    have a1 : Tendsto (fun k => root ν - W2 (μ k) ν) atTop (𝓝 (root ν)) := by
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := root ν) (f := atTop (α := ℕ))) h
        (Or.inl h0)
      rwa [tsub_zero] at this
    have a2 : Tendsto (fun k => W2 (μ k) ν + root ν) atTop (𝓝 (root ν)) := by
      have := h.add (tendsto_const_nhds (x := root ν))
      rwa [zero_add] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le a1 a2 (fun k => ?_) fun k => root_le _ _
    have := root_le ν (μ k)
    rw [W2_symm] at this
    exact tsub_le_iff_left.2 this
  simp only [integral_root]
  exact (ENNReal.tendsto_toReal (ENNReal.pow_ne_top h0)).comp
    (((ENNReal.continuous_pow 2).tendsto _).comp h1)

lemma len_two (v w : Fin r → ℝ) : (v + w) ⬝ᵥ (v + w) ≤ 2 * (v ⬝ᵥ v) + 2 * (w ⬝ᵥ w) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i - w i)]

lemma dist_le_len (x y : Fin r → ℝ) : dist x y ≤ √((x - y) ⬝ᵥ (x - y)) := by
  refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.dist_eq]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => (x - y) j * (x - y) j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- Quadratic convergence implies weak convergence. -/
lemma weak_tendsto {μ : ℕ → ProbabilityMeasure (Fin r → ℝ)} {ν : ProbabilityMeasure (Fin r → ℝ)}
    (h : Tendsto (fun k => W2 (μ k : Measure (Fin r → ℝ)) ν) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f ⟨C, hC⟩ ⟨L, hL⟩ => ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (2 * L + 1) / 2 with hδ
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hδ0 : 0 < δ := by positivity
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h) (ENNReal.ofReal (δ / 2))
    (by simpa using hδ0)] with k hk
  obtain ⟨γ, h1, h2, h3⟩ := exists_cost
    (hk.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ0).2 (half_lt_self hδ0)))
  have hγ : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    have h5 := measure_univ (μ := (μ k : Measure (Fin r → ℝ)))
    rwa [← h1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h5
  let s : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p => (p.1 - p.2) ⬝ᵥ (p.1 - p.2)
  have hsc : Continuous s := continuous_len.comp (continuous_fst.sub continuous_snd)
  have hs0 : ∀ p, 0 ≤ s p := fun p => dot_self _
  have h4 : ∫⁻ p, ENNReal.ofReal (s p) ∂γ < ENNReal.ofReal (δ ^ 2) := by
    have h5 := ENNReal.rpow_lt_rpow h3 (z := 2) (by norm_num)
    rw [Access.cost, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hδ0.le (by norm_num), Real.rpow_two] at h5
    simpa only [elen_sq] using h5
  have h5 : Integrable s γ := ⟨hsc.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hs0)]
    exact h4.trans ENNReal.ofReal_lt_top⟩
  have h6 : ∫ p, s p ∂γ ≤ δ ^ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal h5 (Eventually.of_forall hs0)] at h4
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h4).le
  have hfc : Continuous f := hL.continuous
  have hbd : ∀ x, ‖f x‖ ≤ ‖f 0‖ + C := fun x => by
    have h7 := hC x 0
    rw [Real.dist_eq] at h7
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h8 := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have i1 : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) => f p.1) γ :=
    (integrable_const (‖f 0‖ + C)).mono' (hfc.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hbd _)
  have i2 : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) => f p.2) γ :=
    (integrable_const (‖f 0‖ + C)).mono' (hfc.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => hbd _)
  have e1 : ∫ x, f x ∂(μ k : Measure (Fin r → ℝ)) = ∫ p, f p.1 ∂γ := by
    rw [← h1, integral_map measurable_fst.aemeasurable hfc.aestronglyMeasurable]
  have e2 : ∫ x, f x ∂(ν : Measure (Fin r → ℝ)) = ∫ p, f p.2 ∂γ := by
    rw [← h2, integral_map measurable_snd.aemeasurable hfc.aestronglyMeasurable]
  have h7 : ∀ p, |f p.1 - f p.2| ≤ L * (δ + δ⁻¹ * s p) := fun p => by
    have h8 := hL.dist_le_mul p.1 p.2
    rw [Real.dist_eq] at h8
    refine h8.trans (mul_le_mul_of_nonneg_left ((dist_le_len _ _).trans ?_) hL0)
    refine Real.sqrt_le_iff.2 ⟨by have := hs0 p; positivity, ?_⟩
    have h9 : 0 ≤ δ⁻¹ * s p := by have := hs0 p; positivity
    have h10 : s p = δ * (δ⁻¹ * s p) := by field_simp
    change s p ≤ _
    nlinarith [sq_nonneg (δ - δ⁻¹ * s p)]
  rw [Real.dist_eq, e1, e2, ← integral_sub i1 i2]
  calc |∫ p, (f p.1 - f p.2) ∂γ| ≤ ∫ p, |f p.1 - f p.2| ∂γ := abs_integral_le_integral_abs
    _ ≤ ∫ p, L * (δ + δ⁻¹ * s p) ∂γ := integral_mono (i1.sub i2).abs
        (((integrable_const _).add (h5.const_mul _)).const_mul _) h7
    _ = L * (δ + δ⁻¹ * ∫ p, s p ∂γ) := by
        rw [integral_const_mul, integral_add (integrable_const _) (h5.const_mul _),
          integral_const_mul]
        simp
    _ ≤ L * (δ + δ⁻¹ * δ ^ 2) := by gcongr
    _ = 2 * L * δ := by field_simp; ring
    _ < ε := by
        have h9 : (2 * L + 1) * (2 * δ) = ε := by rw [hδ]; field_simp
        nlinarith

end moments

section limits
variable {r : ℕ}

/-- Limits of couplings of bounded distance, when the second marginals converge in quadratic
distance. The first marginals then converge in this distance too. -/
theorem limit_coupling {ν : ProbabilityMeasure (Fin r → ℝ)}
    (hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂(ν : Measure (Fin r → ℝ)) ≠ ∞)
    {γ : ℕ → ProbabilityMeasure ((Fin r → ℝ) × (Fin r → ℝ))} {c : ℝ}
    (h2 : ∀ k : ℕ, W2 ((γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.snd) ν <
      ENNReal.ofReal (1 / ((k : ℝ) + 1)))
    (h3 : ∀ k : ℕ, ∀ᵐ p ∂(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))),
      √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ c + 1 / ((k : ℝ) + 1)) :
    ∃ ρ : ProbabilityMeasure ((Fin r → ℝ) × (Fin r → ℝ)),
      Tendsto γ (hyperfilter ℕ) (𝓝 ρ) ∧
      (ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.snd = ν ∧
      (∀ᵐ p ∂(ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))), √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ c) ∧
      ∀ δ > 0, ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),
        W2 ((γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst)
          ((ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst) ≤ ENNReal.ofReal δ := by
  have hone : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hinv : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  -- the functions in use
  let a : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p => p.1 ⬝ᵥ p.1
  let y : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p => p.2 ⬝ᵥ p.2
  let s : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p => (p.1 - p.2) ⬝ᵥ (p.1 - p.2)
  let q : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p => (p.1 - (2 : ℝ) • p.2) ⬝ᵥ (p.1 - (2 : ℝ) • p.2)
  have ca : Continuous a := continuous_len.comp continuous_fst
  have cy : Continuous y := continuous_len.comp continuous_snd
  have cs : Continuous s := continuous_len.comp (continuous_fst.sub continuous_snd)
  have cq : Continuous q := continuous_len.comp
    (by fun_prop : Continuous fun p : (Fin r → ℝ) × (Fin r → ℝ) => p.1 - (2 : ℝ) • p.2)
  have a0 : ∀ p, 0 ≤ a p := fun p => dot_self _
  have y0 : ∀ p, 0 ≤ y p := fun p => dot_self _
  have s0 : ∀ p, 0 ≤ s p := fun p => dot_self _
  have q0 : ∀ p, 0 ≤ q p := fun p => dot_self _
  have hid : ∀ p, a p + q p = 2 * s p + 2 * y p := fun p => by
    simp only [a, q, s, y, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the second marginals
  have hY0 : Tendsto (fun k => W2 ((γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.snd) ν)
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
    (fun _ => bot_le) fun k => (h2 k).le
  have hYm := moment_tendsto hν hY0
  have eY : ∀ γ' : Measure ((Fin r → ℝ) × (Fin r → ℝ)),
      ∫ x, x ⬝ᵥ x ∂(γ'.map Prod.snd) = ∫ p, y p ∂γ' := fun γ' =>
    integral_map measurable_snd.aemeasurable continuous_len.aestronglyMeasurable
  simp only [eY] at hYm
  have iy : ∀ k, Integrable y (γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) := fun k => by
    refine ⟨cy.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall y0)]
    have h4 := transfer measurable_len dot_self (fun x z => by
      have h5 := len_two (x - z) z
      rwa [sub_add_cancel, add_comm] at h5) (by positivity) (h2 k)
    rw [lintegral_map measurable_len.ennreal_ofReal measurable_snd] at h4
    exact h4.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hν.lt_top,
      ENNReal.ofReal_lt_top⟩)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k, ∫ p, y p ∂(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) ≤ M := by
    obtain ⟨M, hM⟩ := hYm.bddAbove_range
    exact ⟨M, fun k => hM ⟨k, rfl⟩⟩
  have hs1 : ∀ k, ∀ᵐ p ∂(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))), s p ≤ (|c| + 1) ^ 2 :=
    fun k => (h3 k).mono fun p hp => by
      have h4 : √(s p) ≤ |c| + 1 := hp.trans (by linarith [le_abs_self c, hone k])
      rw [← Real.sq_sqrt (s0 p)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  have is : ∀ k, Integrable s (γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) := fun k =>
    (integrable_const ((|c| + 1) ^ 2)).mono' cs.aestronglyMeasurable ((hs1 k).mono fun p hp => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (s0 p)])
  have isum : ∀ k, Integrable (fun p => 2 * s p + 2 * y p)
      (γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) := fun k =>
    ((is k).const_mul 2).add ((iy k).const_mul 2)
  have ia : ∀ k, Integrable a (γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) := fun k =>
    (isum k).mono' ca.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (a0 p)]; linarith [hid p, q0 p])
  have iq : ∀ k, Integrable q (γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) := fun k =>
    (isum k).mono' cq.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (q0 p)]; linarith [hid p, a0 p])
  -- the limit
  have hnorm : ∀ p : (Fin r → ℝ) × (Fin r → ℝ), ‖p‖ ^ 2 ≤ a p + y p := fun p => by
    have h4 : ∀ x : Fin r → ℝ, ‖x‖ ^ 2 ≤ x ⬝ᵥ x := fun x => by
      have h5 := dist_le_len x 0
      rw [dist_zero_right, sub_zero] at h5
      calc ‖x‖ ^ 2 ≤ √(x ⬝ᵥ x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        _ = _ := Real.sq_sqrt (dot_self x)
    rw [Prod.norm_def]
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;> rw [h]
    · linarith [h4 p.1, y0 p]
    · linarith [h4 p.2, a0 p]
  have inorm : ∀ k, Integrable (fun p => ‖p‖ ^ 2) (γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) :=
    fun k => ((ia k).add (iy k)).mono' (by fun_prop) (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hnorm p)
  obtain ⟨ρ, hρ⟩ := limit_exists l inorm (R := 2 * (|c| + 1) ^ 2 + 3 * M) fun k => by
    calc ∫ p, ‖p‖ ^ 2 ∂(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) ≤
          ∫ p, (2 * (|c| + 1) ^ 2 + 3 * y p) ∂(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) := by
          refine integral_mono_ae (inorm k) ((integrable_const _).add ((iy k).const_mul 3)) ?_
          filter_upwards [hs1 k] with p hp
          change ‖p‖ ^ 2 ≤ _
          linarith [hnorm p, hid p, q0 p]
      _ = 2 * (|c| + 1) ^ 2 + 3 * ∫ p, y p ∂(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) := by
          rw [integral_add (integrable_const _) ((iy k).const_mul 3), integral_const_mul 3 y]
          simp
      _ ≤ _ := by linarith [hM k]
  have h2l : (ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.snd = ν := by
    have t1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous γ ρ hρ continuous_snd
    have t2 := (weak_tendsto (μ := fun k => (γ k).map continuous_snd.aemeasurable) hY0).mono_left hl
    exact congrArg (fun μ : ProbabilityMeasure (Fin r → ℝ) => (μ : Measure (Fin r → ℝ)))
      (tendsto_nhds_unique t1 t2)
  have hsρ : ∀ᵐ p ∂(ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))), √(s p) ≤ c := by
    have t1 : ∀ j : ℕ, ∀ᵐ p ∂(ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))),
        √(s p) ≤ c + 1 / ((j : ℝ) + 1) := by
      intro j
      let F : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p => max (√(s p) - (c + 1 / ((j : ℝ) + 1))) 0
      have hF : Continuous F := by fun_prop
      have hF0 : ∀ p, 0 ≤ F p := fun p => le_max_right _ _
      have hz : ∀ k, j ≤ k → F =ᵐ[(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ)))] 0 := fun k hk =>
        (h3 k).mono fun p hp => by
          have h4 : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
            have : (j : ℝ) ≤ k := by exact_mod_cast hk
            gcongr
          have h5 : √(s p) ≤ c + 1 / ((k : ℝ) + 1) := hp
          exact max_eq_right (by linarith)
      have h4 := weak_le (R := 0) (κ := fun k => γ (max j k)) (l := (l : Filter ℕ)) (ρ := ρ)
        (hρ.congr' (((eventually_ge_atTop j).filter_mono hl).mono fun k hk =>
          congrArg γ (max_eq_right hk).symm)) hF hF0
        (fun k => (integrable_zero _ _ _).congr (hz _ (le_max_left _ _)).symm)
        (Eventually.of_forall fun k => by
          rw [integral_congr_ae (hz _ (le_max_left j k))]; simp)
      have h5 := (integral_eq_zero_iff_of_nonneg hF0 h4.1).1
        (le_antisymm h4.2 (integral_nonneg hF0))
      filter_upwards [h5] with p hp
      have h6 : √(s p) - (c + 1 / ((j : ℝ) + 1)) ≤ F p := le_max_left _ _
      rw [hp] at h6
      simp only [Pi.zero_apply] at h6
      linarith
    filter_upwards [ae_all_iff.2 t1] with p hp
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    linarith [hp j]
  -- second moments of the first marginals
  have key : ∀ {F : (Fin r → ℝ) × (Fin r → ℝ) → ℝ}, Continuous F → (∀ p, 0 ≤ F p) →
      (∀ k, Integrable F (γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ)))) → ∀ ε > 0,
      ∀ᶠ k in (l : Filter ℕ), ∫ p, F p ∂(ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))) - ε <
        ∫ p, F p ∂(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))) := by
    intro F hF hF0 hFi ε hε
    by_contra h
    have h4 := (weak_le hρ hF hF0 hFi ((Ultrafilter.eventually_not.2 h).mono fun k hk =>
      not_lt.1 hk)).2
    linarith
  have hyρ : Integrable y (ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))) ∧
      ∫ p, y p ∂(ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))) ≤ M :=
    weak_le hρ cy y0 iy (Eventually.of_forall hM)
  have hs2 : ∀ᵐ p ∂(ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))), s p ≤ (|c| + 1) ^ 2 :=
    hsρ.mono fun p hp => by
      have h4 : √(s p) ≤ |c| + 1 := hp.trans (by linarith [le_abs_self c])
      rw [← Real.sq_sqrt (s0 p)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  have hsρi : Integrable s (ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))) :=
    (integrable_const ((|c| + 1) ^ 2)).mono' cs.aestronglyMeasurable (hs2.mono fun p hp => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (s0 p)])
  have hDt : Tendsto (fun k => ∫ p, s p ∂(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ)))) l
      (𝓝 (∫ p, s p ∂(ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))))) := by
    let g : BoundedContinuousFunction ((Fin r → ℝ) × (Fin r → ℝ)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun p => min (s p) ((|c| + 1) ^ 2))
        (cs.min continuous_const) ((|c| + 1) ^ 2) fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (s0 p) (by positivity))]
          exact min_le_right _ _
    have h4 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ g
    have h5 : ∀ γ' : Measure ((Fin r → ℝ) × (Fin r → ℝ)), (∀ᵐ p ∂γ', s p ≤ (|c| + 1) ^ 2) →
        ∫ p, g p ∂γ' = ∫ p, s p ∂γ' := fun γ' h' =>
      integral_congr_ae (h'.mono fun p hp => min_eq_left hp)
    rw [h5 _ hs2] at h4
    exact h4.congr fun k => h5 _ (hs1 k)
  have eyρ : ∫ p, y p ∂(ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))) =
      ∫ x, x ⬝ᵥ x ∂(ν : Measure (Fin r → ℝ)) := by rw [← h2l, eY]
  have isumρ : Integrable (fun p => 2 * s p + 2 * y p)
      (ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))) := (hsρi.const_mul 2).add (hyρ.1.const_mul 2)
  have iaρ : Integrable a (ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))) :=
    isumρ.mono' ca.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (a0 p)]; linarith [hid p, q0 p])
  have iqρ : Integrable q (ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))) :=
    isumρ.mono' cq.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (q0 p)]; linarith [hid p, a0 p])
  have split : ∀ γ' : Measure ((Fin r → ℝ) × (Fin r → ℝ)), Integrable a γ' → Integrable q γ' →
      Integrable s γ' → Integrable y γ' →
      ∫ p, a p ∂γ' + ∫ p, q p ∂γ' = 2 * ∫ p, s p ∂γ' + 2 * ∫ p, y p ∂γ' := by
    intro γ' j1 j2 j3 j4
    rw [← integral_add j1 j2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (j3.const_mul 2) (j4.const_mul 2)]
    exact integral_congr_ae (Eventually.of_forall hid)
  have hA : Tendsto (fun k => ∫ p, a p ∂(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ)))) l
      (𝓝 (∫ p, a p ∂(ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hYl := (hYm.mono_left hl)
    rw [← eyρ] at hYl
    filter_upwards [key ca a0 ia (ε / 8) (by positivity), key cq q0 iq (ε / 8) (by positivity),
      (Metric.tendsto_nhds.1 hDt) (ε / 8) (by positivity),
      (Metric.tendsto_nhds.1 hYl) (ε / 8) (by positivity)] with k k1 k2 k3 k4
    rw [Real.dist_eq, abs_lt] at k3 k4
    have k5 := split _ (ia k) (iq k) (is k) (iy k)
    have k6 := split _ iaρ iqρ hsρi hyρ.1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [k3.1, k3.2, k4.1, k4.2]
  -- the first marginals converge in quadratic distance
  have eA : ∀ γ' : Measure ((Fin r → ℝ) × (Fin r → ℝ)),
      ∫ x, x ⬝ᵥ x ∂(γ'.map Prod.fst) = ∫ p, a p ∂γ' := fun γ' =>
    integral_map measurable_fst.aemeasurable continuous_len.aestronglyMeasurable
  have hW : ∀ δ > 0, ∀ᶠ k in (l : Filter ℕ),
      W2 ((γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst)
        ((ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst) ≤ ENNReal.ofReal δ := by
    intro δ hδ
    refine W2_tendsto (μ := fun k => (γ k).map continuous_fst.aemeasurable)
      (ν := ρ.map continuous_fst.aemeasurable)
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous γ ρ hρ continuous_fst)
      (fun k => ?_) ?_ ?_ hδ
    · exact (integrable_map_measure continuous_len.aestronglyMeasurable
        measurable_fst.aemeasurable).2 (ia k)
    · exact (integrable_map_measure continuous_len.aestronglyMeasurable
        measurable_fst.aemeasurable).2 iaρ
    · change Tendsto (fun k => ∫ x, x ⬝ᵥ x ∂((γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map
        Prod.fst)) _ (𝓝 (∫ x, x ⬝ᵥ x ∂((ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst)))
      simp only [eA]
      exact hA
  exact ⟨ρ, hρ, h2l, hsρ, hW⟩

/-- **Limits of couplings of bounded distance to laws near the region.** -/
theorem limit_matched {ν : ProbabilityMeasure (Fin r → ℝ)} {u : ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂(ν : Measure (Fin r → ℝ)) ≠ ∞)
    {γ : ℕ → ProbabilityMeasure ((Fin r → ℝ) × (Fin r → ℝ))} {c : ℝ}
    (h1 : ∀ k : ℕ, distW2 ((γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst)
      (region r u) < ENNReal.ofReal (1 / ((k : ℝ) + 1)))
    (h2 : ∀ k : ℕ, W2 ((γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.snd) ν <
      ENNReal.ofReal (1 / ((k : ℝ) + 1)))
    (h3 : ∀ k : ℕ, ∀ᵐ p ∂(γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))),
      √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ c + 1 / ((k : ℝ) + 1)) :
    ∃ μ ∈ region r u, Winf μ ν ≤ ENNReal.ofReal c := by
  obtain ⟨ρ, -, h2l, hsρ, hW⟩ := limit_coupling hν h2 h3
  have hinv : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  have hl : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hμP : IsProbabilityMeasure ((ρ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  refine ⟨_, ⟨hμP, fun ε hε => ?_⟩, Winf_le rfl h2l hsρ⟩
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (3 * δ) < ε := by
    rcases eq_or_ne ε ∞ with rfl | h
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · have h4 := ENNReal.toReal_pos hε.ne' h
      refine ⟨ε.toReal / 4, by positivity, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) h]; linarith
  obtain ⟨k, k1, k2⟩ := ((hW δ hδ).and (((ENNReal.tendsto_nhds_zero.1 hinv) (ENNReal.ofReal δ)
    (by simpa using hδ)).filter_mono hl)).exists
  have k3 := (h1 k).trans_le k2
  rw [region, distW2_closure _ _ fun ν' hν' => outputs_prob _ hν'] at k3
  simp only [distW2, iInf_lt_iff] at k3
  obtain ⟨ν', hν', k4⟩ := k3
  have hγP : IsProbabilityMeasure ((γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  refine ⟨ν', hν', (W2_triangle _ ((γ k : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map
    Prod.fst) _).trans_lt (lt_of_le_of_lt ?_ hδε)⟩
  rw [W2_symm]
  refine (add_le_add k1 k4.le).trans ?_
  rw [← ENNReal.ofReal_add hδ.le hδ.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end limits

end Band
