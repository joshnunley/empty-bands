import WideLists

/-! The region for unrestricted search is weakly compact, as stated in Section 2. The constant price
bounds the second moments of all laws in the region at once. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix WithLp
open Projection.Law (Sched System Systems Joint)
open scoped ENNReal
namespace Band

variable {r : ℕ} (Z : Systems r (Measure.dirac (0 : ℝ))) {u : ℝ}

/-- The cost for the constant price is the second moment. -/
lemma flat_cost {D : Z.Ω (flat r) → EuclideanSpace ℝ (Fin r)} (hD : MemLp D 2 (Z.μ (flat r))) :
    (Z.sys (flat r)).cost D = ∫ ω, ‖D ω‖ ^ 2 ∂(Z.μ (flat r)) := by
  have h0 : (flat r).price 0 = 1 := by simp [Sched.price, Sched.inv, flat]
  have hi : ∀ i, Integrable (fun ω => D ω i * D ω i) (Z.μ (flat r)) := fun i => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hD).integrable_sq
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp [pow_two]
  have h1 : ∀ j, (flat r).lam j = 0 := fun _ => rfl
  rw [System.cost, h0, one_mul]
  simp only [h1, zero_mul, Finset.sum_const_zero, add_zero, Matrix.trace, diag_apply,
    Projection.Law.second, of_apply]
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => (pow_two _).symm

/-- **The second moments in the region are bounded.** -/
theorem wide_moment : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ∈ wideRegion Z u,
    ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂μ ≤ ENNReal.ofReal C := by
  let P := Z.μ (flat r)
  let Y : System (flat r) (Measure.dirac (0 : ℝ)) P := Z.sys (flat r)
  let G := Y.B (flat r).m
  have hG : MemLp G 2 P := flat_memLp Z
  have hb := (flat r).budget_nonneg
  have hG0 : 0 ≤ ∫ ω, ‖G ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2 * ∫ ω, ‖G ω‖ ^ 2 ∂P + 2 * u ^ 2 * ((flat r).budget + 1), by positivity,
    fun μ hμ => ?_⟩
  have h1 : Y.least u (μ.map asJoint) < ENNReal.ofReal ((flat r).budget + 1) :=
    (hμ (flat r)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  simp only [System.least, iInf_lt_iff] at h1
  obtain ⟨D, ⟨-, hD, hlaw⟩, hc⟩ := h1
  have hc' : ∫ ω, ‖D ω‖ ^ 2 ∂P < (flat r).budget + 1 := by
    rw [← flat_cost Z hD]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hc
  let g : Joint ℝ r → ℝ≥0∞ := fun z => ENNReal.ofReal (z.snd.ofLp ⬝ᵥ z.snd.ofLp)
  have hg : Measurable g := by unfold g dotProduct; fun_prop
  have hmark : Measurable Y.mark := Y.mark_meas.mono (Y.F.le _) le_rfl
  have hV : AEMeasurable (fun ω => (toLp 2 (Y.mark ω, G ω + u • D ω) : Joint ℝ r)) P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable
      (hmark.aemeasurable.prodMk (hG.1.aemeasurable.add (hD.1.aemeasurable.const_smul u)))
  have i1 : Integrable (fun ω => ‖G ω‖ ^ 2) P := hG.integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun ω => ‖D ω‖ ^ 2) P := hD.integrable_norm_pow (by norm_num)
  calc ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂μ = ∫⁻ z, g z ∂(μ.map asJoint) :=
        (lintegral_map hg asJoint_cont.measurable).symm
    _ = ∫⁻ ω, g (toLp 2 (Y.mark ω, G ω + u • D ω)) ∂P := by
        rw [← hlaw]; exact lintegral_map' hg.aemeasurable hV
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * ‖G ω‖ ^ 2 + 2 * u ^ 2 * ‖D ω‖ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        have e : (G ω + u • D ω).ofLp ⬝ᵥ (G ω + u • D ω).ofLp = ‖G ω + u • D ω‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp only [dotProduct, pow_two]
        change (G ω + u • D ω).ofLp ⬝ᵥ (G ω + u • D ω).ofLp ≤ _
        rw [e]
        have h2 := norm_add_le (G ω) (u • D ω)
        rw [norm_smul, Real.norm_eq_abs] at h2
        have h3 : ‖G ω + u • D ω‖ ^ 2 ≤ (‖G ω‖ + |u| * ‖D ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        nlinarith [sq_nonneg (‖G ω‖ - |u| * ‖D ω‖), sq_abs u]
    _ = ENNReal.ofReal (∫ ω, (2 * ‖G ω‖ ^ 2 + 2 * u ^ 2 * ‖D ω‖ ^ 2) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal ((i1.const_mul 2).add (i2.const_mul _))
          (Eventually.of_forall fun ω =>
            (by positivity : 0 ≤ 2 * ‖G ω‖ ^ 2 + 2 * u ^ 2 * ‖D ω‖ ^ 2))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (i1.const_mul 2) (i2.const_mul _), integral_const_mul,
          integral_const_mul]
        have := mul_le_mul_of_nonneg_left hc'.le (by positivity : 0 ≤ 2 * u ^ 2)
        linarith

/-- A weakly closed set of laws with bounded second moments is weakly compact. -/
lemma compact_of_moment {A : Set (ProbabilityMeasure (Fin r → ℝ))} (hA : IsClosed A) {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ μ ∈ A, ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂(μ : Measure (Fin r → ℝ)) ≤
      ENNReal.ofReal C) : IsCompact A := by
  refine IsCompact.of_isClosed_subset (isCompact_closure_of_isTightMeasureSet ?_) hA subset_closure
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hT
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hT
  set R := (C + 1) / ε.toReal
  have hR : 0 < R := by positivity
  refine ⟨Metric.closedBall 0 √R, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have h1 : (Metric.closedBall (0 : Fin r → ℝ) √R)ᶜ ⊆
      {x | ENNReal.ofReal R ≤ ENNReal.ofReal (x ⬝ᵥ x)} := by
    intro x hx
    rw [mem_compl_iff, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _),
      not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : R ≤ x i * x i := by
      have h3 := Real.lt_sq_of_sqrt_lt (not_le.1 hi)
      rw [Real.norm_eq_abs, sq_abs, pow_two] at h3
      exact h3.le
    exact h2.trans (Finset.single_le_sum (f := fun i => x i * x i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ i))
  have h2 : ENNReal.ofReal R * (μ : Measure (Fin r → ℝ)) (Metric.closedBall 0 √R)ᶜ ≤
      ENNReal.ofReal R * ε := by
    refine (mul_le_mul_right (measure_mono h1) _).trans ?_
    refine (mul_meas_ge_le_lintegral (by unfold dotProduct; fun_prop) _).trans ((hm _ hμ).trans ?_)
    rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul hR.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_cancel₀ _ he.ne']
    linarith
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hR).ne' ENNReal.ofReal_ne_top).1 h2

/-- **The region for unrestricted search is weakly compact.** -/
theorem wide_compact (hu : u ≠ 0) :
    IsCompact {μ : ProbabilityMeasure (Fin r → ℝ) | (μ : Measure (Fin r → ℝ)) ∈ wideRegion Z u} := by
  obtain ⟨C, hC, hm⟩ := wide_moment Z (u := u)
  exact compact_of_moment (wide_closed Z hu) hC fun μ hμ => hm _ hμ

end Band
