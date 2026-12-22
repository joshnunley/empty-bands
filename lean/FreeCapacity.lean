import FreeSearch

/-! The capacity of unrestricted search is the reciprocal of the height. Two facts about the
projections of Gaussian data enter as hypotheses, for sequences of sizes with at least linear
growth. Both are results of the projection pursuit paper. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **First fact.** Every law in the region is approached in quadratic distance by projections of
the data, with probability tending to one. -/
def Motion.Reached (M : Motion P) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ n d : ℕ → ℕ, Growing n d u → (∀ k, k ≤ n k) → ∀ μ ∈ M.search u, ∀ ε > 0,
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ ∃ Q : Mat (d k) 1,
      Frame Q ∧ W2 (rowLaw (X * Q)) μ < ENNReal.ofReal ε}) atTop (𝓝 0)

/-- **Second fact.** For Gaussian data of all sizes on a common probability space, almost surely
every weak limit point of projections belongs to the region. -/
def Motion.Trapped (M : Motion P) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ (n d : ℕ → ℕ) (h : Growing n d u), (∀ k, k ≤ n k) →
    ∃ (E : Type) (_ : MeasurableSpace E) (R : Measure E) (_ : IsProbabilityMeasure R)
      (X : ∀ k, E → Mat (n k) (d k)), (∀ k, Measurable (X k)) ∧
      (∀ k, R.map (X k) = gmat (Fin (n k)) (Fin (d k))) ∧
      ∀ᵐ ω ∂R, ∀ Q : ∀ k, Mat (d k) 1, (∀ k, Frame (Q k)) →
        ∀ μ : ProbabilityMeasure (Fin 1 → ℝ),
          MapClusterPt μ atTop (fun k => rowProb (h.pos k) (X k ω * Q k)) →
            (μ : Measure _) ∈ M.search u
end

/-- Limits along proportional sizes can be checked for sizes with linear growth. -/
lemma along_sizes {α : ℝ} (hα : 0 < α) {f : ℕ → ℕ → ℝ} {y : ℝ}
    (key : ∀ n d : ℕ → ℕ, (∀ k, k ≤ n k) → (∀ k, 0 < n k ∧ 0 < d k) → Proportional atTop n d α →
      Tendsto (fun k => f (n k) (d k)) atTop (𝓝 y))
    {n d : ℕ → ℕ} (h : Proportional atTop n d α) :
    Tendsto (fun k => f (n k) (d k)) atTop (𝓝 y) := by
  have hd : Tendsto (fun k => (d k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.large
  have hn : Tendsto n atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ((h.ratio.pos_mul_atTop hα hd).congr' ?_)
    filter_upwards [hd.eventually_gt_atTop 0] with k hk
    rw [div_mul_cancel₀ _ hk.ne']
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : ∀ j : ℕ, ∃ i, j ≤ i ∧ j + 1 ≤ n (ns i) ∧ 1 ≤ d (ns i) := fun j =>
    ((eventually_ge_atTop j).and (((hn.comp hns).eventually_ge_atTop (j + 1)).and
      ((h.large.comp hns).eventually_ge_atTop 1))).exists
  choose ms h2 h3 h4 using h1
  have h5 : Tendsto (fun j => ns (ms j)) atTop atTop := hns.comp (tendsto_atTop_mono h2 tendsto_id)
  exact ⟨ms, key (fun j => n (ns (ms j))) (fun j => d (ns (ms j)))
    (fun j => (Nat.le_succ j).trans (h3 j)) (fun j => ⟨(Nat.succ_pos j).trans_le (h3 j), h4 j⟩)
    ⟨h.large.comp h5, h.ratio.comp h5⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : Motion P)

/-- **Capacity of unrestricted search.** It is the reciprocal of the height, the supremum over
normalized prices of the least cost of leaving the band. -/
theorem Motion.free_capacity {a : ℝ} (ha : 0 < a) (hr : M.Reached) (ht : M.Trapped) :
    IsSearchCapacity a (1 / (M.height a).toReal) := by
  have hfin : M.height a ≠ ⊤ := ((M.height_le a).trans_lt ENNReal.ofReal_lt_top).ne
  have hpos : 0 < (M.height a).toReal := ENNReal.toReal_pos (M.height_pos ha).ne' hfin
  intro α hα n d h
  have hu0 : 0 < √(1 / α) := Real.sqrt_pos.2 (by positivity)
  have hu2 : √(1 / α) ^ 2 = 1 / α := Real.sq_sqrt (by positivity)
  refine ⟨fun hlt => along_sizes hα (fun n d hk hp h => ?_) h,
    fun hlt => along_sizes hα (fun n d hk hp h => ?_) h⟩
  · have hg := Proportional.growing hα hp h
    have hh : M.height a < ENNReal.ofReal (√(1 / α) ^ 2) := by
      rw [hu2, ENNReal.lt_ofReal_iff_toReal_lt hfin, lt_one_div hpos hα]; exact hlt
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (M.search_wins ha hu0 hh hg (hr _ hu0 n d hg hk))
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rw [ENNReal.toReal_zero, sub_zero] at h2
    refine h2.congr fun k => ?_
    rw [success_eq]
    have h3 := probReal_compl_eq_one_sub (μ := gmat (Fin (n k)) (Fin (d k)))
      (wins_measurable a (n k) (d k)).compl
    rw [compl_compl] at h3
    exact h3.symm
  · have hg := Proportional.growing hα hp h
    have hh : ENNReal.ofReal (√(1 / α) ^ 2) < M.height a := by
      rw [hu2, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin, one_div_lt hα hpos]
      exact hlt
    obtain ⟨E, _, R, _, X, h1, h2, h3⟩ := ht _ hu0 n d hg hk
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (M.search_loses hu0 hh hg (fun k => (hp k).2) h1 h2 h3)
    rw [ENNReal.toReal_zero] at h4
    exact h4.congr fun k => (success_eq _ _ _).symm

/-- **Equation (3) for the capacity of unrestricted search.** The capacity satisfies
`p α = log (1 / a) + log (log (1 / a)) + O(1)`, where `p` is the Gaussian mass of the band. -/
theorem Motion.free_expansion (hr : M.Reached) (ht : M.Trapped) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), |band a * (1 / (M.height a).toReal) -
      (Real.log (1 / a) + Real.log (Real.log (1 / a)))| ≤ C := by
  obtain ⟨C, h⟩ := search_capacity
  refine ⟨C, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with a h1 ha
  have hfin : M.height a ≠ ⊤ := ((M.height_le a).trans_lt ENNReal.ofReal_lt_top).ne
  exact h1 _ (one_div_pos.2 (ENNReal.toReal_pos (M.height_pos ha).ne' hfin))
    (M.free_capacity ha hr ht)

end Band
