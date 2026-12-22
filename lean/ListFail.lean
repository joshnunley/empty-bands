import Compact
import RoundFail
import Necessity

/-! Theorem 3, lower bounds: the least distance to the region cannot be improved with `o(d)`
columns, and bounded lists need as many rounds as the band. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access Access.Exposure

section near
variable {r : ℕ}

lemma ofReal_step (k : ℕ) : 0 < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
  ENNReal.ofReal_pos.2 (by positivity)

/-- **The least distance to the region is attained.** -/
theorem exists_nearest {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν] {u : ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞) (hfin : ⨅ μ ∈ region r u, Winf μ ν ≠ ∞) :
    ∃ μ ∈ region r u, Winf μ ν = ⨅ μ ∈ region r u, Winf μ ν := by
  set b := ⨅ μ ∈ region r u, Winf μ ν with hb
  have h1 : ∀ k : ℕ, ∃ γ : ProbabilityMeasure ((Fin r → ℝ) × (Fin r → ℝ)),
      (γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst ∈ region r u ∧
      (γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.snd = ν ∧
      ∀ᵐ p ∂(γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))),
        √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ b.toReal + 1 / ((k : ℝ) + 1) := by
    intro k
    have h2 : b < ENNReal.ofReal (b.toReal + 1 / ((k : ℝ) + 1)) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hfin]
      exact ENNReal.lt_add_right hfin (ofReal_step k).ne'
    rw [hb] at h2
    simp only [iInf_lt_iff] at h2
    obtain ⟨μ, hμ, h3⟩ := h2
    obtain ⟨γ, g1, g2, g3⟩ := Winf_lt h3
    have hγ : IsProbabilityMeasure γ := by
      refine ⟨?_⟩
      have h5 := measure_univ (μ := ν)
      rwa [← g2, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ] at h5
    exact ⟨⟨γ, hγ⟩, by rw [ProbabilityMeasure.coe_mk, g1]; exact hμ, g2, g3⟩
  choose γ g1 g2 g3 using h1
  obtain ⟨μ, hμ, h4⟩ := limit_matched (ν := ⟨ν, inferInstance⟩) (u := u) hν (γ := γ)
    (c := b.toReal) (fun k => (distW2_le (g1 k)).trans_lt (by rw [W2_self]; exact ofReal_step k))
    (fun k => by rw [g2 k, ProbabilityMeasure.coe_mk, W2_self]; exact ofReal_step k) g3
  refine ⟨μ, hμ, le_antisymm (h4.trans (ENNReal.ofReal_toReal hfin).le) ?_⟩
  exact iInf₂_le μ hμ

/-- Rows closer to the lists than the region is have a law away from the region. -/
theorem lists_apart {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) {ν : Measure (Fin r → ℝ)}
    [IsProbabilityMeasure ν] {u : ℝ} {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ENNReal.ofReal c < ⨅ μ ∈ region r u, Winf μ ν) :
    ∃ ε > 0, ∀ᶠ k in atTop, ∀ A : Mat (n k) r,
      Winf (rowLaw A) (rowLaw (Y k)) ≤ ENNReal.ofReal c →
        ENNReal.ofReal ε ≤ distW2 (rowLaw A) (region r u) := by
  by_contra hno
  push Not at hno
  have hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞ := by
    obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hY) (ENNReal.ofReal 1) (by simp)).exists
    exact moment_of_near (hn k) two_pos
      (hk.trans_lt ((ENNReal.ofReal_lt_ofReal_iff two_pos).2 (by norm_num)))
  have h1 : ∀ j : ℕ, ∃ γ : ProbabilityMeasure ((Fin r → ℝ) × (Fin r → ℝ)),
      distW2 ((γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.fst) (region r u) <
        ENNReal.ofReal (1 / ((j : ℝ) + 1)) ∧
      W2 ((γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))).map Prod.snd) ν <
        ENNReal.ofReal (1 / ((j : ℝ) + 1)) ∧
      ∀ᵐ p ∂(γ : Measure ((Fin r → ℝ) × (Fin r → ℝ))),
        √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ c + 1 / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨k, ⟨A, h2, h3⟩, h4⟩ := ((hno _ (by positivity : 0 < 1 / ((j : ℝ) + 1))).and_eventually
      (hY.eventually_lt_const (ofReal_step j))).exists
    obtain ⟨γ, g1, g2, g3⟩ := Winf_lt (h2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by positivity : 0 < c + 1 / ((j : ℝ) + 1))).2 (by
        have : 0 < 1 / ((j : ℝ) + 1) := by positivity
        linarith)))
    exact ⟨⟨γ, coupling_prob (hn k) g1⟩, by rw [ProbabilityMeasure.coe_mk, g1]; exact h3,
      by rw [ProbabilityMeasure.coe_mk, g2]; exact h4, g3⟩
  choose γ g1 g2 g3 using h1
  obtain ⟨μ, hμ, h4⟩ := limit_matched (ν := ⟨ν, inferInstance⟩) (u := u) hν (γ := γ) g1 g2 g3
  exact absurd (hc.trans_le (iInf₂_le μ hμ)) (not_lt.2 h4)

end near

section sequences
variable {r : ℕ} {u : ℝ} {n d : ℕ → ℕ}

/-- **Theorem 3, lower bound**, for every kind of search whose row laws approach the region.
Below the least distance `W∞` between `ν` and the region, the lists are matched with probability
tending to zero. -/
theorem confined_lists {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {A : ∀ k, Ω k → Mat (n k) r}
    (hA : Confined μ A u) {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν]
    {Y : ∀ k, Mat (n k) r} (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ENNReal.ofReal c < ⨅ μ ∈ region r u, Winf μ ν) :
    Tendsto (fun k => μ k {x | Winf (rowLaw (A k x)) (rowLaw (Y k)) ≤ ENNReal.ofReal c})
      atTop (𝓝 0) := by
  obtain ⟨ε, hε, h1⟩ := lists_apart hn hY hc0 hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hA ε hε)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h1] with k hk
  exact measure_mono fun x hx => hk _ hx

/-- **Theorem 3, lower bound for matrix products.** Below the least distance `W∞` between `ν` and
the region, procedures with `o(d)` columns match the lists with probability tending to zero. -/
theorem lists_fail (h : Growing n d u) {m w : ℕ → ℕ}
    (hw : Tendsto (fun k => ((m k : ℝ) + 1) * (w k + 1) / d k) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (P : ∀ k, Procedure (Ω k) (n k) (d k) (w k) r) {ν : Measure (Fin r → ℝ)}
    [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ENNReal.ofReal c < ⨅ μ ∈ region r u, Winf μ ν) :
    Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      {x | Winf ((P k).fitted (m k) x) (rowLaw (Y k)) ≤ ENNReal.ofReal c}) atTop (𝓝 0) := by
  exact confined_lists h.pos (Ω := fun k => Ω k × Mat (n k) (d k))
    (μ := fun k => (μ k).prod (gmat (Fin (n k)) (Fin (d k))))
    (A := fun k x => x.2 * (P k).output (m k) x.1 x.2) (fun ε hε => products_confined h hw μ P hε) hY hc0 hc

end sequences

/-- **Theorem 3, the rounds are necessary.** For lists with entries at most `R` and every fixed
tolerance, at most `log* (n / w) - C` rounds of width `w = o(n)` match the lists with probability
tending to zero. -/
theorem lists_rounds {α : ℝ} {r : ℕ} (hr : 0 < r) (hα : 0 < α) (R c : ℝ) :
    ∃ C : ℕ, ∀ n d w m : ℕ → ℕ, (∀ k, 0 < n k) → Proportional atTop n d α →
      Tendsto (fun k => (w k : ℝ) / n k) atTop (𝓝 0) →
      (∀ᶠ k in atTop, m k + C ≤ logStar (n k / w k)) →
      ∀ (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
        [∀ k, IsProbabilityMeasure (μ k)] (P : ∀ k, Procedure (Ω k) (n k) (d k) (w k) r)
        (Y : ∀ k, Mat (n k) r), (∀ k i j, |Y k i j| ≤ R) →
        Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
          {x | Winf ((P k).fitted (m k) x) (rowLaw (Y k)) ≤ ENNReal.ofReal c}) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := rounds_near r (R + |c| + 1) hα one_pos
  refine ⟨C, fun n d w m hn hnd hw hm Ω _ μ _ P Y hY => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hC n d w m hnd hw hm Ω μ P ⟨0, hr⟩) (fun _ => bot_le) fun k => measure_mono fun x hx => ?_
  intro i
  obtain ⟨σ, hσ⟩ := (Winf_rows_iff (hn k) (abs_nonneg c)).1
    (le_trans hx (ENNReal.ofReal_le_ofReal (le_abs_self c)))
  have h1 := (dist_le_pi_dist _ _ (⟨0, hr⟩ : Fin r)).trans ((dist_le_len _ _).trans (hσ i))
  rw [Real.dist_eq] at h1
  have h2 := abs_le.1 h1
  have h3 := (abs_le.1 (hY k (σ i) ⟨0, hr⟩)).2
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  linarith [h2.2]

end Band
