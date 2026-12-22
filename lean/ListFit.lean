import BandRounds

/-! Theorem 3 of the paper, upper bound: one procedure without a seed is stable, uses few matrix
products, and matches every row of the lists in `log* (n / w) + O(1)` rounds. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- A stable starting point for rearrangements of lists. -/
theorem starts_lists {r : ℕ} {u : ℝ} (hu : 0 < u) {μ : Measure (Fin r → ℝ)} (hμ : μ ∈ region r u)
    {n : ℕ → ℕ} (hn0 : ∀ k, 0 < n k) (hn : Tendsto n atTop atTop) {Z : ∀ k, Mat (n k) r}
    (hZ : Tendsto (fun k => W2 (rowLaw (Z k)) μ) atTop (𝓝 0)) :
    Starts n r u fun k M => ∃ σ : Equiv.Perm (Fin (n k)), M = reorder (Z k) σ := by
  have hμP : IsProbabilityMeasure μ := hμ.1
  refine starts_aims hu hμ fun δ hδ => ⟨δ, hδ, fun ν' hν'p hν' hνν U => ?_⟩
  obtain ⟨T, hT, hTp, hc, he⟩ := partner_fixed hν' (region_moment hμ) hνν hn0 hn hZ
  refine ⟨fun k => T k (U k), ⟨fun k => (hT k).comp (measurable_const.prodMk measurable_id),
    fun k M => hTp k (U k) M, ?_, fun η hη => ?_⟩⟩
  · obtain ⟨θ, hθ, h⟩ := hc
    exact ⟨θ, hθ, h.mono fun k hk M hM => hk (U k) M hM⟩
  · obtain ⟨θ, hθ, h⟩ := he η hη
    exact ⟨θ, hθ, h.mono fun k hk M M' hM hM' hMM => (hk (U k) M M' hM hM' hMM).le⟩

/-- **Theorem 3, upper bound.** Let the laws of the lists `Y` tend to `ν`, and let `c` be above the
least distance `W∞` between `ν` and the region. For `r ≤ w = o(n)`, procedures with
`log* (n / w) + C` rounds of width `w` and no seed bring all rows within `c` of the lists with
probability tending to one, and they are noise-stable. -/
theorem lists_fit {r : ℕ} (hr : 0 < r) {u : ℝ} (hu : 0 < u) {n d w : ℕ → ℕ}
    (h : Growing n d u) (hrd : ∀ k, r ≤ d k) (hrw : ∀ k, r ≤ w k)
    (hw : Tendsto (fun k => (w k / n k : ℝ)) atTop (𝓝 0)) {ν : Measure (Fin r → ℝ)}
    [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc : ⨅ μ ∈ region r u, Winf μ ν < ENNReal.ofReal c) :
    ∃ (C : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) (w k) r),
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Winf (rowLaw (X *
        (P k).output (logStar (n k / w k) + C) () X)) (rowLaw (Y k)) ≤ ENNReal.ofReal c})
        atTop (𝓝 0) ∧
      Stable (fun _ => Measure.dirac ())
        fun k ω X => (P k).output (logStar (n k / w k) + C) ω X := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 (growing_points h hu)
  obtain ⟨c', hcc, μ, hμ, Z, hZ1, hZ2⟩ := near_lists hu h hY hc
  obtain ⟨C, P, hP, hcalm⟩ := rounds_calm hr hu h hrd hrw hw (starts_lists hu hμ h.pos hn hZ2)
    (show 0 < (c - c') / √r from div_pos (by linarith) (Real.sqrt_pos.2 hr'))
  refine ⟨C, P, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
    (fun _ => bot_le) fun k => measure_mono fun X hX => ?_,
    stable_of_steady (fun k ω X => (P k).orth _) hcalm⟩
  rintro ⟨G, ⟨σ, rfl⟩, hG⟩
  exact hX (Winf_entries hcc (hZ1 k) σ (fun i => rfl) hG)

/-- **Theorem 3, one procedure for both restrictions.** With requests of `r` columns the total number
of matrix product columns is `o(d)`. -/
theorem lists_both {r : ℕ} (hr : 0 < r) {u : ℝ} (hu : 0 < u) {n d : ℕ → ℕ}
    (h : Growing n d u) (hrd : ∀ k, r ≤ d k) {ν : Measure (Fin r → ℝ)}
    [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc : ⨅ μ ∈ region r u, Winf μ ν < ENNReal.ofReal c) :
    ∃ (m : ℕ → ℕ) (P : ∀ k, Procedure Unit (n k) (d k) r r),
      Tendsto (fun k => ((m k : ℝ) + 1) * (r + 1) / d k) atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Winf (rowLaw (X *
        (P k).output (m k) () X)) (rowLaw (Y k)) ≤ ENNReal.ofReal c}) atTop (𝓝 0) ∧
      Stable (fun _ => Measure.dirac ()) fun k ω X => (P k).output (m k) ω X := by
  have hn := growing_points h hu
  obtain ⟨C, P, h1, h2⟩ := lists_fit (w := fun _ => r) hr hu h hrd (fun _ => le_rfl)
    (hn.const_div_atTop _) hY hc
  refine ⟨fun k => logStar (n k / r) + C, P, ?_, h1, h2⟩
  have h3 := (growing_quot h).inv₀ (by positivity)
  exact few_columns hn (h3.congr fun k => by rw [inv_div]) r C

end Band
