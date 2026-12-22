import BandRounds

/-! Theorem 1 for noise-stable procedures. Success below the capacity is proved. Failure above it
follows from a fact of the projection-access paper: the row laws of stable procedures approach the
region. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- The fact about noise-stable procedures that the paper takes from the projection-access paper,
for frames with `r` columns at the ratio `u`: the row laws of every stable procedure approach the
region. -/
def StableConfined (n d : ℕ → ℕ) (r : ℕ) (u : ℝ) : Prop :=
  ∀ S : Search n d r, Stable S.μ S.run → Confined S.law S.rows u

/-- **No stable success above the capacity.** -/
theorem stable_fail {a u : ℝ} (ha : 0 < a) (hu : u ^ 2 < peak (1 / a ^ 2)) {n d : ℕ → ℕ}
    (h : Growing n d u) (hS : StableConfined n d 1 u) (S : Search n d 1) (hst : Stable S.μ S.run) :
    Tendsto (fun k => S.law k {x | Clears a (S.rows k x)}) atTop (𝓝 0) :=
  confined_fail ha hu h.pos (hS S hst)

/-- A number `c` separates the aspect ratios `n / d` at which some noise-stable procedures clear
the band from those at which all of them fail. -/
def IsStableCapacity (a c : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ n d : ℕ → ℕ, (∀ k, 0 < n k ∧ 0 < d k) → Proportional atTop n d α →
    (α < c → ∃ S : Search n d 1, Stable S.μ S.run ∧
      Tendsto (fun k => S.law k {x | ¬ Clears a (S.rows k x)}) atTop (𝓝 0)) ∧
    (c < α → ∀ S : Search n d 1, Stable S.μ S.run →
      Tendsto (fun k => S.law k {x | Clears a (S.rows k x)}) atTop (𝓝 0))

/-- **Theorem 1, equation (4), for noise-stable procedures.** The hypothesis is the theorem of the
projection-access paper that confines the row laws of stable procedures. -/
theorem stable_capacity {a : ℝ} (ha : 0 < a)
    (hS : ∀ (n d : ℕ → ℕ) (u : ℝ), 0 < u → (∀ k, 0 < d k) → Growing n d u →
      StableConfined n d 1 u) :
    IsStableCapacity a (1 / peak (1 / a ^ 2)) := by
  intro α hα n d hp h
  have hg := h.growing hα hp
  have hu : 0 < √(1 / α) := by positivity
  have hu2 : √(1 / α) ^ 2 = 1 / α := Real.sq_sqrt (by positivity)
  have hpk : 0 < peak (1 / a ^ 2) := peak_pos (by positivity)
  refine ⟨fun h1 => ?_, fun h1 => stable_fail ha ?_ hg (hS n d _ hu (fun k => (hp k).2) hg)⟩
  · obtain ⟨m, P, -, h2, h3⟩ := both_restrictions ha hα h1 hp h
    have hm : ∀ k, Measurable fun X => (P k).output (m k) () X := fun k =>
      (P k).measurable_output (m k) measurable_const measurable_id
    refine ⟨Search.ofRun (fun k X => (P k).output (m k) () X) hm fun k X => (P k).orth _, h3,
      (tendsto_zero (fun k => measurable_clears a (m k) (P k)) h2).congr fun k => ?_⟩
    exact (dirac_prod {x : Unit × Mat (n k) (d k) | ¬ Clears a (x.2 * (P k).output (m k) () x.2)}).symm
  · rw [hu2]
    rwa [div_lt_iff₀ hα, mul_comm, ← div_lt_iff₀ hpk]

end Band
