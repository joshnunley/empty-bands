import StableCapacity
import ListFit
import ListFail

/-! Theorem 3 for stable procedures. The upper bound is proved. The lower bound uses the fact that the
row laws of stable procedures approach the region. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

instance {n d : ℕ → ℕ} {r : ℕ} (S : Search n d r) (k : ℕ) : IsProbabilityMeasure (S.law k) := by
  unfold Search.law; infer_instance

variable {n d : ℕ → ℕ} {r : ℕ} {u : ℝ}

/-- **Theorem 3 for stable procedures, upper bound.** For lists `Y` with
laws tending to `ν` and every tolerance above the least distance `W∞` between `ν` and the region,
some stable search brings all rows within the tolerance of the list. -/
theorem stable_lists_fit (hr : 0 < r) (hu : 0 < u) (h : Growing n d u) (hrd : ∀ k, r ≤ d k)
    {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc : ⨅ μ ∈ region r u, Winf μ ν < ENNReal.ofReal c) :
    ∃ S : Search n d r, Stable S.μ S.run ∧
      Tendsto (fun k => S.law k {x | ¬ Winf (rowLaw (S.rows k x)) (rowLaw (Y k)) ≤
        ENNReal.ofReal c}) atTop (𝓝 0) := by
  obtain ⟨m, P, -, h1, h2⟩ := lists_both hr hu h hrd hY hc
  have hm : ∀ k, Measurable fun X => (P k).output (m k) () X := fun k =>
    (P k).measurable_output (m k) measurable_const measurable_id
  refine ⟨Search.ofRun (fun k X => (P k).output (m k) () X) hm fun k X => (P k).orth _, h2,
    h1.congr fun k => ?_⟩
  exact (dirac_prod {x : Unit × Mat (n k) (d k) | ¬ Winf (rowLaw (x.2 * (P k).output (m k) () x.2))
    (rowLaw (Y k)) ≤ ENNReal.ofReal c}).symm

/-- **Theorem 3 for stable procedures, lower bound.** Assume the cited fact. Below the least
distance `W∞` between `ν` and the region, every stable search matches the lists with probability
tending to zero. -/
theorem stable_lists_fail (h : Growing n d u) (hS : StableConfined n d r u) (S : Search n d r)
    (hst : Stable S.μ S.run) {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν]
    {Y : ∀ k, Mat (n k) r} (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ENNReal.ofReal c < ⨅ μ ∈ region r u, Winf μ ν) :
    Tendsto (fun k => S.law k {x | Winf (rowLaw (S.rows k x)) (rowLaw (Y k)) ≤ ENNReal.ofReal c})
      atTop (𝓝 0) :=
  confined_lists h.pos (hS S hst) hY hc0 hc

end Band
