import BandRounds
import Seedwise

/-! Theorem 1 for noise-stable procedures. Failure above the capacity follows from
`Access.stable_confined`: the row laws of stable procedures approach the region. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

section confined
variable {n d : ℕ → ℕ} {r : ℕ} {u : ℝ}

lemma measurable_jolt (S : Search n d r) (ρ : ℝ) (k : ℕ) :
    Measurable fun x : S.Ω k × Mat (n k) (d k) × Mat (n k) (d k) =>
      ENNReal.ofReal (jolt S.run ρ k x ^ 2) := by
  have h1 : Measurable fun x : S.Ω k × Mat (n k) (d k) × Mat (n k) (d k) => S.run k x.1 x.2.1 :=
    (S.meas k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun x : S.Ω k × Mat (n k) (d k) × Mat (n k) (d k) =>
      S.run k x.1 (blur ρ x.2.1 x.2.2) :=
    (S.meas k).comp (measurable_fst.prodMk ((measurable_blur ρ).comp measurable_snd))
  simp only [jolt, norm_sq, Matrix.sub_apply]
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => Measurable.pow_const (Measurable.sub ?_ ?_) 2)
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h1)
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h2)

/-- The mean square change of the output is the average over the seed of the one used in the
projection-access development. -/
lemma mean_jolt (S : Search n d r) (ρ : ℝ) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (jolt S.run ρ k x ^ 2) ∂trial S.μ n d k =
      ∫⁻ ω, Grove.defect (S.run k ω) ρ ∂S.μ k := by
  have h1 := measurable_jolt S ρ k
  rw [trial, lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have h2 : Measurable fun y : Mat (n k) (d k) × Mat (n k) (d k) =>
      ENNReal.ofReal (jolt S.run ρ k (ω, y) ^ 2) := h1.comp measurable_prodMk_left
  rw [lintegral_prod _ h2.aemeasurable]
  simp only [Grove.defect, jolt, blur, norm_sq, Matrix.sub_apply]

/-- **The row laws of every noise-stable procedure approach the region.** -/
theorem search_confined (hu : 0 < u) (h : Growing n d u) (S : Search n d r)
    (hst : Stable S.μ S.run) : Confined S.law S.rows u := fun ε hε => by
  refine stable_confined hu h S.μ S.run S.meas (fun k ω X => S.frame k ω X) ?_ hε
  unfold Stable at hst
  simpa only [mean_jolt] using hst

end confined

/-- **No stable success above the capacity.** -/
theorem stable_fail {a u : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu : u ^ 2 < peak (1 / a ^ 2))
    {n d : ℕ → ℕ} (h : Growing n d u) (S : Search n d 1) (hst : Stable S.μ S.run) :
    Tendsto (fun k => S.law k {x | Clears a (S.rows k x)}) atTop (𝓝 0) :=
  confined_fail ha hu h.pos (search_confined hu0 h S hst)

/-- A number `c` separates the aspect ratios `n / d` at which some noise-stable procedures clear
the band from those at which all of them fail. -/
def IsStableCapacity (a c : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ n d : ℕ → ℕ, (∀ k, 0 < n k ∧ 0 < d k) → Proportional atTop n d α →
    (α < c → ∃ S : Search n d 1, Stable S.μ S.run ∧
      Tendsto (fun k => S.law k {x | ¬ Clears a (S.rows k x)}) atTop (𝓝 0)) ∧
    (c < α → ∀ S : Search n d 1, Stable S.μ S.run →
      Tendsto (fun k => S.law k {x | Clears a (S.rows k x)}) atTop (𝓝 0))

/-- **Theorem 1, equation (4), for noise-stable procedures.** -/
theorem stable_capacity {a : ℝ} (ha : 0 < a) :
    IsStableCapacity a (1 / peak (1 / a ^ 2)) := by
  intro α hα n d hp h
  have hg := h.growing hα hp
  have hu : 0 < √(1 / α) := by positivity
  have hu2 : √(1 / α) ^ 2 = 1 / α := Real.sq_sqrt (by positivity)
  have hpk : 0 < peak (1 / a ^ 2) := peak_pos (by positivity)
  refine ⟨fun h1 => ?_, fun h1 => stable_fail ha hu ?_ hg⟩
  · obtain ⟨m, P, -, h2, h3⟩ := both_restrictions ha hα h1 hp h
    have hm : ∀ k, Measurable fun X => (P k).output (m k) () X := fun k =>
      (P k).measurable_output (m k) measurable_const measurable_id
    refine ⟨Search.ofRun (fun k X => (P k).output (m k) () X) hm fun k X => (P k).orth _, h3,
      (tendsto_zero (fun k => measurable_clears a (m k) (P k)) h2).congr fun k => ?_⟩
    exact (dirac_prod {x : Unit × Mat (n k) (d k) | ¬ Clears a (x.2 * (P k).output (m k) () x.2)}).symm
  · rw [hu2]
    rwa [div_lt_iff₀ hα, mul_comm, ← div_lt_iff₀ hpk]

end Band
