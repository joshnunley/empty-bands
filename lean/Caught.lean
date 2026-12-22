import ScoreLaw
import Wide
import PursuitMarkedFormula

/-! The possible laws of projections of Gaussian data, from Theorem 7 of the projection pursuit
paper for rows without marks. Almost surely every weak limit point of projections passes the tests
of all schedules, and every law that passes these tests is a weak limit of projections. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix WithLp
open Projection.Law (Sched Systems Joint emp empP gaussMatrix)
open scoped ENNReal
namespace Band
open Access (Growing rowLaw)
open Access.Exposure (gmat)

variable {r : ℕ} {u : ℝ} {n d : ℕ → ℕ}

lemma rows_ratio (hu : 0 < u) (h : Growing n d u) :
    Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 (u ^ 2)⁻¹) := by
  refine ((h.ratio.pow 2).inv₀ (by positivity)).congr fun k => ?_
  rw [Real.sq_sqrt (by positivity), inv_div]

lemma frame_room {d r : ℕ} {Q : Mat d r} (hQ : Frame Q) : r ≤ d := by
  have h : (1 : Matrix (Fin r) (Fin r) ℝ).rank ≤ Q.rank := by
    rw [← (show Qᵀ * Q = 1 from hQ)]; exact rank_mul_le_right _ _
  rw [rank_one, Fintype.card_fin] at h
  exact h.trans (by simpa using Q.rank_le_card_height)

/-- Rows without marks are rows whose marks have a one-point law. -/
lemma blank_marks {E : Type*} [MeasurableSpace E] {R : Measure E} {n d : ℕ}
    {X : E → Fin n → Fin d → ℝ} (hX : Measurable X) (hlaw : R.map X = gaussMatrix n d) :
    R.map (fun e => ((fun _ => 0 : Fin n → ℝ), X e)) =
      (Measure.pi fun _ : Fin n => Measure.dirac (0 : ℝ)).prod (gaussMatrix n d) := by
  have h : (Measure.pi fun _ : Fin n => Measure.dirac (0 : ℝ)) = Measure.dirac fun _ => 0 := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    simp only [Measure.dirac_apply' _ (hs _)]
    have e := indicator_pi_one_apply (M₀ := ℝ≥0∞) Finset.univ s fun _ => (0 : ℝ)
    rwa [Finset.coe_univ] at e
  rw [h, Measure.dirac_prod, ← hlaw, Measure.map_map measurable_prodMk_left hX]
  rfl

/-- **Theorem 7 of the projection pursuit paper**, for rows without marks. -/
theorem laws_sure [NeZero r] (Z : Systems r (Measure.dirac (0 : ℝ))) (hu : 0 < u)
    (h : Growing n d u) (hk : ∀ k, k ≤ n k) (hr : ∀ k, r ≤ d k) [∀ k, NeZero (n k)]
    {E : Type*} [MeasurableSpace E] {R : Measure E} [IsProbabilityMeasure R]
    {X : ∀ k, E → Fin (n k) → Fin (d k) → ℝ} (hX : ∀ k, Measurable (X k))
    (hlaw : ∀ k, R.map (X k) = gaussMatrix (n k) (d k)) :
    ∀ᵐ e ∂R, ∀ ν : ProbabilityMeasure (Joint ℝ r), List.TFAE [
      ∀ S : Sched r, (Z.sys S).least u ν ≤ ENNReal.ofReal S.budget,
      ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧
        Tendsto (fun k => empP (Projection.Law.sample (fun _ => (0 : ℝ)) (U k) (X k e))) atTop (𝓝 ν),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ,
        (∀ j, (U j)ᵀ * U j = 1) ∧ Tendsto (fun j =>
          empP (Projection.Law.sample (fun _ => (0 : ℝ)) (U j) (X (φ j) e))) atTop (𝓝 ν)] := by
  choose σ hσ inv using fun k => Projection.Rotation.exists_invariant (hr k)
  exact Projection.Law.possible_laws_sure (c := 1) (α := (u ^ 2)⁻¹) (σ := σ)
    (θ := fun k _ _ => (0 : ℝ)) one_pos
    (Eventually.of_forall fun k => by rw [one_mul]; exact_mod_cast hk k) (by positivity)
    (rows_ratio hu h) inv (fun k => (measurable_const.prodMk (hX k)).aemeasurable)
    (fun k => blank_marks (hX k) (hlaw k)) (inv_inv _).symm Z

/-- **Limits of projections pass the tests of all schedules.** -/
theorem caught [NeZero r] (Z : Systems r (Measure.dirac (0 : ℝ))) (hu : 0 < u)
    (h : Growing n d u) (hk : ∀ k, k ≤ n k) {E : Type*} [MeasurableSpace E] {R : Measure E}
    {X : ∀ k, E → Mat (n k) (d k)} (hX : ∀ k, Measurable (X k))
    (hlaw : ∀ k, R.map (X k) = gmat (Fin (n k)) (Fin (d k))) :
    ∀ᵐ e ∂R, ∀ Q : ∀ k, Mat (d k) r, (∀ k, Frame (Q k)) →
      ∀ μ : ProbabilityMeasure (Fin r → ℝ),
        MapClusterPt μ atTop (fun k => rowProb (h.pos k) (X k e * Q k)) →
          ∀ S, (Z.sys S).least u ((μ : Measure (Fin r → ℝ)).map asJoint) ≤
            ENNReal.ofReal S.budget := by
  by_cases hr : ∀ k, r ≤ d k
  · have : IsProbabilityMeasure R := ⟨by
      rw [← preimage_univ (f := X 0), ← Measure.map_apply (hX 0) MeasurableSet.univ, hlaw 0,
        measure_univ]⟩
    have hne : ∀ k, NeZero (n k) := fun k => ⟨(h.pos k).ne'⟩
    filter_upwards [laws_sure Z hu h hk hr (X := X) hX hlaw] with e he Q hQ μ hμ
    obtain ⟨φ, h1, h2⟩ := hμ.tendsto_subseq
    have h3 := (he (μ.map asJoint_cont.measurable.aemeasurable)).out 2 0
    refine h3.1 ⟨φ, h1, fun j => Q (φ j), fun j => hQ _, ?_⟩
    refine (((ProbabilityMeasure.continuous_map asJoint_cont).tendsto μ).comp h2).congr
      fun j => Subtype.ext ?_
    exact (rows_joint (X (φ j) e * Q (φ j))).trans
      (congrArg emp (sample_joint (of.symm (X (φ j) e)) (Q (φ j))).symm)
  · obtain ⟨k, hk'⟩ := not_forall.1 hr
    exact Eventually.of_forall fun e Q hQ => absurd (frame_room (hQ k)) hk'

end Band
