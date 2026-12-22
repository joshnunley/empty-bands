import Learn
import PursuitTrimFrames
import PursuitCostform

/-! The projections of a sample in the notation of the projection pursuit paper, where a point has a
mark and a score. Here all marks are zero. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix WithLp
open Projection.Law (Joint emp)
open scoped ENNReal
namespace Band
open Access (rowLaw W2)

instance frame_borel (n r : ℕ) : BorelSpace (Matrix (Fin n) (Fin r) ℝ) :=
  inferInstanceAs (BorelSpace (Fin n → Fin r → ℝ))

variable {r : ℕ}

/-- The projection as a point of the space of the companion paper, with a trivial mark. -/
def asJoint (x : Fin r → ℝ) : Joint ℝ r := toLp 2 ((0 : ℝ), toLp 2 x)

lemma asJoint_cont : Continuous (asJoint (r := r)) := by unfold asJoint; fun_prop

lemma sample_joint {n d : ℕ} (X : Fin n → Fin d → ℝ) (Q : Matrix (Fin d) (Fin r) ℝ) :
    Projection.Law.sample (fun _ => (0 : ℝ)) Q X = fun i => asJoint ((of X * Q) i) := by
  funext i
  have e : (of X * Q) i = Qᵀ *ᵥ X i := funext fun j => by
    simp [mul_apply, mulVec, dotProduct, mul_comm]
  rw [e]; rfl

lemma emp_map {T T' : Type*} [MeasurableSpace T] [MeasurableSpace T'] {n : ℕ} (w : Fin n → T)
    {g : T → T'} (hg : Measurable g) :
    (emp w).map g = (Access.unif n).map fun i => g (w i) := by
  rw [emp, Access.unif, Measure.map_smul, Measure.map_smul, Fintype.card_fin]
  congr 1
  rw [Measure.map_finset_sum hg.aemeasurable, Measure.count, Measure.sum_fintype,
    Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_dirac' hg, Measure.map_dirac' (measurable_of_countable _)]

lemma rows_joint {n : ℕ} (Y : Mat n r) :
    (rowLaw Y).map asJoint = emp fun i => asJoint (Y i) := by
  have h := emp_map (fun i => asJoint (Y i)) measurable_id
  rw [Measure.map_id] at h
  rw [h, rowLaw, Measure.map_map asJoint_cont.measurable (measurable_of_countable _)]
  rfl

/-- The distance of this repository is at most the one of the projection pursuit paper. -/
lemma W2_joint {n : ℕ} (Y : Mat n r) (μ : Measure (Fin r → ℝ)) :
    W2 (rowLaw Y) μ ≤ Projection.Law.W2 (emp fun i => asJoint (Y i)) (μ.map asJoint) := by
  have hg : Measurable fun z : Joint ℝ r => z.snd.ofLp := by fun_prop
  unfold W2 Projection.Law.W2 Projection.Law.W2sq
  refine ENNReal.rpow_le_rpow (le_iInf₂ fun π hπ => ?_) (by norm_num)
  obtain ⟨h1, h2⟩ := hπ
  have hp : Measurable fun p : Joint ℝ r × Joint ℝ r => (p.1.snd.ofLp, p.2.snd.ofLp) :=
    (hg.comp measurable_fst).prodMk (hg.comp measurable_snd)
  refine iInf₂_le_of_le (π.map fun p => (p.1.snd.ofLp, p.2.snd.ofLp)) ⟨?_, ?_⟩ ?_
  · rw [Measure.map_map measurable_fst hp]
    change π.map ((fun z : Joint ℝ r => z.snd.ofLp) ∘ Prod.fst) = _
    rw [← Measure.map_map hg measurable_fst, h1, emp_map _ hg]
    rfl
  · rw [Measure.map_map measurable_snd hp]
    change π.map ((fun z : Joint ℝ r => z.snd.ofLp) ∘ Prod.snd) = _
    rw [← Measure.map_map hg measurable_snd, h2, Measure.map_map hg asJoint_cont.measurable]
    exact Measure.map_id
  · rw [lintegral_map (by unfold dotProduct; fun_prop) hp]
    refine lintegral_mono fun p => ?_
    simp only
    have e : (p.1.snd.ofLp - p.2.snd.ofLp) ⬝ᵥ (p.1.snd.ofLp - p.2.snd.ofLp) =
        ‖(p.1 - p.2).snd‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    have h3 : ‖(p.1 - p.2).snd‖ ^ 2 ≤ dist p.1 p.2 ^ 2 := by
      rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [e, edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
    exact ENNReal.ofReal_le_ofReal h3

end Band
