import StepPrice
import FreeSearch
import Caught
import TimeChange
import MotionExists

/-! Limits of projections of Gaussian data belong to the region for unrestricted search. The proof
uses Theorem 7 of the projection pursuit paper, and compares its schedules with prices. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open Projection.Law (Sched)
open scoped ENNReal
namespace Band
open Access (Growing)
open Access.Exposure (gmat)

/-! ### The schedule of a grid -/

/-- The schedule with equal segments whose price interpolates the reciprocal of a price. -/
def Price.sched (k : Price) (n : ℕ) : Sched 1 where
  m := n + 1
  a _ := (1 / ((n : ℝ) + 1)) • 1
  lam j := ((n : ℝ) + 1) * k.drop n (min j n)
  final := (k.val 1)⁻¹ • 1
  psd _ := PosSemidef.one.smul (by positivity)
  sum := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [mul_one_div_cancel (by positivity), one_smul]
  nonneg j := mul_nonneg (by positivity) (k.drop_nonneg _ _)
  mono i j h := mul_le_mul_of_nonneg_left (k.drop_mono n h) (by positivity)
  pos := PosDef.one.smul (inv_pos.2 (k.pos 1))

variable (k : Price) (n : ℕ)

lemma sched_growth (j : ℕ) : growth (k.sched n) j = 1 / ((n : ℝ) + 1) := by
  simp [growth, Price.sched]

lemma sched_elapsed : ∀ {j : ℕ}, j ≤ n + 1 → elapsed (k.sched n) j = tick n j := by
  intro j
  induction j with
  | zero => intro _; rw [Nat.cast_zero, elapsed_zero, tick_zero]
  | succ j ih =>
    intro h
    have h1 : j < (k.sched n).m := h
    push_cast
    rw [elapsed_step _ h1 (by linarith) le_rfl, ih (by omega), sched_growth]
    unfold tick; push_cast; field_simp; ring

/-- Every positive time lies in a grid interval that is open on the left. -/
lemma exists_open_cell {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ j ≤ n, s ∈ Ioc (tick n j) (tick n (j + 1)) := by
  classical
  have h : ∃ j, s ≤ tick n (j + 1) := ⟨n, by rw [tick_last]; exact hs.2⟩
  refine ⟨Nat.find h, Nat.find_min' h (by rw [tick_last]; exact hs.2), ?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0, tick_zero]; exact hs.1
  · have h1 := Nat.find_min h (Nat.sub_one_lt h0.ne')
    rw [Nat.sub_add_cancel h0] at h1
    exact not_le.1 h1

lemma sched_pace {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : pace (k.sched n) s = k.rates n s := by
  obtain ⟨j, hj, h⟩ := exists_open_cell n hs
  have h1 : j < (k.sched n).m := Nat.lt_succ_of_le hj
  have h2 : stage (k.sched n) s = j := by
    refine stage_eq _ h1 ?_
    have h3 := sched_elapsed k n (j := j + 1) (by omega)
    push_cast at h3
    rw [sched_elapsed k n (by omega), h3]; exact h
  rw [pace, h2, Price.rates, cell_eq hj h]
  change ((n : ℝ) + 1) * k.drop n (min j n) = _
  rw [min_eq_left hj]

/-- The price of this schedule is the interpolation. -/
lemma sched_tariff : tariff (k.sched n) = k.interp n := by
  have h : (tariff (k.sched n)).val = (k.interp n).val := by
    funext t
    have hc := clamp_mem t
    simp only [tariff, Price.interp, Price.ofRate]
    congr 2
    · simp [Price.sched]
    · rw [intervalIntegral.integral_of_le hc.2, intervalIntegral.integral_of_le hc.2]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
        sched_pace k n ⟨hc.1.trans_lt hs.1, hs.2⟩
  generalize tariff (k.sched n) = p at h
  generalize k.interp n = q at h
  cases p; cases q; cases h; rfl

/-! ### Limits of projections -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : Motion P)

/-- **The tests of all schedules decide membership in the region.** -/
theorem Motion.search_iff_scheds {u : ℝ} {μ : Measure (Fin 1 → ℝ)} : μ ∈ M.search u ↔
    ∀ S : Sched 1, (M.system S).least u (μ.map asJoint) ≤ ENNReal.ofReal S.budget := by
  refine ⟨fun h S => M.search_sched S h, fun h => M.free_of_interp fun k n => ?_⟩
  have h1 := h (k.sched n)
  rwa [M.system_least, ← tariff_budget, sched_tariff] at h1

/-- The region is the same for every motion. -/
lemma Motion.search_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (M' : Motion P') (u : ℝ) : M.search u = M'.search u := by
  rw [search, search, M.free_eq M']

/-- For Gaussian data on a common probability space, almost surely every weak limit point of
projections belongs to the region. -/
theorem Motion.limits_mem {u : ℝ} (hu : 0 < u) {n d : ℕ → ℕ} (h : Growing n d u)
    (hk : ∀ k, k ≤ n k) {E : Type*} [MeasurableSpace E] {R : Measure E}
    {X : ∀ k, E → Mat (n k) (d k)} (hX : ∀ k, Measurable (X k))
    (hlaw : ∀ k, R.map (X k) = gmat (Fin (n k)) (Fin (d k))) :
    ∀ᵐ ω ∂R, ∀ Q : ∀ k, Mat (d k) 1, (∀ k, Frame (Q k)) →
      ∀ μ : ProbabilityMeasure (Fin 1 → ℝ),
        MapClusterPt μ atTop (fun k => rowProb (h.pos k) (X k ω * Q k)) →
          (μ : Measure _) ∈ M.search u := by
  obtain ⟨Ω₀, _, P₀, _, ⟨M₀⟩⟩ := motion_exists
  filter_upwards [caught M₀.systems hu h hk hX hlaw] with ω hω Q hQ μ hμ
  rw [M.search_eq M₀]
  exact M₀.search_iff_scheds.2 (hω Q hQ μ hμ)

/-- **Limits of projections stay in the region.** For Gaussian data of all sizes on some common
probability space, almost surely every weak limit point of projections belongs to the region. -/
theorem Motion.trapped {u : ℝ} (hu : 0 < u) {n d : ℕ → ℕ} (h : Growing n d u) (hk : ∀ k, k ≤ n k) :
    ∃ (E : Type) (_ : MeasurableSpace E) (R : Measure E) (_ : IsProbabilityMeasure R)
      (X : ∀ k, E → Mat (n k) (d k)), (∀ k, Measurable (X k)) ∧
      (∀ k, R.map (X k) = gmat (Fin (n k)) (Fin (d k))) ∧
      ∀ᵐ ω ∂R, ∀ Q : ∀ k, Mat (d k) 1, (∀ k, Frame (Q k)) →
        ∀ μ : ProbabilityMeasure (Fin 1 → ℝ),
          MapClusterPt μ atTop (fun k => rowProb (h.pos k) (X k ω * Q k)) →
            (μ : Measure _) ∈ M.search u := by
  refine ⟨∀ k, Mat (n k) (d k), inferInstance,
    Measure.infinitePi fun k => gmat (Fin (n k)) (Fin (d k)), inferInstance, fun k ω => ω k,
    fun k => measurable_pi_apply k, fun k => Measure.infinitePi_map_eval _ k, ?_⟩
  exact M.limits_mem hu h hk (fun k => measurable_pi_apply k)
    fun k => Measure.infinitePi_map_eval _ k
end

end Band
