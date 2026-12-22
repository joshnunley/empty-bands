import RoundCount
import Necessity
import SearchLimit

/-! The lower bound on the number of rounds in the proportional limit. -/

noncomputable section

open MeasureTheory Matrix Real Filter Topology
open scoped ENNReal

namespace Band

open Access Access.Exposure

/-- The number of times the logarithm has to be iterated to bring `x` down to one, written with
iterated exponentials. -/
def logStar (x : ℝ) : ℕ := sInf {k | x ≤ tower k}

lemma tower_lt {x : ℝ} {k : ℕ} (h : k < logStar x) : tower k < x := by
  by_contra hcon
  exact Nat.notMem_of_lt_sInf h (not_lt.1 hcon)

lemma logStar_le {x : ℝ} {k : ℕ} (h : x ≤ tower k) : logStar x ≤ k := Nat.sInf_le h

lemma le_tower_logStar (x : ℝ) : x ≤ tower (logStar x) := by
  refine Nat.sInf_mem (s := {k | x ≤ tower k}) ?_
  obtain ⟨k, hk⟩ := exists_nat_ge x
  exact ⟨k, hk.trans (by linarith [tower_index k])⟩

/-- The iterated logarithm drops by one under the logarithm. -/
lemma logStar_exp {x : ℝ} (hx : 0 < x) : logStar (exp x) = logStar x + 1 := by
  refine le_antisymm (logStar_le ?_) ?_
  · rw [tower]; exact exp_le_exp.2 (le_tower_logStar x)
  · by_contra hcon
    have h1 : logStar (exp x) ≤ logStar x := by omega
    have h2 := le_tower_logStar (exp x)
    rcases h : logStar (exp x) with _ | j
    · rw [h, tower] at h2
      linarith [add_one_le_exp x]
    · rw [h, tower, exp_le_exp] at h2
      have := logStar_le h2
      omega

/-- This is the least number of successive logarithms that bring `x` to at most one. -/
theorem logStar_least {x : ℝ} (hx : 0 < x) :
    IsLeast {k : ℕ | Real.log^[k] x ≤ 1} (logStar x) := by
  induction h : logStar x generalizing x with
  | zero =>
    have h1 := le_tower_logStar x
    rw [h] at h1
    exact ⟨h1, fun _ _ => Nat.zero_le _⟩
  | succ j ih =>
    have h1 : 1 < x := tower_lt (k := 0) (by omega)
    have h2 : 0 < Real.log x := Real.log_pos h1
    have h3 : logStar (Real.log x) = j := by
      have h4 := logStar_exp h2
      rw [exp_log hx, h] at h4
      omega
    obtain ⟨h5, h6⟩ := ih h2 h3
    refine ⟨h5, fun k hk => ?_⟩
    rcases k with _ | k
    · exact absurd hk (not_le.2 h1)
    · exact Nat.succ_le_succ (h6 hk)

/-- **Rounds, lower bound for a prescribed point.** At every fixed aspect ratio, a procedure with
at most `log* (n / w) - C` rounds of width `w = o(n)` leaves some row within `ρ` of `z` in every
fitted column, with probability tending to one. -/
theorem rounds_near {α ρ : ℝ} (r : ℕ) (z : ℝ) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ C : ℕ, ∀ n d w m : ℕ → ℕ, Proportional atTop n d α →
      Tendsto (fun k => (w k : ℝ) / n k) atTop (𝓝 0) →
      (∀ᶠ k in atTop, m k + C ≤ logStar (n k / w k)) →
      ∀ (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
        [∀ k, IsProbabilityMeasure (μ k)] (P : ∀ k, Procedure (Ω k) (n k) (d k) (w k) r) (l : Fin r),
        Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
          {x | ∀ i, ρ ≤ |(x.2 * (P k).output (m k) x.1 x.2) i l - z|}) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := rounds_bound r (A := 2 * α) (D := 2 / α) (z := z) (by positivity)
    (by positivity) hρ
  refine ⟨C + 1, fun n d w m hnd hw hm Ω _ μ _ P l => ?_⟩
  have hratio := hnd.ratio
  have hpos : ∀ᶠ k in atTop, tower (m k + C) < (n k : ℝ) / w k := by
    filter_upwards [hm] with k hk
    exact tower_lt (by omega)
  have hlim : Tendsto (fun k => (n k : ℝ) / w k) atTop atTop := by
    have h1 : ∀ᶠ k in atTop, (w k : ℝ) / n k ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [hpos] with k hk
      have h2 := (tower_pos _).trans hk
      have h3 := inv_pos.2 h2
      rwa [inv_div] at h3
    have h2 := (tendsto_nhdsWithin_iff.2 ⟨hw, h1⟩).inv_tendsto_nhdsGT_zero
    exact h2.congr fun k => by simp
  have hexp : Tendsto (fun k => ENNReal.ofReal (exp (-√((n k : ℝ) / w k)))) atTop (𝓝 0) := by
    have h1 := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_sqrt_atTop.comp hlim))
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ => bot_le) ?_
  have hd : ∀ᶠ k in atTop, 0 < d k := hnd.large.eventually_gt_atTop 0
  filter_upwards [hpos, hd, hratio.eventually (Ioo_mem_nhds (half_lt_self hα)
    (show α < 2 * α by linarith))] with k h1 h2 h3
  have h2' : (0 : ℝ) < d k := by exact_mod_cast h2
  refine hC (n k) (d k) (w k) (m k) ?_ ?_ h1.le (Ω k) (μ k) (P k) l
  · have := h3.2
    rw [div_lt_iff₀ h2'] at this; exact this.le
  · have h4 := h3.1
    rw [lt_div_iff₀ h2'] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith

/-- **Theorem 2, lower bound.** At every fixed aspect ratio, procedures with at most
`log* (n / w) - C` rounds of width `w = o(n)` clear the band with probability tending to zero. No
stability is assumed. -/
theorem rounds_fail {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∃ C : ℕ, ∀ n d w m : ℕ → ℕ, Proportional atTop n d α →
      Tendsto (fun k => (w k : ℝ) / n k) atTop (𝓝 0) →
      (∀ᶠ k in atTop, m k + C ≤ logStar (n k / w k)) →
      ∀ (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
        [∀ k, IsProbabilityMeasure (μ k)] (P : ∀ k, Procedure (Ω k) (n k) (d k) (w k) 1),
        Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
          {x | Clears a (x.2 * (P k).output (m k) x.1 x.2)}) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := rounds_near 1 0 hα ha
  refine ⟨C, fun n d w m hnd hw hm Ω _ μ _ P => ?_⟩
  simpa [Clears] using hC n d w m hnd hw hm Ω μ P 0

end Band
