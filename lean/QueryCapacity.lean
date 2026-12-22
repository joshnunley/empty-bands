import QueryConfined
import ListFit

/-! Theorems 1 and 3 for procedures that ask `o(n d)` adaptive scalar questions `tr (Aᵀ X)`. The
lower bounds use `queries_confined`. For the upper bounds the matrix products of the earlier
procedures are written as scalar questions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure
open Multi (Survey)

/-- **No success above the capacity.** Procedures with `o(n d)` adaptive scalar questions fail with
probability tending to one when the limit `u²` of `d / n` is below the height of the recursion. -/
theorem queries_fail {a u : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu : u ^ 2 < peak (1 / a ^ 2))
    {n d : ℕ → ℕ} (h : Growing n d u) {N : ℕ → ℕ}
    (hN : Tendsto (fun k => (N k : ℝ) / (n k * d k)) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (S : ∀ k, Survey (Ω k) (n k) (d k) 1) :
    Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      {x | Clears a (x.2 * (S k).output (N k) x.1 x.2)}) atTop (𝓝 0) :=
  confined_fail ha hu h.pos (queries_confined hu0 h hN μ S)

/-- **Theorem 3, lower bound for scalar questions.** Below the least distance `W∞` between `ν` and
the region, procedures with `o(n d)` adaptive scalar questions match the lists with probability
tending to zero. -/
theorem queries_lists_fail {n d : ℕ → ℕ} {r : ℕ} {u : ℝ} (hu : 0 < u) (h : Growing n d u)
    {N : ℕ → ℕ} (hN : Tendsto (fun k => (N k : ℝ) / (n k * d k)) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (S : ∀ k, Survey (Ω k) (n k) (d k) r) {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν]
    {Y : ∀ k, Mat (n k) r} (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ENNReal.ofReal c < ⨅ μ ∈ region r u, Winf μ ν) :
    Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      {x | Winf (rowLaw (x.2 * (S k).output (N k) x.1 x.2)) (rowLaw (Y k)) ≤ ENNReal.ofReal c})
      atTop (𝓝 0) :=
  confined_lists h.pos (queries_confined hu h hN μ S) hY hc0 hc

/-- The entries of `o(d)` product columns are `o(n d)` scalar questions. -/
lemma few_questions {n d : ℕ → ℕ} {u : ℝ} (h : Growing n d u) (hd : ∀ k, 0 < d k) {m w : ℕ → ℕ}
    (hw : Tendsto (fun k => ((m k : ℝ) + 1) * (w k + 1) / d k) atTop (𝓝 0)) :
    Tendsto (fun k => ((m k * (n k * w k + d k * w k) : ℕ) : ℝ) / (n k * d k)) atTop (𝓝 0) := by
  have h1 := hw.mul ((growing_quot h).const_add 1)
  rw [zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun k => by positivity) fun k => ?_
  have hn' : (0 : ℝ) < n k := by exact_mod_cast h.pos k
  have hd' : (0 : ℝ) < d k := by exact_mod_cast hd k
  have e : ((m k * (n k * w k + d k * w k) : ℕ) : ℝ) / (n k * d k) =
      (m k : ℝ) * w k / d k * (1 + d k / n k) := by
    push_cast; field_simp
  change ((m k * (n k * w k + d k * w k) : ℕ) : ℝ) / (n k * d k) ≤
    ((m k : ℝ) + 1) * (w k + 1) / d k * (1 + d k / n k)
  rw [e]
  gcongr <;> linarith

/-- **The rounds of Theorem 2 use `o(n d)` scalar questions**, for every width `w = o(n)`. -/
theorem rounds_questions {n d w : ℕ → ℕ} {u : ℝ} (h : Growing n d u) (hd : ∀ k, 0 < d k)
    (hw1 : ∀ k, 1 ≤ w k) (hw : Tendsto (fun k => (w k : ℝ) / n k) atTop (𝓝 0)) (hu : 0 < u)
    (C : ℕ) :
    Tendsto (fun k => (((logStar (n k / w k) + C) * (n k * w k + d k * w k) : ℕ) : ℝ) /
      (n k * d k)) atTop (𝓝 0) := by
  have hx : Tendsto (fun k => (n k : ℝ) / w k) atTop atTop := by
    have h1 : Tendsto (fun k => (w k : ℝ) / n k) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hw, Eventually.of_forall fun k =>
        Set.mem_Ioi.2 (div_pos (Nat.cast_pos.2 (hw1 k)) (Nat.cast_pos.2 (h.pos k)))⟩
    exact h1.inv_tendsto_nhdsGT_zero.congr fun k => by simp
  have h1 : Tendsto (fun k => (1 + C : ℝ) * (√((n k : ℝ) / w k))⁻¹ * (1 + (n k : ℝ) / d k)) atTop
      (𝓝 ((1 + C) * 0 * (1 + (u ^ 2)⁻¹))) := by
    refine ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hx)).const_mul _).mul
      (Tendsto.const_add 1 ?_)
    exact ((growing_quot h).inv₀ (by positivity)).congr fun k => by rw [inv_div]
  rw [mul_zero, zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun k => by positivity) ?_
  filter_upwards [hx.eventually (logStar_small (K := 1) zero_le_one),
    hx.eventually_ge_atTop 1] with k k1 k2
  have hn' : (0 : ℝ) < n k := by exact_mod_cast h.pos k
  have hd' : (0 : ℝ) < d k := by exact_mod_cast hd k
  have hw' : (0 : ℝ) < w k := by exact_mod_cast hw1 k
  have hsx : 1 ≤ √((n k : ℝ) / w k) := Real.one_le_sqrt.2 k2
  have h2 : (logStar (n k / w k : ℝ) : ℝ) ≤ √((n k : ℝ) / w k) := by
    refine le_trans ?_ k1
    have h6 : (logStar (n k / w k : ℝ) : ℝ) < 2 ^ logStar (n k / w k : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self
    have h7 : (2 : ℝ) ^ logStar (n k / w k : ℝ) ≤ 2 ^ (logStar (n k / w k : ℝ) + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h8 : (1 : ℝ) ≤ 2 ^ (logStar (n k / w k : ℝ) + 2) := one_le_pow₀ (by norm_num)
    nlinarith
  have h3 : (logStar (n k / w k : ℝ) : ℝ) + C ≤ (1 + C) * √((n k : ℝ) / w k) := by
    have : (C : ℝ) * 1 ≤ C * √((n k : ℝ) / w k) := by gcongr
    linarith
  have e : (((logStar (n k / w k) + C) * (n k * w k + d k * w k) : ℕ) : ℝ) / (n k * d k) =
      ((logStar (n k / w k : ℝ) : ℝ) + C) * ((n k : ℝ) / w k)⁻¹ * (1 + n k / d k) := by
    push_cast; field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ((logStar (n k / w k : ℝ) : ℝ) + C) * ((n k : ℝ) / w k)⁻¹
      ≤ (1 + C) * √((n k : ℝ) / w k) * ((n k : ℝ) / w k)⁻¹ := by gcongr
    _ = (1 + C) * (√((n k : ℝ) / w k))⁻¹ := by
        have h9 : ((n k : ℝ) / w k)⁻¹ = (√((n k : ℝ) / w k))⁻¹ * (√((n k : ℝ) / w k))⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
        rw [h9]
        field_simp

/-- **Theorem 1, one procedure for both restrictions, with scalar questions.** Below the capacity
some procedures with `o(n d)` scalar questions and without a seed are noise-stable and clear the
band with probability tending to one. -/
theorem queries_succeed {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (hcap : α < 1 / peak (1 / a ^ 2))
    {n d : ℕ → ℕ} (hp : ∀ k, 0 < n k ∧ 0 < d k) (h : Proportional atTop n d α) :
    ∃ (N : ℕ → ℕ) (S : ∀ k, Survey Unit (n k) (d k) 1),
      Tendsto (fun k => (N k : ℝ) / (n k * d k)) atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | Clears a (X * (S k).output (N k) () X)}) atTop (𝓝 1) ∧
      Stable (fun _ => Measure.dirac ()) fun k ω X => (S k).output (N k) ω X := by
  obtain ⟨m, P, h1, h2, h3⟩ := both_restrictions ha hα hcap hp h
  choose S hS using fun k => Multi.survey_exists (P k) (m k)
  refine ⟨fun k => m k * (n k * 1 + d k * 1), S,
    few_questions (h.growing hα hp) (fun k => (hp k).2) (w := fun _ => 1)
      (h1.congr fun k => by norm_num), ?_, ?_⟩
  · simpa only [hS] using h2
  · simpa only [hS] using h3

/-- **Theorem 3, upper bound with scalar questions.** One procedure without a seed is noise-stable
and matches the lists with `o(n d)` scalar questions. -/
theorem queries_lists_fit {r : ℕ} (hr : 0 < r) {u : ℝ} (hu : 0 < u) {n d : ℕ → ℕ}
    (h : Growing n d u) (hrd : ∀ k, r ≤ d k) {ν : Measure (Fin r → ℝ)}
    [IsProbabilityMeasure ν] {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) ν) atTop (𝓝 0)) {c : ℝ}
    (hc : ⨅ μ ∈ region r u, Winf μ ν < ENNReal.ofReal c) :
    ∃ (N : ℕ → ℕ) (S : ∀ k, Survey Unit (n k) (d k) r),
      Tendsto (fun k => (N k : ℝ) / (n k * d k)) atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Winf (rowLaw (X *
        (S k).output (N k) () X)) (rowLaw (Y k)) ≤ ENNReal.ofReal c}) atTop (𝓝 0) ∧
      Stable (fun _ => Measure.dirac ()) fun k ω X => (S k).output (N k) ω X := by
  obtain ⟨m, P, h1, h2, h3⟩ := lists_both hr hu h hrd hY hc
  choose S hS using fun k => Multi.survey_exists (P k) (m k)
  refine ⟨fun k => m k * (n k * r + d k * r), S,
    few_questions h (fun k => hr.trans_le (hrd k)) (w := fun _ => r) h1, ?_, ?_⟩
  · simpa only [hS] using h2
  · simpa only [hS] using h3

/-- A number `c` separates the aspect ratios `n / d` at which some procedures with `o(n d)`
adaptive scalar questions clear the band from those at which all of them fail. -/
def IsQueryCapacity (a c : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ n d : ℕ → ℕ, (∀ k, 0 < n k ∧ 0 < d k) → Proportional atTop n d α →
    (α < c → ∃ (N : ℕ → ℕ) (S : ∀ k, Survey Unit (n k) (d k) 1),
      Tendsto (fun k => (N k : ℝ) / (n k * d k)) atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | Clears a (X * (S k).output (N k) () X)}) atTop (𝓝 1)) ∧
    (c < α → ∀ N : ℕ → ℕ, Tendsto (fun k => (N k : ℝ) / (n k * d k)) atTop (𝓝 0) →
      ∀ (Ω : ℕ → Type) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
        [∀ k, IsProbabilityMeasure (μ k)] (S : ∀ k, Survey (Ω k) (n k) (d k) 1),
      Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
        {x | Clears a (x.2 * (S k).output (N k) x.1 x.2)}) atTop (𝓝 0))

/-- **Theorem 1, equation (4), for scalar questions.** The capacity is the same as for matrix
products and for noise-stable procedures. -/
theorem query_capacity {a : ℝ} (ha : 0 < a) : IsQueryCapacity a (1 / peak (1 / a ^ 2)) := by
  intro α hα n d hp h
  have hu2 : √(1 / α) ^ 2 = 1 / α := Real.sq_sqrt (by positivity)
  refine ⟨fun hlt => ?_, fun hlt N hN Ω _ μ _ S => ?_⟩
  · obtain ⟨N, S, h1, h2, -⟩ := queries_succeed ha hα hlt hp h
    exact ⟨N, S, h1, h2⟩
  · refine queries_fail ha (Real.sqrt_pos.2 (by positivity)) ?_ (h.growing hα hp) hN μ S
    rw [hu2, one_div_lt hα (peak_pos (by positivity))]; exact hlt

end Band
