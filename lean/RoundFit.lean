import Survivors
import Confine

/-! A returned direction whose coefficients are near a net point keeps some surviving row near
the prescribed point. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal

namespace Band

open Access Access.Exposure

variable {n d : ℕ}

/-- The fitted rows of a procedure have the law of the simulated ones. -/
lemma fit_law {Ω : Type*} [MeasurableSpace Ω] {w r : ℕ} (P : Procedure Ω n d w r) (m : ℕ) (ω : Ω)
    {S : Set (Matrix (Fin n) (Fin r) ℝ)} (hS : MeasurableSet S) :
    gmat (Fin n) (Fin d) {X | X * P.output m ω X ∈ S} ≤
      noise (Fin n) (Fin d) {ξ | (sim (P.machine m ω) ξ (P.total m)).2.2 *
        P.output m ω (sim (P.machine m ω) ξ (P.total m)).2.2 ∈ S} := by
  set q := P.machine m ω with hq
  set N := P.total m with hN
  have hE : MeasurableSet {X | X * P.output m ω X ∈ S} :=
    measurable_mmul measurable_id (P.measurable_output m measurable_const measurable_id) hS
  have h1 := congrArg (fun μ => μ (Prod.snd ⁻¹' {X | X * P.output m ω X ∈ S})) (run_joint q N)
  rw [Measure.map_apply (by fun_prop) (measurable_snd hE),
    Measure.map_apply (by fun_prop) (measurable_snd hE)] at h1
  refine (le_of_eq h1).trans ?_
  calc _ ≤ ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d)))
        ({ξ | (sim q ξ N).2.2 * P.output m ω (sim q ξ N).2.2 ∈ S} ×ˢ Set.univ) := by
        refine measure_mono fun p hp => ⟨?_, Set.mem_univ _⟩
        have h2 : fill (sim q p.1 N) p.2 * P.output m ω (fill (sim q p.1 N) p.2) ∈ S := hp
        rwa [P.output_fill m ω p.1 p.2] at h2
    _ = _ := by rw [Measure.prod_prod, measure_univ, mul_one]

lemma four_sq (x y s t : Fin n → ℝ) :
    ∑ i, (x i + y i + s i - t i) ^ 2 ≤ 4 * (x ⬝ᵥ x + y ⬝ᵥ y + s ⬝ᵥ s + t ⬝ᵥ t) := by
  simp only [dotProduct]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (x i - y i), sq_nonneg (x i - s i), sq_nonneg (x i + t i),
    sq_nonneg (y i - s i), sq_nonneg (y i + t i), sq_nonneg (s i + t i)]

section
variable {q : ℕ → Query (Fin n) (Fin d)} {N : ℕ}

/-- The fitted column in terms of the Gaussian columns and the exposed directions. -/
lemma column_eq (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (a c : ℕ → ℝ)
    (ha : ∀ k, (rgt q ξ k ⬝ᵥ rgt q ξ k) * a k = a k) (i : Fin n) :
    ∑ k ∈ Finset.range N, img q ξ k i * a k =
      (∑ k ∈ Finset.range N, c k • ((ξ k).2 + √d • lft q ξ k)) i +
        ((∑ k ∈ Finset.range N, (a k - c k) • (ξ k).2) i +
          (√d • ∑ k ∈ Finset.range N, (a k - c k) • lft q ξ k) i +
          (∑ k ∈ Finset.range N, (a k * (len q ξ k - √d)) • lft q ξ k) i -
          stair (lft q ξ) (fun k => (ξ k).2) N a i) := by
  simp only [stair, Finset.smul_sum, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [img_eq]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply]
  rw [← Finset.mul_sum]
  linear_combination ((len q ξ k * lft q ξ k i + ((ξ k).2 i -
    ∑ l ∈ Finset.range (k + 1), lft q ξ l ⬝ᵥ (ξ k).2 * lft q ξ l i))) * ha k

/-- Some row of the fitted column is near `z`. -/
theorem some_near {W M : ℕ} {D η p z ρ : ℝ} {F : Finset (ℕ → ℝ)}
    (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))
    (hD : (d : ℝ) ≤ D * n) (hn : 0 < n) (hp : 0 < p) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (h1 : (10 + 8 * D) * η ≤ p * ρ ^ 2) (h2 : 2 * |z| * √η ≤ ρ)
    (hF1 : ∀ c ∈ F, ∑ k ∈ Finset.range (M * W), c k ^ 2 ≤ 1 ^ 2)
    (hF : ∀ a : ℕ → ℝ, ∑ k ∈ Finset.range (M * W), a k ^ 2 ≤ 1 ^ 2 →
      ∃ c ∈ F, ∑ k ∈ Finset.range (M * W), (a k - c k) ^ 2 ≤ √η ^ 2)
    (hlen : ∀ k < M * W, lft q ξ k ≠ 0 → |len q ξ k - √d| ≤ √η * √d)
    (hcol : ∀ a : ℕ → ℝ, (∑ k ∈ Finset.range (M * W), a k • (ξ k).2) ⬝ᵥ
      (∑ k ∈ Finset.range (M * W), a k • (ξ k).2) ≤
        (1 + 1 / 2) * n * ∑ k ∈ Finset.range (M * W), a k ^ 2)
    (hstair : ∀ a : ℕ → ℝ, stair (lft q ξ) (fun k => (ξ k).2) (M * W) a ⬝ᵥ
      stair (lft q ξ) (fun k => (ξ k).2) (M * W) a ≤ η * n * ∑ k ∈ Finset.range (M * W), a k ^ 2)
    (halive : ∀ c ∈ F, n * p ≤ ((alive q W c z ρ ξ M).card : ℝ))
    (a : ℕ → ℝ) (ha : ∀ k, (rgt q ξ k ⬝ᵥ rgt q ξ k) * a k = a k)
    (ha1 : ∑ k ∈ Finset.range (M * W), a k ^ 2 = 1) :
    ∃ i, |∑ k ∈ Finset.range (M * W), img q ξ k i * a k - z| ≤ 3 * ρ := by
  obtain ⟨c, hc, hac⟩ := hF a (by rw [ha1]; norm_num)
  have hη2 : √η ^ 2 = η := sq_sqrt hη
  have hdd : √(d : ℝ) ^ 2 = d := sq_sqrt (Nat.cast_nonneg d)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hcon
  push Not at hcon
  set x := ∑ k ∈ Finset.range (M * W), (a k - c k) • (ξ k).2 with hx
  set y := √(d : ℝ) • ∑ k ∈ Finset.range (M * W), (a k - c k) • lft q ξ k with hy
  set s := ∑ k ∈ Finset.range (M * W), (a k * (len q ξ k - √d)) • lft q ξ k with hs
  set t := stair (lft q ξ) (fun k => (ξ k).2) (M * W) a with ht
  have ex : x ⬝ᵥ x ≤ 3 / 2 * n * η := by
    refine (hcol fun k => a k - c k).trans ?_
    rw [hη2] at hac
    calc _ ≤ (1 + 1 / 2) * (n : ℝ) * η := by gcongr
      _ = _ := by ring
  have ey : y ⬝ᵥ y ≤ d * η := by
    rw [hy, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hdd]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    exact ((frame_lft q ξ).sq_sum_le _ fun k => a k - c k).trans (hac.trans hη2.le)
  have es : s ⬝ᵥ s ≤ d * η := by
    rw [hs, (frame_lft q ξ).sq_sum _ fun k => a k * (len q ξ k - √d)]
    calc _ ≤ ∑ k ∈ Finset.range (M * W), a k ^ 2 * (η * d) := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases h0 : lft q ξ k = 0
          · rw [h0, dotProduct_zero, mul_zero]; positivity
          · rw [(lft_unit q ξ k).resolve_left h0, mul_one, mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← sq_abs]
            calc _ ≤ (√η * √d) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hlen k (Finset.mem_range.1 hk) h0) 2
              _ = _ := by rw [mul_pow, hη2, hdd]
      _ = _ := by rw [← Finset.sum_mul, ha1]; ring
  have et : t ⬝ᵥ t ≤ η * n := by
    refine (hstair a).trans ?_
    rw [ha1, mul_one]
  have htotal : ∑ i, (x i + y i + s i - t i) ^ 2 ≤ n * p * ρ ^ 2 := by
    refine (four_sq x y s t).trans ?_
    calc _ ≤ 4 * (3 / 2 * n * η + d * η + d * η + η * n) := by gcongr
      _ = (10 * n + 8 * d) * η := by ring
      _ ≤ (10 * n + 8 * (D * n)) * η := by gcongr
      _ = n * ((10 + 8 * D) * η) := by ring
      _ ≤ n * (p * ρ ^ 2) := by gcongr
      _ = _ := by ring
  have hcz : |z * ∑ k ∈ Finset.range (M * W), c k ^ 2 - z| ≤ ρ := by
    have h3 := sum_abs_sq_sub (N := M * W) (R := 1) (e := √η) zero_le_one (sqrt_nonneg _)
      (Finset.range (M * W)) (Finset.Subset.refl _) (by rw [ha1]; norm_num) (hF1 c hc) hac
    rw [ha1, abs_sub_comm] at h3
    rw [show z * ∑ k ∈ Finset.range (M * W), c k ^ 2 - z =
      z * (∑ k ∈ Finset.range (M * W), c k ^ 2 - 1) by ring, abs_mul]
    calc _ ≤ |z| * (2 * 1 * √η) := by gcongr
      _ = 2 * |z| * √η := by ring
      _ ≤ ρ := h2
  have hbig : ∀ i ∈ alive q W c z ρ ξ M, ρ ^ 2 < (x i + y i + s i - t i) ^ 2 := by
    intro i hi
    have h3 := alive_near hρ ξ hi
    have h4 := hcon i
    rw [column_eq ξ a c ha i] at h4
    have h5 : ρ < |x i + y i + s i - t i| := by
      by_contra h6
      push Not at h6
      refine absurd h4 (not_lt.2 ?_)
      set u := (∑ k ∈ Finset.range (M * W), c k • ((ξ k).2 + √(d : ℝ) • lft q ξ k)) i
      calc |u + (x i + y i + s i - t i) - z| =
            |(u - z * ∑ k ∈ Finset.range (M * W), c k ^ 2) + (x i + y i + s i - t i) +
              (z * ∑ k ∈ Finset.range (M * W), c k ^ 2 - z)| := by ring_nf
        _ ≤ _ + _ + _ := abs_add_three _ _ _
        _ ≤ ρ + ρ + ρ := by gcongr
        _ = 3 * ρ := by ring
    rw [← sq_abs (x i + y i + s i - t i)]
    exact pow_lt_pow_left₀ h5 hρ.le two_ne_zero
  have hcard := halive c hc
  have hne : (alive q W c z ρ ξ M).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (alive q W c z ρ ξ M).card := lt_of_lt_of_le (by positivity) hcard
    exact_mod_cast this
  have h6 := Finset.sum_lt_sum_of_nonempty hne hbig
  rw [Finset.sum_const, nsmul_eq_mul] at h6
  have h7 := Finset.sum_le_univ_sum_of_nonneg (s := alive q W c z ρ ξ M)
    (f := fun i => (x i + y i + s i - t i) ^ 2) fun i => sq_nonneg _
  have h8 := mul_le_mul_of_nonneg_right hcard (sq_nonneg ρ)
  linarith

end

end Band
