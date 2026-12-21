import Grid

/-! The second-moment envelope and omitted tail at the final grid cut. -/
namespace Band
noncomputable section
open MeasureTheory Set

/-- For U=(1-G)₊ use the full even moments as upper bounds. -/
theorem envelope_constants (u : ℕ → ℝ) (u2 : u 2 ≤ 2) (u4 : u 4 ≤ 10) (u6 : u 6 ≤ 76)
    (p : ∀ i, 0 ≤ u i) (one : u 1 ^ 2 ≤ u 2)
    (three : u 3 ^ 2 ≤ u 2 * u 4) (five : u 5 ^ 2 ≤ u 4 * u 6) :
    2/3 * u 3 + 2*u 1 ≤ 8 ∧ 1/15 * u 5 + 2/3 * u 3 ≤ 32 := by
  have a : u 1 ≤ 2 := by nlinarith
  have b : u 3 ≤ 5 := by nlinarith [mul_le_mul_of_nonneg_right u2 (p 4)]
  have c : u 5 ≤ 28 := by nlinarith [mul_le_mul_of_nonneg_right u4 (p 6)]
  constructor <;> linarith

theorem tail_mass {F : ℝ → ℝ} {T H : ℝ} (ht : 1 ≤ T) (hp : 0 < H)
    (nf : ∀ x, 0 ≤ F x)
    (hf : Integrable F) (hm : Integrable (fun x => x^2 * F x))
    (moment : 2 * (∫ x in Ioi (0:ℝ), x^2*F x) ≤ 32+8*(T-1)) :
    2 * (∫ t in Ioi H, F t) ≤ 32*(1+T)/H^2 := by
  have a : (∫ x in Ioi H, H^2 * F x) ≤ ∫ x in Ioi H, x^2*F x := by
    apply setIntegral_mono_on (hf.integrableOn.const_mul (H^2))
      hm.integrableOn measurableSet_Ioi
    intro x hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (le_of_lt hx) 2) (nf x)
  have b : (∫ x in Ioi H, x^2*F x) ≤ ∫ x in Ioi (0:ℝ), x^2*F x := by
    apply setIntegral_mono_set hm.integrableOn
    · exact Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg x) (nf x)
    · exact Filter.Eventually.of_forall fun _ h => lt_trans hp h
  rw [integral_const_mul] at a
  apply (le_div_iff₀ (pow_pos hp 2)).mpr
  linarith

/-- The supremum argument with the moment bound in place of the tail
hypothesis. The index may run over arbitrary finite price schedules. -/
theorem finite_grid {ι : Type*} [Nonempty ι] {ε P H M R D T m q : ℝ}
    (f g F G x y : ι → ℝ → ℝ)
    (he : 0 < ε) (hp : 0 < H) (ht : 1 ≤ T)
    (bound : ∀ i t, f i t ≤ (x i t + y i t)^2)
    (fixed : ∀ i t, x i t ^ 2 ≤ g i t) (residual : ∀ i t, y i t ^ 2 ≤ 2*P)
    (runs : ∀ i, Evolution (f i) (g i) (F i) (G i))
    (hf : ∀ i z, 0 ≤ F i z) (hg : ∀ i z, 0 ≤ G i z)
    (ig : ∀ i, Integrable (G i)) (fi : ∀ i, Integrable (F i))
    (im : ∀ i, Integrable (fun t => t^2 * F i t))
    (moment : ∀ i, 2 * (∫ t in Ioi (0:ℝ), t^2 * F i t) ≤ 32+8*(T-1))
    (grid : ∀ i, Mass (G i) ≤ R*D*M)
    (limit : m ≤ ⨆ i, Mass (F i))
    (hq : 0 ≤ q) (hm : m ≤ 8)
    (ext : ℕ → ℝ) (lim : Filter.Tendsto ext Filter.atTop (nhds m))
    (loss : ∀ n, M - 598*q ≤ (1+8*q)*ext n) :
    M-664*q ≤ m ∧ m ≤ (1+ε)*R*D*M + 4*H*(1+ε⁻¹)*P + 32*(1+T)/H^2 := by
  refine ⟨by linarith [horizon hq hm ext lim loss], ?_⟩
  exact grid_upper f g F G x y he hp bound fixed residual runs hg ig fi
    (fun i => tail_mass ht hp (hf i) (fi i) (im i) (moment i)) grid limit

end
end Band
