import Grid
import Counting

/-! Passage from peak value to capacity. A value at time a⁻² is the
reciprocal restricted capacity. The two limiting profile estimates and
the Gaussian derivative at zero are hypotheses, not numerical inputs. -/
namespace Band
open Filter Topology
noncomputable section

theorem horizon_lower {A : Type*}
    (M : A → ℝ) (m : ℝ) (w : A) (hw : 1/36 ≤ M w)
    (top : ∀ i, M i ≤ m) : 1/36 ≤ m := hw.trans (top w)

theorem unrestricted_leading {y L l E : ℕ → ℝ}
    (hL : Tendsto (fun i => l i / L i) atTop (𝓝 0))
    (hE : Tendsto (fun i => E i / L i) atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, 0 < L i)
    (bounds : ∀ᶠ i in atTop, y i = L i + l i + E i) :
    Tendsto (fun i => y i / L i) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).add hL).add hE
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [hp,bounds] with i hi h
  rw [h,add_div,add_div,div_self hi.ne']

theorem restricted_limit {a p height : ℕ → ℝ} {b m : ℝ}
    (hb : 0 < b) (hm : 1/36 ≤ m)
    (ha : ∀ᶠ i in atTop, 0 < a i)
    (mass : Tendsto (fun i => height i / a i) atTop (𝓝 (m*b)))
    (small : Tendsto (fun i => p i / a i) atTop (𝓝 (2*b))) :
    Tendsto (fun i => p i * (height i)⁻¹) atTop (𝓝 (2/m)) := by
  have m0 : 0 < m := by linarith
  have h := small.div mass (mul_pos m0 hb).ne'
  rw [mul_div_mul_right _ _ hb.ne'] at h
  apply h.congr'
  filter_upwards [ha] with i hi
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hi.ne',div_eq_mul_inv]

theorem separated {all stable p L : ℕ → ℝ} {m : ℝ}
    (hm : 1/36 ≤ m)
    (hs : Tendsto (fun i => p i * stable i) atTop (𝓝 (2/m)))
    (hu : Tendsto (fun i => p i * all i / L i) atTop (𝓝 1))
    (pos : ∀ᶠ i in atTop, 0 < p i) :
    Tendsto (fun i => all i / stable i / L i) atTop (𝓝 (m/2)) := by
  have m0 : 0 < m := by linarith
  have h := hu.div hs (show (2:ℝ)/m ≠ 0 by positivity)
  rw [one_div,inv_div] at h
  apply h.congr'
  filter_upwards [pos] with i hi
  simp only [Pi.div_apply]
  rw [div_right_comm, mul_div_mul_left _ _ hi.ne']

/-- If, for every fixed b, the lower bound is valid up to an error
η that can tend to zero, the normalized limiting height is at least
the central Gaussian density times the limiting mass. -/
theorem central_window {L m γ : ℝ} {b p : ℕ → ℝ}
    (lim : Tendsto (fun i => p i / (2*b i)) atTop (𝓝 γ))
    (h : ∀ i, ∀ η : ℝ, 0 < η → (m*p i - η)/(2*b i) ≤ L) :
    m * γ ≤ L := by
  apply le_of_tendsto (lim.const_mul m)
  refine Eventually.of_forall fun i => ?_
  have hη : Tendsto (fun e : ℝ => (m*p i - e)/(2*b i)) (𝓝[>] 0)
      (𝓝 ((m*p i - 0)/(2*b i))) :=
    (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).div_const _
  have h' := le_of_tendsto hη (eventually_mem_nhdsWithin.mono fun e he => h i e he)
  simpa [mul_div_assoc] using h'
end
end Band
