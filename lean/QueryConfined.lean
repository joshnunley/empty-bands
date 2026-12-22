import QuerySimulation
import ListFail
import Sway

/-! Procedures that ask adaptive scalar questions `tr (Aᵀ X)` about the matrix. When the number of
questions is `o(n d)`, their row laws approach the region. The simulation theorem in
`QuerySimulation` replaces the questions by few matrix products on a second Gaussian matrix, which
is close to the first one in operator norm, and `Access.products_upper` applies to the products. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure
open Multi (Survey tell)

section products
variable {Ω : Type*} [MeasurableSpace Ω] {n d w r r' : ℕ}

/-- The procedure with the same requests that returns another frame, computed from the seed and the
replies. -/
def reframe (P : Procedure Ω n d w r') {F : Ω × Reply n d w → Mat d r} (hF : Measurable F)
    (ho : ∀ x, (F x)ᵀ * F x = 1) : Procedure Ω n d w r where
  forward := P.forward
  backward := P.backward
  frame := F
  forward_meas := P.forward_meas
  backward_meas := P.backward_meas
  frame_meas := hF
  orth := ho

lemma reframe_output (P : Procedure Ω n d w r') {F : Ω × Reply n d w → Mat d r}
    (hF : Measurable F) (ho : ∀ x, (F x)ᵀ * F x = 1) (m : ℕ) (ω : Ω) (X : Mat n d) :
    (reframe P hF ho).output m ω X = F (ω, P.replies ω X m) := by
  have h : (reframe P hF ho).replies ω X m = P.replies ω X m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Procedure.replies, ih]; rfl
  rw [Procedure.output, h]; rfl

/-- **Few scalar questions can be replaced by few matrix products.** The two procedures return the
same frame almost surely, for two Gaussian matrices at small distance in operator norm. -/
theorem queries_products {C₀ ε : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε) :
    ∃ κ > 0, ∃ a > 0, ∃ N₀ : ℕ, ∀ N n d r k : ℕ, N₀ ≤ N → (n : ℝ) + d ≤ C₀ * N →
      (k : ℝ) ≤ κ * (N : ℝ) ^ 2 → ∀ S : Survey Unit n d r,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (m : ℕ)
        (P : Procedure Ω n d 1 r) (Γ : Measure (Mat n d × (Ω × Mat n d))),
        (m : ℝ) ≤ ε * N ∧ Γ.map Prod.fst = gmat (Fin n) (Fin d) ∧
        Γ.map Prod.snd = ν.prod (gmat (Fin n) (Fin d)) ∧
        (∀ᵐ x ∂Γ, S.output k () x.1 = P.output m x.2.1 x.2.2) ∧
        Γ {x | ¬ Big (ε * √N) (x.1 - x.2.2)} ≤ ENNReal.ofReal (Real.exp (-(a * N))) := by
  obtain ⟨κ, hκ, a, ha, N₀, H⟩ := Simulate.questions_by_products hC₀ hε
  refine ⟨κ, hκ, a, ha, N₀, fun N n d r k hN hnd hk S => ?_⟩
  obtain ⟨Ω, mΩ, ν, hν, m, P, D, Γ, hD, g1, g2, g3, g4, g5⟩ := H N n d k hN hnd hk S.ask S.ask_meas
  refine ⟨Ω, mΩ, ν, hν, m, reframe P (F := fun x => S.frame ((), D x))
    (S.frame_meas.comp (measurable_const.prodMk hD)) (fun _ => S.orth _), Γ, g1, g2, g3, ?_, g5⟩
  filter_upwards [g4] with x hx
  rw [reframe_output, Survey.output, hx]

end products

section seed
variable {Ω : Type*} [MeasurableSpace Ω] {n d r : ℕ}

/-- The questions for one value of the seed. -/
def fixSeed (S : Survey Ω n d r) (ω : Ω) : Survey Unit n d r where
  ask j x := S.ask j (ω, x.2)
  frame x := S.frame (ω, x.2)
  ask_meas j := (S.ask_meas j).comp (measurable_const.prodMk measurable_snd)
  frame_meas := S.frame_meas.comp (measurable_const.prodMk measurable_snd)
  orth _ := S.orth _

lemma fixSeed_output (S : Survey Ω n d r) (ω : Ω) (N : ℕ) (X : Mat n d) :
    (fixSeed S ω).output N () X = S.output N ω X := by
  have h : tell (fixSeed S ω).ask () X N = tell S.ask ω X N := by
    induction N with
    | zero => rfl
    | succ N ih => rw [Multi.tell, Multi.tell, ih]; rfl
  change S.frame (ω, tell (fixSeed S ω).ask () X N) = _
  rw [h]; rfl

/-- The rows of the projected data. -/
lemma measurable_queried (S : Survey Ω n d r) (N : ℕ) :
    Measurable fun x : Ω × Mat n d => x.2 * S.output N x.1 x.2 :=
  measurable_mmul measurable_snd (S.output_meas N)

end seed

/-- The row law of a frame moves little when the matrix moves little in operator norm. -/
lemma W2_frame {n d r : ℕ} (hn : 0 < n) {K : ℝ} (hK : 0 ≤ K) {X X' : Mat n d}
    (h : Big K (X - X')) {Q : Mat d r} (hQ : Qᵀ * Q = 1) :
    W2 (rowLaw (X * Q)) (rowLaw (X' * Q)) ≤ ENNReal.ofReal (K * √r / √n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine W2_rows hn (by positivity) ?_
  have h1 := h.mul_le hK Q
  rw [frame_norm hQ, Matrix.sub_mul] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_sq] at h2
  rw [div_pow, Real.sq_sqrt hn'.le, mul_div_cancel₀ _ hn'.ne']
  refine le_trans (le_of_eq ?_) h2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq _).symm

/-- **Upper bound for scalar questions.** If their number is a small proportion of `n d`, the row
law is within `ε` of the region, except with exponentially small probability, for every measurable
procedure and every seed. -/
theorem queries_upper (r : ℕ) {u : ℝ} (hu : 0 < u) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∃ D₀ : ℕ, ∀ n d k : ℕ, 0 < n → D₀ ≤ d → |√(d / n) - u| ≤ κ →
      (k : ℝ) ≤ κ * (n * d) → ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (S : Survey Ω n d r),
        (μ.prod (gmat (Fin n) (Fin d))) {x | ENNReal.ofReal ε ≤
          distW2 (rowLaw (x.2 * S.output k x.1 x.2)) (region r u)} ≤
            2 * ENNReal.ofReal (Real.exp (-(κ * d))) := by
  obtain ⟨κ, hκ, D₀, hP⟩ := products_upper r u (half_pos hε)
  obtain ⟨β, hβ⟩ : ∃ β, β = min (κ / 4) (ε / (2 * (u + 1) * (√r + 1))) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β ≤ κ / 4 := by rw [hβ]; exact min_le_left _ _
  have hβ2 : β ≤ ε / (2 * (u + 1) * (√r + 1)) := by rw [hβ]; exact min_le_right _ _
  obtain ⟨κ₁, hκ₁, c, hc, N₀, hN₀⟩ := queries_products (C₀ := 4 / u ^ 2 + 1) (by positivity) hβ0
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = min (min (min κ c) (min (u / 2) 1)) (κ₁ * u ^ 2 / 4) := ⟨_, rfl⟩
  have q0 : 0 < κ' := by rw [hκ']; positivity
  have q6 : κ' ≤ min (min κ c) (min (u / 2) 1) := by rw [hκ']; exact min_le_left _ _
  have q1 : κ' ≤ κ := q6.trans ((min_le_left _ _).trans (min_le_left _ _))
  have q2 : κ' ≤ c := q6.trans ((min_le_left _ _).trans (min_le_right _ _))
  have q3 : κ' ≤ u / 2 := q6.trans ((min_le_right _ _).trans (min_le_left _ _))
  have q4 : κ' ≤ 1 := q6.trans ((min_le_right _ _).trans (min_le_right _ _))
  have q5 : κ' ≤ κ₁ * u ^ 2 / 4 := by rw [hκ']; exact min_le_right _ _
  refine ⟨κ', q0, max (max D₀ N₀) (max 1 ⌈4 / κ⌉₊), fun n d k hn hdD hdu hk Ω _ μ _ S => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have d1 : D₀ ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hdD
  have d2 : N₀ ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hdD
  have d3 : 1 ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hdD
  have d4 : 4 / κ ≤ d :=
    Nat.ceil_le.1 (((le_max_right _ _).trans (le_max_right _ _)).trans hdD)
  have hd' : (0 : ℝ) < d := by exact_mod_cast d3
  -- the two dimensions are comparable
  have s1 : u / 2 ≤ √(d / n : ℝ) := by have := (abs_le.1 hdu).1; linarith
  have s2 : √(d / n : ℝ) ≤ u + 1 := by have := (abs_le.1 hdu).2; linarith
  have hnd : (n : ℝ) ≤ 4 / u ^ 2 * d := by
    have h1 := pow_le_pow_left₀ (by positivity) s1 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hn'] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hk2 : (k : ℝ) ≤ κ₁ * (d : ℝ) ^ 2 := by
    calc (k : ℝ) ≤ κ' * (n * d) := hk
      _ ≤ κ₁ * u ^ 2 / 4 * (4 / u ^ 2 * d * d) := by gcongr
      _ = κ₁ * (d : ℝ) ^ 2 := by field_simp
  let E : Set (Ω × Mat n d) := {x | ENNReal.ofReal ε ≤
    distW2 (rowLaw (x.2 * S.output k x.1 x.2)) (region r u)}
  have hE : MeasurableSet E := measurable_queried S k (measurableSet_far hn (region r u) _)
  have hslice (ω : Ω) : gmat (Fin n) (Fin d) (Prod.mk ω ⁻¹' E) ≤
      2 * ENNReal.ofReal (Real.exp (-(κ' * d))) := by
    obtain ⟨Ω', mΩ, ν, hν, m, P, Γ, g1, g2, g3, g4, g5⟩ :=
      hN₀ d n d r k d2 (by linarith) hk2 (fixSeed S ω)
    have hm : ((m : ℝ) + 1) * ((1 : ℕ) + 1) ≤ κ * d := by
      have h1 : (m : ℝ) ≤ κ / 4 * d := g1.trans (by gcongr)
      rw [div_le_iff₀ hκ] at d4
      push_cast
      linarith
    have h2 := hP n d 1 m hn d1 (hdu.trans q1) hm Ω' ν P
    have hA : MeasurableSet (Prod.mk ω ⁻¹' E) := measurable_prodMk_left hE
    have h4 : gmat (Fin n) (Fin d) (Prod.mk ω ⁻¹' E) = Γ (Prod.fst ⁻¹' (Prod.mk ω ⁻¹' E)) := by
      rw [← g2, Measure.map_apply measurable_fst hA]
    have h5 : Γ (Prod.snd ⁻¹' {x | ENNReal.ofReal (ε / 2) ≤ distW2 (P.fitted m x) (region r u)}) ≤
        ENNReal.ofReal (Real.exp (-(κ' * d))) := by
      refine (Measure.le_map_apply measurable_snd.aemeasurable _).trans ?_
      rw [g3]
      exact h2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (by gcongr))))
    have h6 : Γ {x | ¬ Big (β * √d) (x.1 - x.2.2)} ≤ ENNReal.ofReal (Real.exp (-(κ' * d))) :=
      g5.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (by gcongr))))
    rw [h4, two_mul]
    refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add h5 h6))
    filter_upwards [g4] with x hx hx1
    by_contra hno
    obtain ⟨f1, f2⟩ := not_or.1 hno
    have f2 : Big (β * √d) (x.1 - x.2.2) := not_not.1 f2
    have f1 : distW2 (rowLaw (x.2.2 * P.output m x.2.1 x.2.2)) (region r u) <
      ENNReal.ofReal (ε / 2) := not_le.1 f1
    have hx1 : ENNReal.ofReal ε ≤ distW2 (rowLaw (x.1 * S.output k ω x.1)) (region r u) := hx1
    rw [fixSeed_output] at hx
    rw [hx] at hx1
    have f3 := W2_frame hn (by positivity) f2 (P.orth (x.2.1, P.replies x.2.1 x.2.2 m))
    have f4 : β * √d * √r / √n ≤ ε / 2 := by
      calc β * √d * √r / √n = β * √(d / n) * √r := by
            rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
        _ ≤ ε / (2 * (u + 1) * (√r + 1)) * (u + 1) * (√r + 1) := by gcongr; linarith
        _ = ε / 2 := by field_simp
    have := rowLaw_prob hn (x.2.2 * P.output m x.2.1 x.2.2)
    refine absurd hx1 (not_le.2 ?_)
    calc distW2 (rowLaw (x.1 * P.output m x.2.1 x.2.2)) (region r u)
        ≤ W2 (rowLaw (x.1 * P.output m x.2.1 x.2.2)) (rowLaw (x.2.2 * P.output m x.2.1 x.2.2)) +
            distW2 (rowLaw (x.2.2 * P.output m x.2.1 x.2.2)) (region r u) :=
          distW2_triangle _ _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (f3.trans (ENNReal.ofReal_le_ofReal f4))) (f3.trans (ENNReal.ofReal_le_ofReal f4)) f1
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  change (μ.prod (gmat (Fin n) (Fin d))) E ≤ _
  rw [Measure.prod_apply hE]
  exact (lintegral_mono hslice).trans (by simp)

/-- **The row laws of all procedures with `o(n d)` scalar questions approach the region.** -/
theorem queries_confined {n d : ℕ → ℕ} {r : ℕ} {u : ℝ} (hu : 0 < u) (h : Growing n d u)
    {N : ℕ → ℕ} (hN : Tendsto (fun k => (N k : ℝ) / (n k * d k)) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (S : ∀ k, Survey (Ω k) (n k) (d k) r) :
    Confined (fun k => (μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      (fun k x => x.2 * (S k).output (N k) x.1 x.2) u := fun ε hε => by
  obtain ⟨κ, hκ, D₀, h1⟩ := queries_upper r hu hε
  refine tendsto_of_small fun η hη => ?_
  filter_upwards [h.eventually hκ (max D₀ 1), hN.eventually (ge_mem_nhds hκ),
    exp_small hκ h.large (half_pos hη)] with k h2 h3 h4
  have hd : (0 : ℝ) < d k := by exact_mod_cast (le_max_right D₀ 1).trans h2.1
  have hn : (0 : ℝ) < n k := by exact_mod_cast h.pos k
  refine (h1 (n k) (d k) (N k) (h.pos k) ((le_max_left _ _).trans h2.1) h2.2
    ((div_le_iff₀ (by positivity)).1 h3) (Ω k) (μ k) (S k)).trans ?_
  calc 2 * ENNReal.ofReal (Real.exp (-(κ * d k))) ≤ 2 * ENNReal.ofReal (η / 2) := by
        gcongr
    _ = ENNReal.ofReal η := by
        rw [two_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end Band
