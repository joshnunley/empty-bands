import Stages
import Tags

/-! A stable starting point for the corrections with few rounds, and maps of some of the columns. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

section tools
variable {n d : ℕ → ℕ}

/-- Limits of stable maps are stable, when the convergence is uniform in the data. -/
lemma calm_limit {p q : ℕ → ℕ} {F : ∀ k, Mat (n k) (d k) → Mat (p k) (q k)} {s : ℕ → ℝ}
    (hs : ∀ k, 0 < s k) (h : ∀ ε > 0, ∃ G : ∀ k, Mat (n k) (d k) → Mat (p k) (q k), Calm G s ∧
      ∀ᶠ k in atTop, ∀ X, ‖F k X - G k X‖ ≤ ε * s k) : Calm F s := by
  intro ε hε θ hθ
  obtain ⟨G, hG, hFG⟩ := h (ε / 4) (by positivity)
  filter_upwards [hG (ε / 4) (by positivity) θ hθ] with ρ hρ
  filter_upwards [hρ, hFG] with k k1 k2
  refine (measure_mono fun x hx => ?_).trans k1
  rw [Set.mem_ofPred_eq] at hx ⊢
  by_contra hno
  rw [not_le] at hno
  simp only [jolt] at hx hno
  have h1 := k2 x.2.1
  have h2 := k2 (blur ρ x.2.1 x.2.2)
  have e : F k x.2.1 - F k (blur ρ x.2.1 x.2.2) = (F k x.2.1 - G k x.2.1) +
      (G k x.2.1 - G k (blur ρ x.2.1 x.2.2)) -
        (F k (blur ρ x.2.1 x.2.2) - G k (blur ρ x.2.1 x.2.2)) := by abel
  have h3 : ‖F k x.2.1 - F k (blur ρ x.2.1 x.2.2)‖ ≤ ‖F k x.2.1 - G k x.2.1‖ +
      ‖G k x.2.1 - G k (blur ρ x.2.1 x.2.2)‖ +
        ‖F k (blur ρ x.2.1 x.2.2) - G k (blur ρ x.2.1 x.2.2)‖ := by
    rw [e]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have := mul_pos hε (hs k)
  linarith

/-- A stable map of some of the columns is stable. -/
lemma calm_columns {d₀ p q : ℕ → ℕ} {e : ∀ k, Fin (d₀ k) → Fin (d k)}
    (he : ∀ k, Function.Injective (e k)) {F : ∀ k, Mat (n k) (d₀ k) → Mat (p k) (q k)} {s : ℕ → ℝ}
    (hF : Calm F s) : Calm (fun k (X : Mat (n k) (d k)) => F k (X.submatrix id (e k))) s := by
  intro ε hε θ hθ
  filter_upwards [hF ε hε θ hθ] with ρ hρ
  filter_upwards [hρ] with k hk
  have h1 : MeasurePreserving (fun X : Mat (n k) (d k) => X.submatrix id (e k))
      (gmat (Fin (n k)) (Fin (d k))) (gmat (Fin (n k)) (Fin (d₀ k))) :=
    ⟨measurable_matrix fun i a => measurable_entry measurable_id _ _, gmat_sel (he k)⟩
  have h2 : MeasurePreserving (fun x : Unit × Mat (n k) (d k) × Mat (n k) (d k) =>
      (x.1, x.2.1.submatrix id (e k), x.2.2.submatrix id (e k)))
      (trial (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) n d k)
      (trial (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) n d₀ k) :=
    (MeasurePreserving.id _).prod (h1.prod h1)
  exact (preserved_le h2 _).trans hk

end tools

/-- When the conditions of Lemma 4 hold, the residual falls by a fixed factor in each step. -/
lemma Prepares.settle {n d r : ℕ} {X : Mat n d} {a η δ L c N s γ : ℝ} (h : Prepares X r a η δ L c N s)
    (hn : 0 < n) (ha : 0 < a) (hc : 0 < c) (hcL : c ≤ L) (hγ : 0 < γ)
    (hγ1 : γ * (2 * L + 4 * L ^ 2) ≤ 1) (hs1 : s ≤ 1) (hsc : c / 4 + s ≤ c / 2) {Y : Mat n r}
    {Q : Mat d r} (hQ : Frame Q) (hY : Admits η (c / 4) δ X Y Q) (k : ℕ) :
    ‖resid a (X * correct X Y a γ Q k - Y)‖ ≤ (1 - γ * c ^ 2 / 8) ^ k * (δ * √n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hin : 0 < (√(n : ℝ))⁻¹ := inv_pos.2 hsn
  have hL : 0 < L := hc.trans_le hcL
  have hr := h.2 Y Q hQ hY.1 hY.2
  have h3 := (patch_all h.1 hc hcL (τ := a / √n) (by positivity) hγ hγ1 hQ hr.small
    (by positivity) hs1 hr.count hsc hr.start k).2.2
  have hscale : ∀ R : Mat d r, (√n)⁻¹ • X * R - (√n)⁻¹ • Y = (√n)⁻¹ • (X * R - Y) := by
    intro R; rw [Matrix.smul_mul, smul_sub]
  have hnorm : ∀ M : Mat n r, ‖(√(n : ℝ))⁻¹ • M‖ = ‖M‖ / √n := by
    intro M
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, div_eq_inv_mul]
  have hq : 0 ≤ 1 - γ * c ^ 2 / 8 := by
    have h6 : γ * c ^ 2 ≤ γ * L ^ 2 := by gcongr
    have h7 : 0 ≤ γ * L := by positivity
    linarith
  change ‖resid (a / √n) ((√n)⁻¹ • X * correct X Y a γ Q k - (√n)⁻¹ • Y)‖ ≤ _ at h3
  rw [hscale, hscale, div_eq_inv_mul, resid_scale hin, hnorm, hnorm, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hsn] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left hY.2 (pow_nonneg hq k))

/-- Targets for arrays that are typical for the law `ν'` and the uniform entries `U`: they are close
to the array, change little with it and satisfy `good`. -/
structure Aims {n : ℕ → ℕ} {r : ℕ} (U : ∀ k, Fin (n k) → unitInterval)
    (good : ∀ k, Mat (n k) r → Prop) (ν' : Measure (Fin r → ℝ)) (δ : ℝ)
    (T : ∀ k, Mat (n k) r → Mat (n k) r) : Prop where
  meas : ∀ k, Measurable (T k)
  good : ∀ k M, good k (T k M)
  close : ∃ θ > 0, ∀ᶠ k in atTop, ∀ M, Typical (U k) ν' θ M → ‖M - T k M‖ ≤ δ * √(n k)
  even : ∀ η > 0, ∃ θ > 0, ∀ᶠ k in atTop, ∀ M M', Typical (U k) ν' θ M → Typical (U k) ν' θ M' →
    ‖M - M'‖ ≤ θ * √(n k) → ‖T k M - T k M'‖ ≤ η * √(n k)

/-- With slightly fewer columns than at the ratio `u`, a constant number of rounds brings the rows
within `t₀` of targets with the property `good`, up to a mean square error as small as desired. The
frames and the targets are stable. -/
def Starts (n : ℕ → ℕ) (r : ℕ) (u : ℝ) (good : ∀ k, Mat (n k) r → Prop) : Prop :=
  ∀ t₀ > 0, ∃ M u₀ : ℝ, 1 ≤ M ∧ 0 < u₀ ∧ u₀ < u ∧ ∀ d : ℕ → ℕ, Growing n d u₀ → (∀ k, r ≤ d k) →
    ∀ δ > 0, ∃ (m : ℕ) (F : ∀ k, Mat (n k) (d k) → State (n k) (d k) r), (∀ k, Learn r m (F k)) ∧
      (∀ k X, Frame (F k X).1 ∧ (F k X).2.1 = X * (F k X).1) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Begun t₀ δ M (good k) (F k X)})
        atTop (𝓝 0) ∧
      (Calm (fun k X => (F k X).1) fun _ => 1) ∧ Calm (fun k X => (F k X).2.2) fun k => √(n k)

/-- **A stable starting point.** -/
theorem starts_aims {n : ℕ → ℕ} {r : ℕ} {u : ℝ} (hu : 0 < u) {ν : Measure (Fin r → ℝ)}
    (hν : ν ∈ region r u) {good : ∀ k, Mat (n k) r → Prop}
    (hT : ∀ δ > 0, ∃ ε > 0, ∀ ν' : Measure (Fin r → ℝ), IsProbabilityMeasure ν' →
      ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν' ≠ ∞ → W2 ν' ν < ENNReal.ofReal ε →
        ∀ U, ∃ T, Aims U good ν' δ T) : Starts n r u good := by
  intro t₀ ht₀
  obtain ⟨L, c, κ, hc, hcL, hκ, hready⟩ := correction_ready hu
  have hL : 0 < L := hc.trans_le hcL
  obtain ⟨η, hη, ε₀, hε₀, hen⟩ := energy_small (region_moment hν) (show 0 < c / 4 by positivity)
  obtain ⟨δ₁, γ, K, s, N, hδ₁, hγ, -, hγ1, hs1, hsc, hev⟩ := hready t₀ η ht₀ hη
  obtain ⟨ε₁, hε₁, hT⟩ := hT (min δ₁ ε₀) (lt_min hδ₁ hε₀)
  set ε₂ := min ε₀ ε₁ with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε₀ hε₁
  obtain ⟨u₀, hv, hu₀, hu₁, ν₀, hν₀, hνν⟩ := region_shrink hu hν (show 0 < ε₂ / 3 by positivity)
    (show 3 / 4 * u < u by linarith)
  refine ⟨2 * (L + 1 + t₀), u₀, by linarith, hu₀, hu₁, fun d hg hr δ₀ hδ₀ => ?_⟩
  set δ := min δ₀ 1 with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ one_pos
  set q := 1 - γ * c ^ 2 / 8 with hq
  have hγc : 0 < γ * c ^ 2 := by positivity
  have hq0 : 0 ≤ q := by
    have h6 : γ * c ^ 2 ≤ γ * L ^ 2 := by gcongr
    have h7 : 0 ≤ γ * L := by positivity
    linarith
  have hq1 : q < 1 := by linarith
  obtain ⟨j, hj⟩ : ∃ j : ℕ, q ^ j * δ₁ ≤ δ := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hδ0 hδ₁) hq1
    exact ⟨j, ((lt_div_iff₀ hδ₁).1 hj).le⟩
  obtain ⟨ν', m, P, hν'p, hν'ν, hPcalm, hP⟩ := products_calm hg hu₀ hr hν₀
    (show 0 < ε₂ / 3 by positivity)
  have hν₀p : IsProbabilityMeasure ν₀ := hν₀.1
  have add2 : ∀ {a b : ℝ≥0∞} {x y : ℝ}, 0 < x → 0 < y → a < ENNReal.ofReal x →
      b < ENNReal.ofReal y → a + b < ENNReal.ofReal (x + y) := fun hx hy h1 h2 => by
    rw [ENNReal.ofReal_add hx.le hy.le]; exact ENNReal.add_lt_add h1 h2
  have hthird : 0 < ε₂ / 3 := by positivity
  have hdist : W2 ν' ν < ENNReal.ofReal (ε₂ / 3 + ε₂ / 3) :=
    (W2_triangle _ ν₀ _).trans_lt (add2 hthird hthird hν'ν hνν)
  let Q : ∀ k, Mat (n k) (d k) → Mat (d k) r := fun k X => (P k).output m () X
  have hQ : ∀ k X, Frame (Q k X) := fun k X => (P k).orth ((), (P k).replies () X m)
  have hnn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 (growing_points hg hu₀)
  have hmom := limit_moment hg.pos (M := fun k X => X * Q k X) hP
  obtain ⟨U, hU⟩ := fixed_typical hg.pos hnn hmom (M := fun k X => X * Q k X) (fun k =>
    measurable_mmul measurable_id ((P k).measurable_output m measurable_const measurable_id)) hP
  obtain ⟨T, hTa⟩ := hT ν' hν'p hmom (hdist.trans_le (ENNReal.ofReal_le_ofReal (by
    have := min_le_right ε₀ ε₁; linarith))) U
  obtain ⟨θ₀, hθ₀, hclose⟩ := hTa.close
  -- the targets and the corrected frame
  let Y : ∀ k, Mat (n k) (d k) → Mat (n k) r := fun k X => T k (X * Q k X)
  let R : ∀ k, Mat (n k) (d k) → Mat (d k) r := fun k X => correct X (Y k X) t₀ γ (Q k X) j
  have hrows := calm_rows hu₀ hg hQ hPcalm
  -- the targets are stable
  have hYcalm : Calm Y fun k => √(n k) := by
    have hsn : ∀ k, 0 < √(n k : ℝ) := fun k => Real.sqrt_pos.2 (by exact_mod_cast hg.pos k)
    refine calm_through hg hu₀ hrows hrows hsn fun e he => ?_
    obtain ⟨θ, hθ, hθe⟩ := hTa.even e he
    refine ⟨θ, hθ, fun k => {X | Typical (U k) ν' θ (X * Q k X)}, hU θ hθ, ?_⟩
    filter_upwards [hθe] with k hk X hX X' hX' _ h1 _
    exact hk _ _ hX hX' h1
  -- the event for Lemma 4
  obtain ⟨hdim, hnlarge⟩ := growing_ratio (u := u) hu₀ (by nlinarith) (by nlinarith) hg
  have hprep : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ¬ Prepares X r t₀ η δ₁ L c N s}) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => 2 * Real.exp (-(κ * n k))) atTop (𝓝 (2 * 0)) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (hnlarge.const_mul_atTop hκ))).const_mul 2
    have hsmall : Tendsto (fun k => ENNReal.ofReal (2 * Real.exp (-(κ * n k)))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hdim] with k hk
    refine (measure_mono fun X hX => ?_).trans (hev (n k) (d k) (hg.pos k) hk.1 hk.2)
    exact fun hno => hX (hno r).2
  have hθ₁ : 0 < min θ₀ (ε₂ / 3) := lt_min hθ₀ hthird
  have hadmit : ∀ᶠ k in atTop, ∀ X, Typical (U k) ν' (min θ₀ (ε₂ / 3)) (X * Q k X) →
      Admits η (c / 4) δ₁ X (Y k X) (Q k X) := by
    filter_upwards [hclose] with k hk X hX
    have h2 := hk _ (hX.mono (min_le_left _ _))
    have h3 : W2 (rowLaw (X * Q k X)) ν < ENNReal.ofReal ε₀ := by
      refine ((W2_triangle _ ν' _).trans_lt (add2 hthird (by positivity)
        (hX.mono (min_le_right _ _)).1 hdist)).trans_le
        (ENNReal.ofReal_le_ofReal ?_)
      have := min_le_left ε₀ ε₁; linarith
    exact ⟨hen (n k) (hg.pos k) (X * Q k X) (Y k X) h3 (h2.trans (by gcongr; exact min_le_right _ _)),
      h2.trans (by gcongr; exact min_le_left _ _)⟩
  have hbad : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ¬ Admits η (c / 4) δ₁ X (Y k X) (Q k X)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hU _ hθ₁)
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hadmit] with k hk
    refine measure_mono fun X hX => ?_
    by_contra hno
    exact hX (hk X (not_not.1 hno))
  have hRcalm : Calm R fun _ => 1 := by
    refine correct_steady (Ω := fun _ => Unit) (N := N) ht₀ hc hcL hγ hγ1 hs1 hsc hg.pos hprep
      (fun k _ X => hQ k X) ?_ hPcalm hYcalm fun _ => j
    refine hbad.congr fun k => (dirac_prod _).symm
  refine ⟨m + 1 + j + 1, fun k X => (R k X, X * R k X, Y k X), fun k => ?_,
    fun k X => ⟨correct_frame _ _ _ _ (hQ k X) j, rfl⟩, ?_, hRcalm, hYcalm⟩
  · have h1 := (learn_output (P k) m).look le_rfl (φ := fun a => a) measurable_id
    have h2 := h1.map (φ := fun p : Mat (d k) r × Mat (n k) r => (p.1, T k p.2))
      (measurable_fst.prodMk ((hTa.meas k).comp measurable_snd))
    have h3 := (learn_correct le_rfl (Q := Q k) (Y := Y k) h2 t₀ γ j).look
      le_rfl (φ := fun p : Mat (d k) r × Mat (n k) r => p.1) measurable_fst
    exact h3.map (φ := fun p : (Mat (d k) r × Mat (n k) r) × Mat (n k) r =>
        ((p.1.1, p.2, p.1.2) : State (n k) (d k) r))
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  · have hsum := hprep.add hbad
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) fun k => (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
    obtain ⟨g1, g2⟩ := hno
    have h8 : ‖resid t₀ (X * R k X - Y k X)‖ ≤ δ * √(n k) := by
      refine (g1.settle (hg.pos k) ht₀ hc hcL hγ hγ1 hs1 hsc (hQ k X) g2 j).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg _)
    have h9 := begun_of (hg.pos k) hL g1.1 (correct_frame X (Y k X) t₀ γ (hQ k X) j) ht₀
      hδ0.le h8 (good := good k) (hTa.good k _) (M := 2 * (L + 1 + t₀))
      (by linarith [min_le_right δ₀ 1])
    exact hX ⟨h9.1, h9.2.weaken hδ0.le (min_le_left _ _)⟩

end Band
