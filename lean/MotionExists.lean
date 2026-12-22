import Motion
import Isogauss

/-! Every Brownian motion, together with an independent uniform variable, gives the motion used in
the price formula. Such a motion exists, so the statements about unrestricted search are not empty. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped Topology ENNReal NNReal
namespace Band

local notation "I" => unitInterval

/-- Independence is kept when an independent factor joins one side. -/
lemma indep_extend {A X U V : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace V] {Q : Measure A} {P : Measure X} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] {f : X → U} {g : X → V} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g P) :
    IndepFun (fun ω : A × X => f ω.2) (fun ω : A × X => (ω.1, g ω.2)) (Q.prod P) := by
  have hf' : Measurable fun ω : A × X => f ω.2 := hf.comp measurable_snd
  have hg' : Measurable fun ω : A × X => (ω.1, g ω.2) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  have := Measure.isProbabilityMeasure_map (μ := Q.prod P) hf'.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := Q.prod P) hg'.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := Q.prod P) (hf'.prodMk hg').aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hf'.aemeasurable hg'.aemeasurable]
  refine Measure.ext_prod₃ fun {s t u} hs ht hu => ?_
  rw [Measure.prod_prod, Measure.map_apply (hf'.prodMk hg') (hs.prod (ht.prod hu)),
    Measure.map_apply hf' hs, Measure.map_apply hg' (ht.prod hu)]
  have e1 : (fun ω : A × X => (f ω.2, ω.1, g ω.2)) ⁻¹' (s ×ˢ t ×ˢ u) =
      t ×ˢ (f ⁻¹' s ∩ g ⁻¹' u) := by ext ω; simp; tauto
  have e2 : (fun ω : A × X => f ω.2) ⁻¹' s = univ ×ˢ (f ⁻¹' s) := by ext ω; simp
  have e3 : (fun ω : A × X => (ω.1, g ω.2)) ⁻¹' (t ×ˢ u) = t ×ˢ (g ⁻¹' u) := by ext ω; simp
  rw [e1, e2, e3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    h.measure_inter_preimage_eq_mul _ _ hs hu, measure_univ, one_mul]
  ring

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- The seed and the path up to a time. -/
def history (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : I × Ω) : I × (Iic t.toNNReal → ℝ) :=
  (ω.1, fun s => B s ω.2)

omit [IsProbabilityMeasure P] in
lemma history_meas (hB : ∀ t, Measurable (B t)) (t : ℝ) : Measurable (history B t) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun s => (hB s).comp measurable_snd)

/-- The motion of a Brownian motion and an independent uniform seed. -/
def Motion.ofBrownian (hm : ∀ t, Measurable (B t)) (hB : IsPreBrownianReal B P) :
    Motion ((volume : Measure I).prod P) where
  past := fun t => MeasurableSpace.comap (history B t) inferInstance
  path := fun t ω => B t.toNNReal ω.2 - B 0 ω.2
  seed := Prod.fst
  le := fun t => (history_meas hm t).comap_le
  mono := fun s t hst => by
    let c : I × (Iic t.toNNReal → ℝ) → I × (Iic s.toNNReal → ℝ) := fun z =>
      (z.1, fun r => z.2 ⟨r.1, r.2.trans (Real.toNNReal_mono hst)⟩)
    have hc : Measurable c := measurable_fst.prodMk
      (measurable_pi_iff.2 fun r => (measurable_pi_apply _).comp measurable_snd)
    have e : history B s = c ∘ history B t := rfl
    change MeasurableSpace.comap (history B s) _ ≤ MeasurableSpace.comap (history B t) _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hc.comap_le
  zero := fun ω => by simp
  known := fun t _ => by
    have h1 : Measurable fun z : I × (Iic t.toNNReal → ℝ) =>
        z.2 ⟨t.toNNReal, mem_Iic.2 le_rfl⟩ - z.2 ⟨0, mem_Iic.2 bot_le⟩ := by fun_prop
    have h2 : Measurable[MeasurableSpace.comap (history B t) inferInstance] (history B t) :=
      comap_measurable _
    exact h1.comp h2
  fresh := fun s t hs hst _ => by
    have h1 := hB.indepFun_shift s.toNNReal
    have h2 : IndepFun (fun ω => B t.toNNReal ω - B s.toNNReal ω)
        (fun ω (r : Iic s.toNNReal) => B r ω) P := by
      have h0 : Measurable fun f : ℝ≥0 → ℝ => f (t.toNNReal - s.toNNReal) :=
        measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) _
      have h3 := h1.comp (φ := fun f : ℝ≥0 → ℝ => f (t.toNNReal - s.toNNReal)) (ψ := id)
        h0 measurable_id
      have e : (fun f : ℝ≥0 → ℝ => f (t.toNNReal - s.toNNReal)) ∘
          (fun ω r => B (s.toNNReal + r) ω - B s.toNNReal ω) =
          fun ω => B t.toNNReal ω - B s.toNNReal ω := by
        funext ω
        simp only [Function.comp_apply]
        rw [add_tsub_cancel_of_le (Real.toNNReal_mono hst)]
      rw [e] at h3
      exact h3
    have h4 := indep_extend (Q := (volume : Measure I)) ((hm _).sub (hm _))
      (measurable_pi_iff.2 fun r : Iic s.toNNReal => hm r) h2
    have e : (fun ω : I × Ω => B t.toNNReal ω.2 - B 0 ω.2 - (B s.toNNReal ω.2 - B 0 ω.2)) =
        fun ω => B t.toNNReal ω.2 - B s.toNNReal ω.2 := by funext ω; ring
    rw [e]
    exact h4.symm
  step := fun s t hs hst _ => by
    have e : (fun ω : I × Ω => B t.toNNReal ω.2 - B 0 ω.2 - (B s.toNNReal ω.2 - B 0 ω.2)) =
        (B t.toNNReal - B s.toNNReal) ∘ Prod.snd := by
      funext ω; simp only [Function.comp_apply, Pi.sub_apply]; ring
    rw [e, ← Measure.map_map ((hm _).sub (hm _)) measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, (hB.hasLaw_sub _ _).map_eq]
    congr 1
    ext
    change |(t.toNNReal : ℝ) - (s.toNNReal : ℝ)| = ((t - s).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst),
      Real.coe_toNNReal _ (sub_nonneg.2 hst), abs_of_nonneg (sub_nonneg.2 hst)]
  seed_known := by
    have h : Measurable[MeasurableSpace.comap (history B 0) inferInstance] (history B 0) :=
      comap_measurable _
    have h1 : Measurable fun z : I × (Iic (0 : ℝ).toNNReal → ℝ) => z.1 := measurable_fst
    exact h1.comp h
  seed_law := by rw [Measure.map_fst_prod, measure_univ, one_smul]

end

/-- **A motion exists.** -/
theorem motion_exists : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P), Nonempty (Motion P) := by
  obtain ⟨Ω, m, P, hP, B, hm, hB⟩ := exists_brownian
  exact ⟨I × Ω, inferInstance, (volume : Measure I).prod P, inferInstance,
    ⟨Motion.ofBrownian hm hB⟩⟩

end Band
