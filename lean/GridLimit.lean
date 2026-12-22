import Records

/-! Weak limits of displacements. Along an ultrafilter, displacements of a Brownian motion with
bounded second moments have a limit on every grid: a displacement of the grid with the limiting
joint law of endpoint and displacement, whose errors of prediction are at most the limits. A
displacement on a grid is also a displacement of any Brownian motion. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal unitInterval
namespace Band
open Access (Input inputs before Schedule Rows probe)

section
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (M : Motion P) {m : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ}

/-- Joint law of the endpoint and a displacement. -/
def Motion.joint (D : Ω → ℝ) (hD : M.Admits D) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨P.map fun ω => (M.path 1 ω, D ω), Measure.isProbabilityMeasure_map
    ((M.path_admits.meas).prodMk hD.meas).aemeasurable⟩

lemma walk_last (hS : Schedule (m + 1) S) (hlast : S m = 1) :
    walk (m + 1) =ᵐ[inputs (m + 1) S] walk m := by
  have h1 := incr_sq hS (j := m) (k := m + 1) le_rfl
  have h2 : S (m + 1) = 1 := hS.one
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
  rw [h2, hlast, sub_self] at h1
  have h3 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _)
    (incr_memLp hS m).integrable_sq).1 h1
  filter_upwards [h3] with p hp
  have h4 : incr (m + 1) m p = 0 := by simpa using hp
  rw [walk_split (Nat.le_succ m)]
  simp [h4]

/-- **Limits on a grid.** -/
theorem Motion.grid_limit (hS : Schedule (m + 1) S) (hlast : S m = 1) {α : Type*}
    (l : Ultrafilter α) {D : α → Ω → ℝ} (hD : ∀ i, M.Admits (D i)) {R : ℝ}
    (hR : ∀ i, ∫ ω, D i ω ^ 2 ∂P ≤ R) :
    ∃ Y : Input 1 (m + 1) → ℝ, Measurable[before 1 (m + 1) m] Y ∧
      MemLp Y 2 (inputs (m + 1) S) ∧
      (∃ ρ : ProbabilityMeasure (ℝ × ℝ),
        (ρ : Measure (ℝ × ℝ)) = (inputs (m + 1) S).map (fun p => (walk m p, Y p)) ∧
        Tendsto (fun i => M.joint (D i) (hD i)) l (𝓝 ρ)) ∧
      (∀ r, (∀ᶠ i in l, ∫ ω, D i ω ^ 2 ∂P ≤ r) → ∫ p, Y p ^ 2 ∂(inputs (m + 1) S) ≤ r) ∧
      ∀ j ≤ m, ∃ G : Input 1 (m + 1) → ℝ, Measurable[before 1 (m + 1) j] G ∧
        MemLp G 2 (inputs (m + 1) S) ∧ ∀ r, (∀ᶠ i in l, M.miss (D i) (S j 0 0) ≤ r) →
          ∫ p, (Y p - G p) ^ 2 ∂(inputs (m + 1) S) ≤ r := by
  have hm := fun i => M.record_meas (D := D i) hS
  let κ : α → ProbabilityMeasure (Rows 1 (m + 1)) := fun i =>
    ⟨P.map (M.record (m + 1) S (D i)), Measure.isProbabilityMeasure_map (hm i).aemeasurable⟩
  have hκ2 : ∀ i, MemLp (fun x => x) 2 (κ i : Measure (Rows 1 (m + 1))) := fun i =>
    (memLp_map_measure_iff (g := fun x : Rows 1 (m + 1) => x) (by fun_prop)
      (hm i).aemeasurable).2 (M.record_memLp hS (hD i).sq)
  have hc : Continuous fun x : Rows 1 (m + 1) => ‖x‖ ^ 2 := by fun_prop
  have hi : ∀ i, Integrable (fun x => ‖x‖ ^ 2) (κ i : Measure (Rows 1 (m + 1))) := fun i =>
    (hκ2 i).integrable_norm_pow two_ne_zero
  have hB : ∀ i, ∫ x, ‖x‖ ^ 2 ∂(κ i : Measure (Rows 1 (m + 1))) ≤ (m + 1 : ℕ) * (1 + 4 * R) :=
    fun i => by
      change ∫ x, ‖x‖ ^ 2 ∂(P.map (M.record (m + 1) S (D i))) ≤ _
      rw [integral_map (hm i).aemeasurable hc.aestronglyMeasurable]
      exact M.record_sq hS (hD i).sq (hR i)
  obtain ⟨ρ, hρ⟩ := Access.limit_exists l hi hB
  have hρ2 : MemLp (fun x => x) 2 (ρ : Measure (Rows 1 (m + 1))) := by
    have h := (Access.weak_le hρ (F := fun x => ‖x‖ ^ 2) hc (fun x => sq_nonneg _) hi
      (Eventually.of_forall hB)).1
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 h
  have hcos : ∀ {f : Rows 1 (m + 1) → ℝ}, Continuous f →
      Tendsto (fun k => ∫ x, Real.cos (f x) ∂(κ k : Measure (Rows 1 (m + 1)))) l
        (𝓝 (∫ x, Real.cos (f x) ∂(ρ : Measure (Rows 1 (m + 1))))) := by
    intro f hf
    let F : BoundedContinuousFunction (Rows 1 (m + 1)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.cos (f x))
        (Real.continuous_cos.comp hf) 1 fun x => by simpa using Real.abs_cos_le_one _
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ F
  -- the limit has independent increments
  have hind := fun j : Fin (m + 1) => Access.indep_of_tests (ρ := (ρ : Measure (Rows 1 (m + 1))))
    (hS.mono j j.2) j fun s t v θ _ => by
      have h1 : Continuous fun x : Rows 1 (m + 1) => θ + (probe j s t x + x.1 j ⬝ᵥ v) := by
        unfold dotProduct; fun_prop
      have h2 : Continuous fun x : Rows 1 (m + 1) => θ + probe j s t x := by fun_prop
      refine tendsto_nhds_unique (hcos h1) (((hcos h2).const_mul _).congr fun k => ?_)
      exact (M.record_test (D := D k) hS j s t v θ).symm
  obtain ⟨H, hH, hcut, hlaw⟩ := Access.marks hind
  have hlaw' : (inputs (m + 1) S).map (fun p => (p.2, fun j => H j p)) = ρ := hlaw
  have hΦ : Measurable fun p : Input 1 (m + 1) => ((p.2, fun j => H j p) : Rows 1 (m + 1)) :=
    measurable_snd.prodMk (measurable_pi_iff.2 fun j => hH j)
  have mp : MeasurePreserving (fun p : Input 1 (m + 1) => ((p.2, fun j => H j p) : Rows 1 (m + 1)))
      (inputs (m + 1) S) (ρ : Measure (Rows 1 (m + 1))) := ⟨hΦ, hlaw'⟩
  have hHb : ∀ (j : Fin (m + 1)) (i : ℕ), j.1 ≤ i → Measurable[before 1 (m + 1) i]
      fun p => H j p 0 := by
    intro j i hji
    have h1 : (fun p => H j p 0) = (fun p => H j p 0) ∘
        fun p : Input 1 (m + 1) => ((p.1, Access.cut j p.2) : Input 1 (m + 1)) := by
      funext p; simp only [Function.comp]; rw [hcut]
    rw [h1]
    exact ((measurable_pi_apply 0).comp (hH j)).comp ((Access.measurable_before 1 (m + 1) j).mono
      (Access.before_mono 1 (m + 1) hji) le_rfl)
  have hx : ∀ j : Fin (m + 1), MemLp (fun x : Rows 1 (m + 1) => x.2 j 0) 2
      (ρ : Measure (Rows 1 (m + 1))) := fun j =>
    (memLp_pi_iff.1 ((memLp_pi_iff.1 (memLp_prod_iff.1 hρ2).2) j)) 0
  have hxκ : ∀ i (j : Fin (m + 1)), MemLp (fun x : Rows 1 (m + 1) => x.2 j 0) 2
      (κ i : Measure (Rows 1 (m + 1))) := fun i j =>
    (memLp_pi_iff.1 ((memLp_pi_iff.1 (memLp_prod_iff.1 (hκ2 i)).2) j)) 0
  have hHL : ∀ j, MemLp (fun p => H j p 0) 2 (inputs (m + 1) S) := fun j =>
    (hx j).comp_measurePreserving mp
  have hgm : ∀ i ω, (P[D i | M.past (S m 0 0)]) ω = D i ω := fun i ω => by
    have h1 : S m 0 0 = 1 := by rw [hlast]; simp
    rw [h1, condExp_of_stronglyMeasurable (M.le 1) (hD i).known.stronglyMeasurable
      ((hD i).sq.integrable (by norm_num))]
  have key : ∀ (a : Fin (m + 1) → ℝ) (r : ℝ), (∀ᶠ i in l, ∫ ω,
      (∑ j, a j * (M.record (m + 1) S (D i) ω).2 j 0) ^ 2 ∂P ≤ r) →
      ∫ p, (∑ j, a j * H j p 0) ^ 2 ∂(inputs (m + 1) S) ≤ r := by
    intro a r hr
    have hf : Continuous fun x : Rows 1 (m + 1) => (∑ j, a j * x.2 j 0) ^ 2 := by fun_prop
    have h1 := (Access.weak_le hρ hf (fun x => sq_nonneg _)
      (fun i => (memLp_finsetSum _ fun j _ => (hxκ i j).const_mul (a j)).integrable_sq)
      (R := r) (hr.mono fun i hi => ?_)).2
    · rw [← hlaw', integral_map hΦ.aemeasurable hf.aestronglyMeasurable] at h1
      exact h1
    · refine le_trans (le_of_eq ?_) hi
      change ∫ x, (∑ j, a j * x.2 j 0) ^ 2 ∂(P.map (M.record (m + 1) S (D i))) = _
      rw [integral_map (hm i).aemeasurable hf.aestronglyMeasurable]
  refine ⟨fun p => ∑ j, H j p 0, Finset.measurable_fun_sum _ fun j _ =>
    hHb j m (Nat.lt_succ_iff.1 j.2), memLp_finsetSum _ fun j _ => hHL j, ?_, ?_, ?_⟩
  · -- the joint law
    let F : Rows 1 (m + 1) → ℝ × ℝ := fun x => (Access.incr x 0, Access.disp x 0)
    have hF : Continuous F := by unfold F Access.incr Access.disp; fun_prop
    refine ⟨ρ.map hF.aemeasurable, ?_, ?_⟩
    · change (ρ : Measure (Rows 1 (m + 1))).map F = _
      rw [← hlaw', Measure.map_map hF.measurable hΦ]
      refine Measure.map_congr ?_
      filter_upwards [walk_last hS hlast] with p hp
      simp only [F, Function.comp, Access.incr, Access.disp, Finset.sum_apply]
      refine Prod.ext ?_ rfl
      change _ = walk m p
      rw [← hp, walk, Finset.sum_range]
      change ∑ x, p.2 x 0 = _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos j.2]
    · refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous κ ρ hρ hF).congr fun i => ?_
      refine Subtype.ext ?_
      change (P.map (M.record (m + 1) S (D i))).map F = P.map fun ω => (M.path 1 ω, D i ω)
      rw [Measure.map_map hF.measurable (hm i)]
      congr 1
      funext ω
      simp only [F, Function.comp]
      rw [M.record_incr hS, M.record_disp, hgm]
  · intro r hr
    have h1 := key (fun _ => 1) r (hr.mono fun i hi => le_trans (le_of_eq ?_) hi)
    · simpa only [one_mul] using h1
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have h2 := M.record_disp (S := S) (D := D i) (m := m) ω
      rw [Access.disp, Finset.sum_apply, hgm] at h2
      simp only [one_mul, h2]
  · intro j hj
    refine ⟨fun p => ∑ i : Fin (m + 1), if i.1 ≤ j then H i p 0 else 0,
      Finset.measurable_fun_sum _ fun i _ => ?_, memLp_finsetSum _ fun i _ => ?_, fun r hr => ?_⟩
    · by_cases h : i.1 ≤ j
      · simp only [if_pos h]; exact hHb i j h
      · simp only [if_neg h]; exact measurable_const
    · by_cases h : i.1 ≤ j
      · simp only [if_pos h]; exact hHL i
      · simp only [if_neg h]; exact MemLp.zero
    · have h1 := key (fun i => if j < i.1 then 1 else 0) r
        (hr.mono fun i hi => le_trans (le_of_eq ?_) hi)
      · refine le_trans (le_of_eq ?_) h1
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i.1 ≤ j
        · rw [if_pos h, if_neg (not_lt.2 h)]; ring
        · rw [if_neg h, if_pos (not_le.1 h)]; ring
      · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        have h2 := M.record_later (S := S) (D := D i) hj ω
        rw [hgm] at h2
        simp only [ite_mul, one_mul, zero_mul, h2]

end

end Band
