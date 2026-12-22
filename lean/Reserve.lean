import LearnChain
import Move

/-! A starting procedure on some columns, followed by corrections on reserved columns. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

variable {n d d₀ r w : ℕ}

lemma Learn.measurable {α : Type*} [MeasurableSpace α] {m : ℕ} {f : Mat n d → α}
    (h : Learn w m f) : Measurable f := by
  obtain ⟨P, g, hg, h1⟩ := h
  have h2 : f = fun X => g (P.replies () X m) := funext h1
  rw [h2]
  exact hg.comp (P.measurable_replies m measurable_const measurable_id)

/-- A state computed from the first columns. -/
def seed (h : d₀ ≤ d) (F : Mat n d₀ → State n d₀ r) (X : Mat n d) : State n d r :=
  (sel (Fin.castLE h) * (F (X.submatrix id (Fin.castLE h))).1,
    (F (X.submatrix id (Fin.castLE h))).2)

/-- The first columns. -/
def firsts (d o : ℕ) : Finset (Fin d) := Finset.univ.filter fun c => (c : ℕ) < o

section seed
variable (h : d₀ ≤ d) {F : Mat n d₀ → State n d₀ r} {m : ℕ}

lemma learn_seed (hF : Learn r m F) (hr : r ≤ w) : Learn w m (seed h F) :=
  (hF.columns hr (Fin.castLE h)).map (φ := fun x : State n d₀ r =>
    ((sel (Fin.castLE h) * x.1, x.2) : State n d r))
    ((measurable_mmul measurable_const measurable_fst).prodMk measurable_snd)

lemma seed_frame (hF : ∀ X, Frame (F X).1 ∧ (F X).2.1 = X * (F X).1) (X : Mat n d) :
    Frame (seed h F X).1 ∧ (seed h F X).2.1 = X * (seed h F X).1 := by
  obtain ⟨h1, h2⟩ := hF (X.submatrix id (Fin.castLE h))
  constructor
  · change (sel (Fin.castLE h) * _)ᵀ * (sel (Fin.castLE h) * _) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (sel (Fin.castLE h))ᵀ,
      sel_gram (Fin.castLE_injective h), Matrix.one_mul]
    exact h1
  · change (F (X.submatrix id (Fin.castLE h))).2.1 = X * (sel (Fin.castLE h) * _)
    rw [← Matrix.mul_assoc, mul_sel]
    exact h2

lemma seed_off (X : Mat n d) (c : Fin d) (hc : c ∉ firsts d d₀) (k : Fin r) :
    (seed h F X).1 c k = 0 := by
  change (sel (Fin.castLE h) * _ : Mat d r) c k = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : Fin.castLE h j ≠ c := by
    rintro rfl
    exact hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩)
  rw [sel, if_neg h1, zero_mul]

lemma seed_dep (X X' : Mat n d) (hX : ∀ i, ∀ c ∈ firsts d d₀, X i c = X' i c) :
    seed h F X = seed h F X' := by
  have h1 : X.submatrix id (Fin.castLE h) = X'.submatrix id (Fin.castLE h) := by
    ext i j
    exact hX i _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩)
  unfold seed
  rw [h1]

end seed

lemma chain_goal {m : ℕ → ℕ} (F : Mat n d → State n d r) (e : ∀ j, Fin r → Fin (m j + 1) → Fin d)
    (θ s : ℕ → ℝ) (j : ℕ) (X : Mat n d) : (chain F e θ s j X).2.2 = (F X).2.2 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

/-- The columns of a phase stay in its part. -/
lemma used_lt (hd : 0 < d) {o D J : ℕ} (hr : 0 < r) (hD : o + D ≤ d)
    (hJ : ∀ j < J, r ≤ halves D j) {S : Finset (Fin d)} (hS : ∀ c ∈ S, (c : ℕ) < o) {j : ℕ}
    (hj : j ≤ J) : ∀ c ∈ used S (fun j => locate hd o D r j) j, (c : ℕ) < o + D := by
  induction j with
  | zero => intro c hc; have := hS c hc; omega
  | succ j ih =>
    intro c hc
    rcases Finset.mem_union.1 hc with h | h
    · exact ih (by omega) c h
    · obtain ⟨⟨k, l⟩, -, rfl⟩ := Finset.mem_image.1 h
      rw [locate_val hd hr (hJ j (by omega)) hD]
      have h1 := pair_lt k l
      have h2 := slot_mul hr (hJ j (by omega))
      have h3 := halves_le D j
      change o + halves D j + ((k : ℕ) * (slot D r j + 1) + l) < o + D
      omega

/-- Small mean square errors give small errors in all rows. -/
lemma near_rows {t ε M η : ℝ} {x : State n d r} (hx : Near t ε M x) (ht : 0 ≤ t)
    (hη : 0 ≤ η) (hε : n * ε ^ 2 ≤ η ^ 2) (i : Fin n) (k : Fin r) :
    |x.2.1 i k - x.2.2 i k| ≤ t + η := by
  have h1 : shrink t (x.2.1 i k - x.2.2 i k) ^ 2 ≤ η ^ 2 :=
    (Finset.single_le_sum (f := fun i => shrink t (x.2.1 i k - x.2.2 i k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ((hx k).1.trans hε)
  have h2 := abs_le_of_sq_le_sq h1 hη
  have h3 : |shrink t (x.2.1 i k - x.2.2 i k)| ≤ η := h2
  rw [← Real.norm_eq_abs, norm_shrink ht, Real.norm_eq_abs] at h3
  linarith [le_max_right 0 (|x.2.1 i k - x.2.2 i k| - t)]

/-- A state whose rows are near their targets, which satisfy `good`. -/
def Begun (t₀ ε M : ℝ) (good : Mat n r → Prop) (x : State n d r) : Prop :=
  good x.2.2 ∧ Near t₀ ε M x

section run
variable (h : d₀ ≤ d) {F : Mat n d₀ → State n d₀ r} {m : ℕ} {good : Mat n r → Prop}

include h in
/-- **One phase after the start.** -/
theorem one_phase (hFl : Learn r m F) (hFr : ∀ X, Frame (F X).1 ∧ (F X).2.1 = X * (F X).1)
    (hd : 0 < d) (hr : 0 < r) (hrw : r ≤ w) {D J k : ℕ} (hD : d₀ + D ≤ d)
    (hJ : 8 * r * 2 ^ J ≤ D) {t₀ τ L M B : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (hτ1 : t₀ + τ ≤ 1)
    (hL : 0 < L) (hM : 1 ≤ M) (hLn : 16 * n * r ≤ L * (ratio * D)) (hB1 : 5 ≤ B)
    (hB2 : 3 * M * L ≤ B) (hB3 : 768 * L ≤ B * τ ^ 2) (hTo : ∀ j < J, B * 8 ^ j ≤ tower (k + j)) :
    ∃ (G : Mat n d → State n d r) (S : Finset (Fin d)), Learn w (m + 1 + J) G ∧
      (∀ X X' : Mat n d, (∀ i, ∀ c ∈ S, X i c = X' i c) → G X = G X') ∧
      (∀ c ∈ S, (c : ℕ) < d₀ + D) ∧
      (∀ X, Frame (G X).1 ∧ (G X).2.1 = X * (G X).1 ∧ ∀ c, c ∉ S → ∀ k, (G X).1 c k = 0) ∧
      gmat (Fin n) (Fin d) {X | ¬ Begun (t₀ + τ) (err (k + J) 0) M good (G X)} ≤
        2 * gmat (Fin n) (Fin d₀) {X | ¬ Begun t₀ (err k 0) M good (F X)} + loss n r D k J τ L ∧
      G = phase (seed h F) hd d₀ D k t₀ τ L J := by
  set F' : Mat n d → State n d r := seed h F with hFdef
  have hF' := learn_seed (w := w) h hFl hrw
  have hJ' : ∀ j < J, r ≤ halves D j := fun j hj => (slot_ge hr hJ hj).1
  have hS : ∀ c ∈ firsts d d₀, (c : ℕ) < d₀ := fun c hc => (Finset.mem_filter.1 hc).2
  have hdis := locate_new hd (o := d₀) (D := D) hr hD hJ' hS
  have hs1 : ∀ j < J, stretch L k j ^ 2 ≤ 1 := fun j hj =>
    (sizes hL hM hτ hB1 hB2 hB3 (hTo j hj)).2.2.1
  refine ⟨phase F' hd d₀ D k t₀ τ L J, used (firsts d d₀) (fun j => locate hd d₀ D r j) J,
    (learn_chain hrw hF' _ _ _ J).map measurable_fst, chain_dep (seed_dep h) J,
    used_lt hd hr hD hJ' hS le_rfl, fun X => chain_frame hdis hs1 (seed_frame h hFr X).1
      (seed_frame h hFr X).2 (seed_off h X) le_rfl, ?_, rfl⟩
  have h1 := phase_prob (F := F') hF'.measurable (seed_dep h) hd hr hS hD hJ (k := k) ht₀ hτ hτ1
    hL hM hLn hB1 hB2 hB3 hTo
  have he : err (k + J) 0 = err k J := by simp [err]
  have hbase : gmat (Fin n) (Fin d) {X | ¬ Begun t₀ (err k 0) M good
      (F (X.submatrix id (Fin.castLE h)))} ≤
      gmat (Fin n) (Fin d₀) {X | ¬ Begun t₀ (err k 0) M good (F X)} := by
    rw [← gmat_sel (n := n) (Fin.castLE_injective h)]
    exact Measure.le_map_apply (measurable_matrix fun i a =>
      measurable_entry measurable_id _ _).aemeasurable _
  have h2 : gmat (Fin n) (Fin d) {X | ¬ Near t₀ (err k 0) M (F' X)} ≤
      gmat (Fin n) (Fin d₀) {X | ¬ Begun t₀ (err k 0) M good (F X)} :=
    (measure_mono (show {X | ¬ Near t₀ (err k 0) M (F' X)} ⊆ {X | ¬ Begun t₀ (err k 0) M good
      (F (X.submatrix id (Fin.castLE h)))} from fun X hX h3 => hX fun c => h3.2 c)).trans hbase
  rw [he]
  refine (measure_mono fun X hX => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h1.trans (add_le_add h2 le_rfl)) hbase).trans (le_of_eq (by rw [two_mul]; abel))))
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  refine hX ⟨?_, hc.1⟩
  change good (chain F' _ _ _ J X).2.2
  rw [chain_goal]
  exact hc.2.1

include h in
/-- **Two phases after the start.** The second phase uses columns read by one request. -/
theorem two_phases (hFl : Learn r m F) (hFr : ∀ X, Frame (F X).1 ∧ (F X).2.1 = X * (F X).1)
    (hd : 0 < d) (hr : 0 < r) (hrw : r ≤ w) {D J k : ℕ} (hD : d₀ + D + w ≤ d)
    (hJ : 8 * r * 2 ^ J ≤ D) {t₀ τ L M B : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (hτ1 : t₀ + τ + τ ≤ 1)
    (hL : 0 < L) (hM : 1 ≤ M) (hLn : 16 * n * r ≤ L * (ratio * D)) (hB1 : 5 ≤ B)
    (hB2 : 3 * M * L ≤ B) (hB3 : 768 * L ≤ B * τ ^ 2) (hTo : ∀ j < J, B * 8 ^ j ≤ tower (k + j))
    {J' : ℕ} (hJ' : 8 * r * 2 ^ J' ≤ w) {L' B' : ℝ} (hL' : 0 < L')
    (hLn' : 16 * n * r ≤ L' * (ratio * w)) (hB1' : 5 ≤ B') (hB2' : 3 * M * L' ≤ B')
    (hB3' : 768 * L' ≤ B' * τ ^ 2) (hTo' : ∀ j < J', B' * 8 ^ j ≤ tower (k + J + j)) :
    ∃ G : Mat n d → State n d r, Learn w (m + 1 + J + 1) G ∧
      (∀ X, Frame (G X).1 ∧ (G X).2.1 = X * (G X).1) ∧
      gmat (Fin n) (Fin d) {X | ¬ Begun (t₀ + τ + τ) (err (k + J) J') M good (G X)} ≤
        4 * gmat (Fin n) (Fin d₀) {X | ¬ Begun t₀ (err k 0) M good (F X)} +
          2 * loss n r D k J τ L + loss n r w (k + J) J' τ L' ∧
      ∀ X, ‖(G X).1 - (phase (seed h F) hd d₀ D k t₀ τ L J X).1‖ ≤ 4 * √r * (√L' / B') := by
  obtain ⟨F', S, hF, hdep, hS, hfr, hp, hphase⟩ := one_phase h (good := good) hFl hFr hd hr hrw
    (by omega) hJ ht₀ hτ (by linarith) hL hM hLn hB1 hB2 hB3 hTo
  have hhalf : ∀ j < J', r ≤ halves w j := fun j hj => (slot_ge hr hJ' hj).1
  have hdis := locate_new hd (o := d₀ + D) (D := w) hr hD hhalf hS
  have hs1 : ∀ j < J', stretch L' (k + J) j ^ 2 ≤ 1 := fun j hj =>
    (sizes hL' hM hτ hB1' hB2' hB3' (hTo' j hj)).2.2.1
  let c : Fin w → Fin d := fun a => ⟨d₀ + D + a, by have := a.2; omega⟩
  have hc : Function.Injective c := fun a b hab => by
    have := congrArg Fin.val hab
    simp only [c] at this
    exact Fin.ext (by omega)
  have hin : ∀ j < J', ∀ (q : Fin r) (l : Fin (slot w r j + 1)),
      locate hd (d₀ + D) w r j q l ∈ Set.range c := by
    intro j hj q l
    have h1 := locate_val hd hr (hhalf j hj) hD q l
    have h2 := pair_lt q l
    have h3 := slot_mul hr (hhalf j hj)
    have h4 := halves_le w j
    exact ⟨⟨halves w j + (q * (slot w r j + 1) + l), by omega⟩, Fin.ext (by
      rw [h1]; simp only [c]; omega)⟩
  refine ⟨phase F' hd (d₀ + D) w (k + J) (t₀ + τ) τ L' J', learn_redo le_rfl hF _ _ _ c hc hin,
    fun X => ?_, ?_, fun X => ?_⟩
  · obtain ⟨f1, f2, f3⟩ := hfr X
    have := chain_frame (θ := fun j => level (t₀ + τ) τ j + rise τ j / 2) hdis hs1 f1 f2 f3 le_rfl
    exact ⟨this.1, this.2.1⟩
  · have h1 := phase_prob (F := F') hF.measurable hdep hd hr hS hD hJ' (k := k + J)
      (add_nonneg ht₀ hτ.le) hτ hτ1 hL' hM hLn' hB1' hB2' hB3' hTo'
    have h2 := (measure_mono (μ := gmat (Fin n) (Fin d))
      (show {X | ¬ Near (t₀ + τ) (err (k + J) 0) M (F' X)} ⊆
        {X | ¬ Begun (t₀ + τ) (err (k + J) 0) M good (F' X)} from
          fun X hX h3 => hX h3.2)).trans hp
    refine (measure_mono fun X hX => ?_).trans ((measure_union_le _ _).trans
      ((add_le_add (h1.trans (add_le_add h2 le_rfl)) hp).trans (le_of_eq ?_)))
    · by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      refine hX ⟨?_, hc.1⟩
      change good (chain F' _ _ _ J' X).2.2
      rw [chain_goal]
      exact hc.2.1
    · have h4 : (4 : ℝ≥0∞) = 2 + 2 := by norm_num
      rw [h4, add_mul, two_mul (loss n r D k J τ L)]
      abel
  · obtain ⟨f1, f2, f3⟩ := hfr X
    have h1 := phase_move (J := J') hd hr hS hD hJ' hτ hL' hM hB1' hB2' hB3' hTo' f1 f2 f3 (j := 0)
      (i := J') (t₀ := t₀ + τ) (by omega)
    rw [zero_add] at h1
    rw [← hphase]
    refine h1.trans (mul_le_of_le_one_right (by positivity) ?_)
    have : (0 : ℝ) < (1 / 2) ^ J' := by positivity
    rw [pow_zero]; linarith

end run

end Band
