import Stage

/-! A sequence of corrections on successive blocks of fresh columns, and its failure probability. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal
namespace Band
open Access Access.Exposure

variable {n d r m : ℕ}

/-- Outside the interval of radius `t` around the targets, the rows have a mean square distance of
at most `ε ^ 2` in every column. The targets are bounded in mean square. -/
def Near (t ε M : ℝ) (x : State n d r) : Prop := ∀ k,
  ∑ i, shrink t (x.2.1 i k - x.2.2 i k) ^ 2 ≤ n * ε ^ 2 ∧ ∑ i, x.2.2 i k ^ 2 ≤ n * M ^ 2

lemma measurable_far (t : ℝ) (k : Fin r) :
    Measurable fun x : State n d r => ∑ i, shrink t (x.2.1 i k - x.2.2 i k) ^ 2 :=
  Finset.measurable_fun_sum _ fun i _ => ((measurable_shrink t).comp
    ((measurable_entry (measurable_fst.comp measurable_snd) i k).sub
      (measurable_entry (measurable_snd.comp measurable_snd) i k))).pow_const 2

lemma near_meas (t ε M : ℝ) : MeasurableSet {x : State n d r | Near t ε M x} := by
  have h : {x : State n d r | Near t ε M x} = ⋂ k,
      ({x | ∑ i, shrink t (x.2.1 i k - x.2.2 i k) ^ 2 ≤ n * ε ^ 2} ∩
        {x | ∑ i, x.2.2 i k ^ 2 ≤ n * M ^ 2}) := by
    ext x; simp [Near]
  rw [h]
  refine MeasurableSet.iInter fun k => (measurableSet_le (measurable_far t k) measurable_const).inter
    (measurableSet_le (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_entry (measurable_snd.comp measurable_snd) i k).pow_const 2) measurable_const)

/-- One entry of the requested displacement. -/
lemma wish_entry {t θ s u y : ℝ} (ht : 0 ≤ t) (hθ : t ≤ θ) (hs : s ^ 2 ≤ 1) :
    shrink θ (√(1 - s ^ 2) * u - y) ^ 2 ≤
      2 * shrink t (u - y) ^ 2 + 6 * s ^ 4 * (y ^ 2 + t ^ 2 + shrink t (u - y) ^ 2) := by
  have hθ0 : 0 ≤ θ := ht.trans hθ
  set c := √(1 - s ^ 2) with hc
  have hc1 : c ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg s])
  have hc2 : 1 - s ^ 2 ≤ c := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg s]
  have e1 : |shrink θ (c * u - y)| = max 0 (|c * u - y| - θ) := by
    rw [← Real.norm_eq_abs, norm_shrink hθ0, Real.norm_eq_abs]
  have e2 : |shrink t (u - y)| = max 0 (|u - y| - t) := by
    rw [← Real.norm_eq_abs, norm_shrink ht, Real.norm_eq_abs]
  set p := |shrink t (u - y)| with hp
  have hp0 : 0 ≤ p := abs_nonneg _
  have h1 : |u - y| ≤ p + t := by rw [e2]; linarith [le_max_right 0 (|u - y| - t)]
  have h2 : |u| ≤ |y| + t + p := by
    have := abs_add_le (u - y) y
    rw [sub_add_cancel] at this; linarith
  have h3 : |c * u - y| ≤ |u - y| + s ^ 2 * |u| := by
    have h4 : c * u - y = (u - y) - (1 - c) * u := by ring
    rw [h4]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - c)]
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - c ≤ s ^ 2) (abs_nonneg u)
    linarith
  have h5 : |shrink θ (c * u - y)| ≤ p + s ^ 2 * (|y| + t + p) := by
    rw [e1]
    refine max_le (by positivity) ?_
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
    linarith
  rw [← sq_abs]
  calc |shrink θ (c * u - y)| ^ 2 ≤ (p + s ^ 2 * (|y| + t + p)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h5 2
    _ ≤ 2 * p ^ 2 + 2 * (s ^ 2 * (|y| + t + p)) ^ 2 := by
        nlinarith [sq_nonneg (p - s ^ 2 * (|y| + t + p))]
    _ ≤ 2 * p ^ 2 + 6 * s ^ 4 * (|y| ^ 2 + t ^ 2 + p ^ 2) := by
        have h6 : (|y| + t + p) ^ 2 ≤ 3 * (|y| ^ 2 + t ^ 2 + p ^ 2) := by
          nlinarith [sq_nonneg (|y| - t), sq_nonneg (|y| - p), sq_nonneg (t - p)]
        have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * s ^ 4)
        nlinarith
    _ = _ := by rw [hp, sq_abs, sq_abs]

/-- The requested displacement is about as small as the current error. -/
lemma wish_sum {t θ ε M s : ℝ} {x : State n d r} (hx : Near t ε M x) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hθ : t ≤ θ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M) (hs : s ^ 2 ≤ 1) (h : 3 * M * s ^ 2 ≤ ε)
    (k : Fin r) : ∑ i, wish θ s x i k ^ 2 ≤ 4 * n * ε ^ 2 := by
  have h1 : ∀ i, wish θ s x i k ^ 2 ≤ 2 * shrink t (x.2.1 i k - x.2.2 i k) ^ 2 + 6 * s ^ 4 *
      (x.2.2 i k ^ 2 + t ^ 2 + shrink t (x.2.1 i k - x.2.2 i k) ^ 2) := fun i => by
    rw [wish, neg_sq]; exact wish_entry ht hθ hs
  obtain ⟨h2, h3⟩ := hx k
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∑ i, wish θ s x i k ^ 2 ≤ ∑ i, (2 * shrink t (x.2.1 i k - x.2.2 i k) ^ 2 + 6 * s ^ 4 *
        (x.2.2 i k ^ 2 + t ^ 2 + shrink t (x.2.1 i k - x.2.2 i k) ^ 2)) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = 2 * ∑ i, shrink t (x.2.1 i k - x.2.2 i k) ^ 2 + 6 * s ^ 4 * (∑ i, x.2.2 i k ^ 2 +
        n * t ^ 2 + ∑ i, shrink t (x.2.1 i k - x.2.2 i k) ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 * (n * ε ^ 2) + 6 * s ^ 4 * (n * M ^ 2 + n * M ^ 2 + n * M ^ 2) := by
        have h4 : t ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ht (by linarith) 2
        have h5 : ε ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hε (by linarith) 2
        have h6 : (n : ℝ) * t ^ 2 ≤ n * M ^ 2 := mul_le_mul_of_nonneg_left h4 hn
        have h7 : (n : ℝ) * ε ^ 2 ≤ n * M ^ 2 := mul_le_mul_of_nonneg_left h5 hn
        gcongr
        exact h2.trans h7
    _ = 2 * (n * ε ^ 2) + 2 * n * (3 * M * s ^ 2) ^ 2 := by ring
    _ ≤ 2 * (n * ε ^ 2) + 2 * n * ε ^ 2 := by
        have : (3 * M * s ^ 2) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) h 2
        gcongr
    _ = _ := by ring

/-- A vector is a multiple of a unit vector. -/
lemma direction {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    ∃ b : Fin n → ℝ, b ⬝ᵥ b = 1 ∧ v = √(v ⬝ᵥ v) • b := by
  rcases (dot_nonneg v).eq_or_lt with h | h
  · refine ⟨Pi.single ⟨0, hn⟩ 1, by simp, ?_⟩
    rw [← h, Real.sqrt_zero, zero_smul]
    exact dotProduct_self_eq_zero.1 h.symm
  · refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, unit_dot h, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

/-- For a fixed state, one column fails with small probability over its fresh block. -/
lemma column_prob {t h ε ε' M s δ : ℝ} {x : State n d r} (hx : Near t ε M x) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M) (hs0 : 0 < s)
    (hs : s ^ 2 ≤ 1) (h3 : 3 * M * s ^ 2 ≤ ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hsize : 4 * n * ε ^ 2 ≤ s ^ 2 * (δ * m)) (k : Fin r) :
    gmat (Fin n) (Fin (m + 1)) {Z | n * ε' ^ 2 < ∑ i, shrink (t + h) (√(1 - s ^ 2) * x.2.1 i k +
      (Z *ᵥ full s (∑ i, wish (t + h / 2) s x i k ^ 2) (Zᵀ *ᵥ fun i => wish (t + h / 2) s x i k)) i -
        x.2.2 i k) ^ 2} ≤ cost n m δ s h ε' := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  obtain ⟨b, hb, hv⟩ := direction hn fun i => wish (t + h / 2) s x i k
  set lam := √((fun i => wish (t + h / 2) s x i k) ⬝ᵥ fun i => wish (t + h / 2) s x i k) with hlam
  have h4 : lam ^ 2 = ∑ i, wish (t + h / 2) s x i k ^ 2 := by
    rw [hlam, Real.sq_sqrt (dot_nonneg _), dot_sq]
  have h5 := renew_prob (n := n) (m := m) (a := fun i => √(1 - s ^ 2) * x.2.1 i k - x.2.2 i k)
    (b := b) (θ := t + h / 2) (h := h) (s := s) (ε := ε') (δ := δ) (lam := lam) (by positivity) hh hs0
    hδ hδ1 hb (fun i => congrFun hv i) (by
      rw [h4]
      exact (wish_sum hx ht ht1 (by linarith) hε hε1 hM hs h3 k).trans hsize)
  rw [h4, ← hv] at h5
  refine le_trans (measure_mono fun Z hZ => ?_) h5
  rw [Set.mem_ofPred_eq] at hZ ⊢
  refine lt_of_lt_of_eq hZ (Finset.sum_congr rfl fun i _ => ?_)
  congr 2 <;> ring

lemma measurable_mulv {α : Type*} [MeasurableSpace α] {a b : ℕ} {A : α → Mat a b}
    {v : α → Fin b → ℝ} (hA : Measurable A) (hv : Measurable v) :
    Measurable fun x => A x *ᵥ v x := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold mulVec dotProduct
  exact Finset.measurable_fun_sum _ fun l _ =>
    (measurable_entry hA i l).mul (measurable_pi_iff.1 hv l)

/-- One correction fails with small probability, if its columns have not been used. -/
theorem next_prob {t h ε ε' M s δ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hM : 1 ≤ M) (hs0 : 0 < s) (hs : s ^ 2 ≤ 1) (h3 : 3 * M * s ^ 2 ≤ ε) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hsize : 4 * n * ε ^ 2 ≤ s ^ 2 * (δ * m)) {F : Mat n d → State n d r}
    (hF : Measurable F) {S : Finset (Fin d)}
    (hS : ∀ X X' : Mat n d, (∀ i, ∀ j ∈ S, X i j = X' i j) → F X = F X')
    {e : Fin r → Fin (m + 1) → Fin d} (he : ∀ k, Function.Injective (e k))
    (hd : ∀ k l, e k l ∉ S) :
    gmat (Fin n) (Fin d) {X | Near t ε M (F X) ∧
      ¬ Near (t + h) ε' M (next e (t + h / 2) s (F X) X)} ≤ r * cost n m δ s h ε' := by
  let B : Fin r → Set (State n d r × Mat n (m + 1)) := fun k => {p | Near t ε M p.1 ∧
    n * ε' ^ 2 < ∑ i, shrink (t + h) (√(1 - s ^ 2) * p.1.2.1 i k +
      (p.2 *ᵥ full s (∑ i, wish (t + h / 2) s p.1 i k ^ 2)
        (p.2ᵀ *ᵥ fun i => wish (t + h / 2) s p.1 i k)) i - p.1.2.2 i k) ^ 2}
  have hB : ∀ k, MeasurableSet (B k) := by
    intro k
    have h1 : Measurable fun (p : State n d r × Mat n (m + 1)) (i : Fin n) =>
        wish (t + h / 2) s p.1 i k :=
      measurable_pi_iff.2 fun i => measurable_entry ((measurable_wish _ _).comp measurable_fst) i k
    have h2 : Measurable fun p : State n d r × Mat n (m + 1) =>
        ∑ i, wish (t + h / 2) s p.1 i k ^ 2 :=
      Finset.measurable_fun_sum _ fun i _ => (measurable_pi_iff.1 h1 i).pow_const 2
    have h4 : Measurable fun p : State n d r × Mat n (m + 1) =>
        p.2ᵀ *ᵥ fun i => wish (t + h / 2) s p.1 i k :=
      measurable_mulv (measurable_mtrans measurable_snd) h1
    have h5 := measurable_full s h2 h4
    have h6 : ∀ i, Measurable fun p : State n d r × Mat n (m + 1) =>
        (p.2 *ᵥ full s (∑ i, wish (t + h / 2) s p.1 i k ^ 2)
          (p.2ᵀ *ᵥ fun i => wish (t + h / 2) s p.1 i k)) i := fun i =>
      measurable_pi_iff.1 (measurable_mulv measurable_snd h5) i
    have h7 : Measurable fun p : State n d r × Mat n (m + 1) => p.1.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have h8 : Measurable fun p : State n d r × Mat n (m + 1) => p.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    refine MeasurableSet.inter (measurable_fst (near_meas t ε M))
      (measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun i _ =>
        ((measurable_shrink _).comp ?_).pow_const 2))
    exact (((measurable_entry h7 i k).const_mul _).add (h6 i)).sub (measurable_entry h8 i k)
  have h1 : ∀ k, gmat (Fin n) (Fin d) {X | (F X, X.submatrix id (e k)) ∈ B k} ≤
      cost n m δ s h ε' := by
    intro k
    refine fresh_bound hF hS (he k) (hd k) (hB k) fun x => ?_
    by_cases hx : Near t ε M x
    · refine (measure_mono fun Z hZ => ?_).trans
        (column_prob hx ht ht1 hh hε hε1 hM hs0 hs h3 hδ hδ1 hsize k)
      exact hZ.2
    · have : {Z : Mat n (m + 1) | (x, Z) ∈ B k} = ∅ :=
        Set.eq_empty_of_forall_notMem fun Z hZ => hx hZ.1
      rw [this, measure_empty]; exact bot_le
  have h2 : {X | Near t ε M (F X) ∧ ¬ Near (t + h) ε' M (next e (t + h / 2) s (F X) X)} ⊆
      ⋃ k, {X | (F X, X.submatrix id (e k)) ∈ B k} := by
    rintro X ⟨hX, hn⟩
    by_contra hc
    refine hn fun k => ⟨?_, (hX k).2⟩
    have hk : (F X, X.submatrix id (e k)) ∉ B k := fun h => hc (Set.mem_iUnion.2 ⟨k, h⟩)
    have h4 := not_lt.1 fun h => hk ⟨hX, h⟩
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h4
    rw [next_entry]
    rfl
  refine (measure_mono h2).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  simp

/-! ### All corrections -/

section chain
variable {m : ℕ → ℕ}

/-- The state after `j` corrections. -/
def chain (F : Mat n d → State n d r) (e : ∀ j, Fin r → Fin (m j + 1) → Fin d) (θ s : ℕ → ℝ) :
    ℕ → Mat n d → State n d r
  | 0 => F
  | j + 1 => fun X => next (e j) (θ j) (s j) (chain F e θ s j X) X

/-- Columns used before correction `j`. -/
def used (S : Finset (Fin d)) (e : ∀ j, Fin r → Fin (m j + 1) → Fin d) : ℕ → Finset (Fin d)
  | 0 => S
  | j + 1 => used S e j ∪ Finset.univ.image fun p : Fin r × Fin (m j + 1) => e j p.1 p.2

/-- The first `J` blocks are new and have no column twice. -/
def Separate (S : Finset (Fin d)) (e : ∀ j, Fin r → Fin (m j + 1) → Fin d) (J : ℕ) : Prop :=
  ∀ j < J, (∀ k k' l l', e j k l = e j k' l' → k = k' ∧ l = l') ∧ ∀ k l, e j k l ∉ used S e j

variable {F : Mat n d → State n d r} {e : ∀ j, Fin r → Fin (m j + 1) → Fin d} {θ s : ℕ → ℝ}
  {S : Finset (Fin d)}

lemma chain_meas (hF : Measurable F) (j : ℕ) : Measurable (chain F e θ s j) := by
  induction j with
  | zero => exact hF
  | succ j ih => exact (measurable_next (e j) (θ j) (s j)).comp (ih.prodMk measurable_id)

lemma chain_dep (hS : ∀ X X' : Mat n d, (∀ i, ∀ j ∈ S, X i j = X' i j) → F X = F X') (j : ℕ) :
    ∀ X X' : Mat n d, (∀ i, ∀ c ∈ used S e j, X i c = X' i c) →
      chain F e θ s j X = chain F e θ s j X' := by
  induction j with
  | zero => exact hS
  | succ j ih =>
    intro X X' h
    have h1 := ih X X' fun i c hc => h i c (Finset.mem_union_left _ hc)
    change next _ _ _ (chain F e θ s j X) X = next _ _ _ (chain F e θ s j X') X'
    rw [h1]
    exact next_congr _ _ _ _ fun i k l => h i _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩))

/-- The frame stays exact, its projected rows are known, and it uses no other columns. -/
theorem chain_frame {J : ℕ} (hd : Separate S e J) (hs : ∀ j < J, s j ^ 2 ≤ 1) {X : Mat n d}
    (h1 : Frame (F X).1) (h2 : (F X).2.1 = X * (F X).1)
    (h3 : ∀ c, c ∉ S → ∀ k, (F X).1 c k = 0) {j : ℕ} (hj : j ≤ J) :
    Frame (chain F e θ s j X).1 ∧ (chain F e θ s j X).2.1 = X * (chain F e θ s j X).1 ∧
      ∀ c, c ∉ used S e j → ∀ k, (chain F e θ s j X).1 c k = 0 := by
  induction j with
  | zero => exact ⟨h1, h2, h3⟩
  | succ j ih =>
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    refine ⟨next_frame (hs j hj) X i1 (hd j hj).1 fun k l k' => i3 _ ((hd j hj).2 k l) k',
      next_rows i2, fun c hc k => ?_⟩
    refine next_off X (fun k l h => hc ?_) (i3 c fun h => hc (Finset.mem_union_left _ h)) k
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, h⟩)

/-- **A sequence of corrections.** The failure probabilities add up. -/
theorem chain_prob (hF : Measurable F)
    (hS : ∀ X X' : Mat n d, (∀ i, ∀ j ∈ S, X i j = X' i j) → F X = F X') {J : ℕ}
    (hd : Separate S e J) {t h ε : ℕ → ℝ} {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ) (hδ1 : δ < 1)
    (ht : ∀ j < J, 0 ≤ t j ∧ t j ≤ 1 ∧ t (j + 1) = t j + h j ∧ θ j = t j + h j / 2 ∧ 0 < h j)
    (hε : ∀ j < J, 0 ≤ ε j ∧ ε j ≤ 1 ∧ 0 < s j ∧ s j ^ 2 ≤ 1 ∧ 3 * M * s j ^ 2 ≤ ε j ∧
      4 * n * ε j ^ 2 ≤ s j ^ 2 * (δ * m j)) :
    gmat (Fin n) (Fin d) {X | ¬ Near (t J) (ε J) M (chain F e θ s J X)} ≤
      gmat (Fin n) (Fin d) {X | ¬ Near (t 0) (ε 0) M (F X)} +
        ∑ j ∈ Finset.range J, r * cost n (m j) δ (s j) (h j) (ε (j + 1)) := by
  induction J with
  | zero => simp [chain]
  | succ J ih =>
    have h1 := ih (fun j hj => hd j (by omega)) (fun j hj => ht j (by omega))
      (fun j hj => hε j (by omega))
    obtain ⟨t0, t1, t2, t3, t4⟩ := ht J (by omega)
    obtain ⟨e0, e1, s0, s1, s2, s3⟩ := hε J (by omega)
    have h2 := next_prob (r := r) (ε' := ε (J + 1)) t0 t1 t4 e0 e1 hM s0 s1 s2 hδ hδ1 s3
      (chain_meas (e := e) (θ := θ) (s := s) hF J) (chain_dep hS J)
      (fun k l l' hl => ((hd J (by omega)).1 k k l l' hl).2) (hd J (by omega)).2
    rw [Finset.sum_range_succ, ← add_assoc]
    refine le_trans (le_trans (measure_mono fun X hX => ?_) (measure_union_le _ _)) (add_le_add h1 h2)
    by_cases hc : Near (t J) (ε J) M (chain F e θ s J X)
    · refine Or.inr ⟨hc, ?_⟩
      rw [← t2, ← t3]
      exact hX
    · exact Or.inl hc

end chain

end Band
