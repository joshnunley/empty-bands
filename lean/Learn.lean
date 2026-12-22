import Pursue

/-! Functions of a matrix that can be computed from a number of rounds of products. A step by step
algorithm becomes a procedure in this way. -/

noncomputable section
open MeasureTheory Matrix
namespace Band
open Access Access.Exposure

variable {n d w : ℕ}

/-- The function `f` is a measurable function of the replies in `m` rounds of width `w`, whose
requests are chosen adaptively. -/
def Learn {α : Type*} [MeasurableSpace α] (w m : ℕ) (f : Mat n d → α) : Prop :=
  ∃ (P : Procedure Unit n d w 0) (g : Reply n d w → α), Measurable g ∧
    ∀ X, f X = g (P.replies () X m)

section update

lemma late_zero {Ω : Type*} [MeasurableSpace Ω] {r : ℕ} (P : Procedure Ω n d w r) (ω : Ω)
    (X : Mat n d) (m : ℕ) :
    ∀ j, m ≤ j → (P.replies ω X m).1 j = 0 ∧ (P.replies ω X m).2 j = 0 := by
  induction m with
  | zero => intro j _; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro j hj
    have h := ih j (by omega)
    simp only [Procedure.replies, Procedure.behind, Procedure.ahead]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h

lemma recent_self {Ω : Type*} [MeasurableSpace Ω] {r : ℕ} (P : Procedure Ω n d w r) (ω : Ω)
    (X : Mat n d) (m : ℕ) : recent m (P.replies ω X m) = P.replies ω X m := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases h : j < m
    · simp [recent, h]
    · simp [recent, h, (late_zero P ω X m j (not_lt.1 h)).1]
  · by_cases h : j < m
    · simp [recent, h]
    · simp [recent, h, (late_zero P ω X m j (not_lt.1 h)).2]

lemma recent_left {m : ℕ} (h : Reply n d w) (F : Mat n w) :
    recent m (Function.update h.1 m F, h.2) = recent m h := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i < m
  · simp [recent, hi, Function.update_of_ne (show i ≠ m by omega)]
  · simp [recent, hi]

end update

section learn
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}

lemma Learn.map {f : Mat n d → α} (h : Learn w m f) {φ : α → β} (hφ : Measurable φ) :
    Learn w m fun X => φ (f X) := by
  obtain ⟨P, g, hg, h1⟩ := h
  exact ⟨P, fun x => φ (g x), hφ.comp hg, fun X => congrArg φ (h1 X)⟩

/-- A procedure that asks nothing and returns nothing. -/
def idle (n d w : ℕ) : Procedure Unit n d w 0 where
  forward _ _ := 0
  backward _ _ := 0
  frame _ := 0
  forward_meas _ := measurable_const
  backward_meas _ := measurable_const
  frame_meas := measurable_const
  orth _ := by ext i; exact i.elim0

lemma learn_const (c : α) : Learn w 0 fun _ : Mat n d => c :=
  ⟨idle n d w, fun _ => c, measurable_const, fun _ => rfl⟩

/-- One more round. The requests may depend on what is known. -/
def proceed (P : Procedure Unit n d w 0) (m : ℕ) {g : Reply n d w → α} (hg : Measurable g)
    {φ : α → Mat d w} (hφ : Measurable φ) {ψ : α × Mat n w → Mat n w} (hψ : Measurable ψ) :
    Procedure Unit n d w 0 where
  forward j h := if j < m then P.forward j h else φ (g h.2)
  backward j h := if j < m then P.backward j h else ψ (g (recent m h.2), h.2.1 m)
  frame _ := 0
  forward_meas j := by
    by_cases h : j < m
    · simp only [h, if_true]; exact P.forward_meas j
    · simp only [h, if_false]; exact hφ.comp (hg.comp measurable_snd)
  backward_meas j := by
    by_cases h : j < m
    · simp only [h, if_true]; exact P.backward_meas j
    · simp only [h, if_false]
      exact hψ.comp ((hg.comp ((measurable_recent m).comp measurable_snd)).prodMk
        ((measurable_pi_apply m).comp (measurable_fst.comp measurable_snd)))
  frame_meas := measurable_const
  orth _ := by ext i; exact i.elim0

lemma Learn.step {f : Mat n d → α} (h : Learn w m f) {φ : α → Mat d w} (hφ : Measurable φ)
    {ψ : α × Mat n w → Mat n w} (hψ : Measurable ψ) :
    Learn w (m + 1) fun X => (f X, X * φ (f X), Xᵀ * ψ (f X, X * φ (f X))) := by
  obtain ⟨P, g, hg, h1⟩ := h
  set S := proceed P m hg hφ hψ with hS
  have h2 : ∀ (X : Mat n d) j, j ≤ m → S.replies () X j = P.replies () X j := by
    intro X j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have h3 : j < m := hj
      have e1 : S.forward j = P.forward j := by funext h; simp only [hS, proceed, h3, if_true]
      have e2 : S.backward j = P.backward j := by funext h; simp only [hS, proceed, h3, if_true]
      simp only [Procedure.replies, Procedure.behind, Procedure.ahead, ih h3.le, e1, e2]
  refine ⟨S, fun h => (g (recent m h), h.1 m, h.2 m), ?_, fun X => ?_⟩
  · exact (hg.comp (measurable_recent m)).prodMk
      (((measurable_pi_apply m).comp measurable_fst).prodMk
        ((measurable_pi_apply m).comp measurable_snd))
  · set R := P.replies () X m with hR
    have hge : ¬ m < m := lt_irrefl m
    have e1 : S.forward m ((), R) = φ (f X) := by
      simp only [hS, proceed, hge, if_false]; rw [h1]
    have e2 : S.ahead m () X R = (Function.update R.1 m (X * φ (f X)), R.2) := by
      rw [Procedure.ahead, e1]
    have e3 : S.backward m ((), (Function.update R.1 m (X * φ (f X)), R.2)) =
        ψ (f X, X * φ (f X)) := by
      simp only [hS, proceed, hge, if_false, Function.update_self]
      rw [recent_left, hR, recent_self, ← h1]
    have e4 : S.replies () X (m + 1) = (Function.update R.1 m (X * φ (f X)),
        Function.update R.2 m (Xᵀ * ψ (f X, X * φ (f X)))) := by
      rw [Procedure.replies, h2 X m le_rfl, ← hR, e2, Procedure.behind, e3]
    rw [e4]
    simp only [Function.update_self]
    have e5 : recent m (Function.update R.1 m (X * φ (f X)),
        Function.update R.2 m (Xᵀ * ψ (f X, X * φ (f X)))) = R := by
      have e6 := recent_self P () X m
      rw [← hR] at e6
      conv_rhs => rw [← e6]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      · by_cases hi : i < m
        · simp [recent, hi, Function.update_of_ne (show i ≠ m by omega)]
        · simp [recent, hi]
    rw [e5, h1 X]

lemma Learn.succ {f : Mat n d → α} (h : Learn w m f) : Learn w (m + 1) f :=
  (h.step (φ := fun _ => 0) measurable_const (ψ := fun _ => 0) measurable_const).map measurable_fst

lemma Learn.mono {f : Mat n d → α} (h : Learn w m f) {m' : ℕ} (hm : m ≤ m') : Learn w m' f := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.succ

open Classical in
/-- A frame that can be computed in `m` rounds is returned by a procedure. -/
theorem Learn.procedure {r : ℕ} {f : Mat n d → Mat d r} (h : Learn w m f)
    (hf : ∀ X, Frame (f X)) : ∃ P : Procedure Unit n d w r, ∀ X, P.output m () X = f X := by
  obtain ⟨P, g, hg, h1⟩ := h
  have hm : MeasurableSet {Q : Mat d r | Frame Q} := by
    have h2 : Measurable fun Q : Mat d r => Qᵀ * Q := by fun_prop
    have h3 : {Q : Mat d r | Frame Q} =
        ⋂ i, ⋂ j, (fun Q : Mat d r => (Qᵀ * Q) i j) ⁻¹' {(1 : Matrix (Fin r) (Fin r) ℝ) i j} := by
      ext Q; simp [Frame, gram, ← Matrix.ext_iff]
    rw [h3]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurable_entry h2 i j (measurableSet_singleton _)
  let F : Mat d r → Mat d r := fun Q => if Frame Q then Q else f 0
  have hF : Measurable F := Measurable.ite hm measurable_id measurable_const
  let S : Procedure Unit n d w r :=
    { forward := P.forward, backward := P.backward, frame := fun h => F (g h.2)
      forward_meas := P.forward_meas, backward_meas := P.backward_meas
      frame_meas := hF.comp (hg.comp measurable_snd)
      orth := fun h => by
        by_cases h2 : Frame (g h.2)
        · simp only [F, if_pos h2]; exact h2
        · simp only [F, if_neg h2]; exact hf 0 }
  have h2 : ∀ (X : Mat n d) j, S.replies () X j = P.replies () X j := by
    intro X j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Procedure.replies, Procedure.behind, Procedure.ahead, ih]
      rfl
  refine ⟨S, fun X => ?_⟩
  have h3 : Frame (g (P.replies () X m)) := by rw [← h1]; exact hf X
  change F (g (S.replies () X m)) = _
  rw [h2, h1]
  simp only [F, if_pos h3]

end learn

/-! ### Selected columns -/

/-- The matrix that selects the columns `e 0, e 1, …`. -/
def sel {a b : ℕ} (e : Fin a → Fin b) : Mat b a := fun i j => if e j = i then 1 else 0

lemma mul_sel {a b l : ℕ} (e : Fin a → Fin b) (M : Mat l b) : M * sel e = M.submatrix id e := by
  ext i j
  simp [Matrix.mul_apply, sel]

lemma sel_gram {a b : ℕ} {e : Fin a → Fin b} (he : Function.Injective e) : (sel e)ᵀ * sel e = 1 := by
  ext i j
  rw [mul_sel, submatrix_apply, transpose_apply, sel, one_apply]
  simp [he.eq_iff]

/-- Append zero columns. -/
def pad {l r w : ℕ} (h : r ≤ w) (M : Mat l r) : Mat l w := M * (sel (Fin.castLE h))ᵀ

/-- Forget the last columns. -/
def crop {l r w : ℕ} (h : r ≤ w) (M : Mat l w) : Mat l r := M * sel (Fin.castLE h)

lemma crop_pad {l r w k : ℕ} (h : r ≤ w) (A : Mat k l) (M : Mat l r) :
    crop h (A * pad h M) = A * M := by
  rw [crop, pad, Matrix.mul_assoc, Matrix.mul_assoc,
    sel_gram (Fin.castLE_injective h), Matrix.mul_one]

lemma measurable_pad {l r w : ℕ} (h : r ≤ w) : Measurable (pad h : Mat l r → Mat l w) := by
  unfold pad; exact measurable_mmul measurable_id measurable_const

lemma measurable_crop {l r w : ℕ} (h : r ≤ w) : Measurable (crop h : Mat l w → Mat l r) := by
  unfold crop; exact measurable_mmul measurable_id measurable_const

section learn
variable {α : Type*} [MeasurableSpace α] {m r : ℕ}

/-- One round with narrower requests. -/
lemma Learn.round {f : Mat n d → α} (h : Learn w m f) (hr : r ≤ w) {φ : α → Mat d r}
    (hφ : Measurable φ) {ψ : α × Mat n r → Mat n r} (hψ : Measurable ψ) :
    Learn w (m + 1) fun X => (f X, X * φ (f X), Xᵀ * ψ (f X, X * φ (f X))) := by
  have h1 := h.step (φ := fun a => pad hr (φ a)) ((measurable_pad hr).comp hφ)
    (ψ := fun p => pad hr (ψ (p.1, crop hr p.2)))
    ((measurable_pad hr).comp (hψ.comp (measurable_fst.prodMk
      ((measurable_crop hr).comp measurable_snd))))
  have h2 := h1.map (φ := fun p : α × Mat n w × Mat d w => (p.1, crop hr p.2.1, crop hr p.2.2))
    (measurable_fst.prodMk (((measurable_crop hr).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_crop hr).comp (measurable_snd.comp measurable_snd))))
  simpa only [crop_pad] using h2

/-- One forward request of narrower width. -/
lemma Learn.look {f : Mat n d → α} (h : Learn w m f) (hr : r ≤ w) {φ : α → Mat d r}
    (hφ : Measurable φ) : Learn w (m + 1) fun X => (f X, X * φ (f X)) :=
  (h.round hr hφ (ψ := fun _ => 0) measurable_const).map
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

/-- A procedure for some of the columns. -/
lemma learn_replies {d₀ l : ℕ} (hr : r ≤ w) (P : Procedure Unit n d₀ r l) (e : Fin d₀ → Fin d)
    (m : ℕ) : Learn w m fun X : Mat n d => P.replies () (X.submatrix id e) m := by
  induction m with
  | zero => exact learn_const _
  | succ m ih =>
    have h1 := ih.round hr (φ := fun h => sel e * P.forward m ((), h))
      (measurable_mmul measurable_const ((P.forward_meas m).comp
        (measurable_const.prodMk measurable_id)))
      (ψ := fun p => P.backward m ((), (Function.update p.1.1 m p.2, p.1.2)))
      ((P.backward_meas m).comp (measurable_const.prodMk
        ((Procedure.measurable_update (measurable_fst.comp measurable_fst) measurable_snd m).prodMk
          (measurable_snd.comp measurable_fst))))
    have h2 := h1.map (φ := fun p : Reply n d₀ r × Mat n r × Mat d r =>
      ((Function.update p.1.1 m p.2.1, Function.update p.1.2 m ((sel e)ᵀ * p.2.2)) :
        Reply n d₀ r))
      ((Procedure.measurable_update (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd) m).prodMk
        (Procedure.measurable_update (measurable_snd.comp measurable_fst)
          (measurable_mmul measurable_const (measurable_snd.comp measurable_snd)) m))
    have e1 : ∀ (X : Mat n d) (V : Mat d₀ r), X * (sel e * V) = X.submatrix id e * V := by
      intro X V; rw [← Matrix.mul_assoc, mul_sel]
    have e2 : ∀ (X : Mat n d) (H : Mat n r), (sel e)ᵀ * (Xᵀ * H) = (X.submatrix id e)ᵀ * H := by
      intro X H; rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, mul_sel]
    simp only [e1, e2] at h2
    exact h2

/-- What can be computed for some of the columns can be computed for all of them. -/
lemma Learn.columns {d₀ : ℕ} (hr : r ≤ w) {f : Mat n d₀ → α} (h : Learn r m f)
    (e : Fin d₀ → Fin d) : Learn w m fun X : Mat n d => f (X.submatrix id e) := by
  obtain ⟨P, g, hg, h1⟩ := h
  simp only [h1]
  exact (learn_replies hr P e m).map hg

lemma learn_output (P : Procedure Unit n d r r) (m : ℕ) : Learn r m fun X => P.output m () X :=
  (learn_replies le_rfl P id m).map (P.frame_meas.comp (measurable_const.prodMk measurable_id))

end learn

end Band
