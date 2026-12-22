import Learn
import Phase

/-! The corrections as a procedure. One correction costs one round. After a block of columns has been
read by one forward request, corrections on it cost nothing. -/

noncomputable section
open MeasureTheory Matrix
namespace Band
open Access Access.Exposure

variable {n d r w : ℕ} {m : ℕ → ℕ}

lemma measurable_new {q : ℕ} (e : Fin r → Fin (q + 1) → Fin d) (θ s : ℝ) :
    Measurable fun a : State n d r × Mat d r => piece e s (wish θ s a.1) a.2 :=
  measurable_part e s ((measurable_wish θ s).comp measurable_fst) measurable_snd

/-- The state after a correction, from the state before it, the new entries and their products. -/
def join (s : ℝ) (x : State n d r) (P : Mat d r) (B : Mat n r) : State n d r :=
  (√(1 - s ^ 2) • x.1 + P, √(1 - s ^ 2) • x.2.1 + B, x.2.2)

lemma measurable_join {α : Type*} [MeasurableSpace α] (s : ℝ) {x : α → State n d r}
    {P : α → Mat d r} {B : α → Mat n r} (hx : Measurable x) (hP : Measurable P)
    (hB : Measurable B) : Measurable fun a => join s (x a) (P a) (B a) := by
  have h1 : Measurable fun a => √(1 - s ^ 2) • (x a).1 := measurable_smulm (measurable_fst.comp hx) _
  have h2 : Measurable fun a => √(1 - s ^ 2) • (x a).2.1 :=
    measurable_smulm (measurable_fst.comp (measurable_snd.comp hx)) _
  have h3 : Measurable fun a => (x a).2.2 := measurable_snd.comp (measurable_snd.comp hx)
  exact (measurable_madd h1 hP).prodMk ((measurable_madd h2 hB).prodMk h3)

/-- The state after `j` corrections, and the transpose product with its residual, are known after
`j + 1` more rounds. -/
theorem learn_chain (hr : r ≤ w) {m₀ : ℕ} {F : Mat n d → State n d r} (hF : Learn w m₀ F)
    (e : ∀ j, Fin r → Fin (m j + 1) → Fin d) (θ s : ℕ → ℝ) (j : ℕ) :
    Learn w (m₀ + 1 + j) fun X : Mat n d =>
      (chain F e θ s j X, Xᵀ * wish (θ j) (s j) (chain F e θ s j X)) := by
  induction j with
  | zero =>
    have h2 := hF.round hr (φ := fun a => a.1) measurable_fst
      (ψ := fun a => wish (θ 0) (s 0) a.1) ((measurable_wish _ _).comp measurable_fst)
    exact h2.map (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  | succ j ih =>
    have h1 : Measurable fun a : (State n d r × Mat d r) × Mat n r =>
        join (s j) a.1.1 (piece (e j) (s j) (wish (θ j) (s j) a.1.1) a.1.2) a.2 :=
      measurable_join (s j) (measurable_fst.comp measurable_fst)
        ((measurable_new (e j) (θ j) (s j)).comp measurable_fst) measurable_snd
    have h2 := ih.round hr
      (φ := fun a : State n d r × Mat d r => piece (e j) (s j) (wish (θ j) (s j) a.1) a.2)
      (measurable_new (e j) (θ j) (s j))
      (ψ := fun a => wish (θ (j + 1)) (s (j + 1))
        (join (s j) a.1.1 (piece (e j) (s j) (wish (θ j) (s j) a.1.1) a.1.2) a.2))
      ((measurable_wish _ _).comp h1)
    have h4 : Measurable fun a : (State n d r × Mat d r) × Mat n r × Mat d r => (a.1, a.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h3 : Measurable fun a : (State n d r × Mat d r) × Mat n r × Mat d r =>
        (join (s j) a.1.1 (piece (e j) (s j) (wish (θ j) (s j) a.1.1) a.1.2) a.2.1, a.2.2) :=
      (h1.comp h4).prodMk (measurable_snd.comp measurable_snd)
    exact h2.map h3

/-- Corrections of a known state on known columns. -/
def redo (e : ∀ j, Fin r → Fin (m j + 1) → Fin d) (θ s : ℕ → ℝ) :
    ℕ → State n d r × Mat n d → State n d r
  | 0 => fun a => a.1
  | j + 1 => fun a => next (e j) (θ j) (s j) (redo e θ s j a) a.2

lemma measurable_redo (e : ∀ j, Fin r → Fin (m j + 1) → Fin d) (θ s : ℕ → ℝ) (j : ℕ) :
    Measurable (redo (n := n) e θ s j) := by
  induction j with
  | zero => exact measurable_fst
  | succ j ih => exact (measurable_next (e j) (θ j) (s j)).comp (ih.prodMk measurable_snd)

lemma chain_redo (F : Mat n d → State n d r) (e : ∀ j, Fin r → Fin (m j + 1) → Fin d)
    (θ s : ℕ → ℝ) {q : ℕ} (c : Fin q → Fin d) (hc : Function.Injective c) {J : ℕ}
    (h : ∀ j < J, ∀ k l, e j k l ∈ Set.range c) (X : Mat n d) {j : ℕ} (hj : j ≤ J) :
    chain F e θ s j X = redo e θ s j (F X, X * sel c * (sel c)ᵀ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change next (e j) (θ j) (s j) (chain F e θ s j X) X =
      next (e j) (θ j) (s j) (redo e θ s j (F X, X * sel c * (sel c)ᵀ)) (X * sel c * (sel c)ᵀ)
    rw [← ih (by omega)]
    refine next_congr _ _ _ _ fun i k l => ?_
    obtain ⟨a, ha⟩ := h j (by omega) k l
    rw [← ha, mul_sel, Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [sel]
    · intro b _ hb
      have : c b ≠ c a := fun h => hb (hc h)
      simp [sel, this]
    · simp

/-- Corrections on columns read by one forward request. -/
theorem learn_redo {q : ℕ} (hq : q ≤ w) {m₀ : ℕ} {F : Mat n d → State n d r} (hF : Learn w m₀ F)
    (e : ∀ j, Fin r → Fin (m j + 1) → Fin d) (θ s : ℕ → ℝ) (c : Fin q → Fin d)
    (hc : Function.Injective c) {J : ℕ} (h : ∀ j < J, ∀ k l, e j k l ∈ Set.range c) :
    Learn w (m₀ + 1) (chain F e θ s J) := by
  have h1 := hF.look hq (φ := fun _ => sel c) measurable_const
  have h2 : Measurable fun a : State n d r × Mat n q => redo e θ s J (a.1, a.2 * (sel c)ᵀ) :=
    (measurable_redo e θ s J).comp
      (measurable_fst.prodMk (measurable_mmul measurable_snd measurable_const))
  have h3 := h1.map h2
  have h4 : (fun X : Mat n d => redo e θ s J (F X, X * sel c * (sel c)ᵀ)) = chain F e θ s J :=
    funext fun X => (chain_redo F e θ s c hc h X le_rfl).symm
  rw [← h4]
  exact h3

end Band
