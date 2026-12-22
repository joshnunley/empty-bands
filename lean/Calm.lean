import Sway
import FullNear
import Phase

/-! One correction with fresh columns keeps stability in probability. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix Real
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-! ### The event for one correction -/

section fair
variable {n d r m : ℕ}

/-- The requested displacement is bounded, and its transpose products with the fresh columns are
long enough. -/
def Fair (e : Fin r → Fin (m + 1) → Fin d) (s δ : ℝ) (W : Mat n r) (X : Mat n d) : Prop :=
  ∀ k, ∑ i, W i k ^ 2 ≤ 4 * n ∧ ∑ i, W i k ^ 2 ≤ s ^ 2 * (δ * m) ∧
    δ * m * ∑ i, W i k ^ 2 ≤ firstSq fun l => (Xᵀ * W) (e k l) k

/-- For a fixed vector the transpose product is long enough. -/
lemma long_enough {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (v : Fin n → ℝ) :
    gmat (Fin n) (Fin (m + 1)) {Z | firstSq (Zᵀ *ᵥ v) < δ * m * (v ⬝ᵥ v)} ≤
      ENNReal.ofReal (exp (-(m * Exposure.rate δ))) := by
  rcases (dot_nonneg v).eq_or_lt with h | h
  · have : {Z : Mat n (m + 1) | firstSq (Zᵀ *ᵥ v) < δ * m * (v ⬝ᵥ v)} = ∅ := by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, ← h, mul_zero]
      exact firstSq_nonneg _
    rw [this, measure_empty]; exact bot_le
  set b := (√(v ⬝ᵥ v))⁻¹ • v with hb
  have hb1 : b ⬝ᵥ b = 1 := unit_dot h
  have hv : v = √(v ⬝ᵥ v) • b := by
    rw [hb, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]
  have hS : MeasurableSet {w : Fin (m + 1) → ℝ | firstSq w ≤ δ * m} :=
    measurableSet_le measurable_firstSq measurable_const
  refine le_trans ?_ (firstSq_tail h0 h1)
  rw [← left_law (n := n) (d := m + 1) b hb1, Measure.map_apply (by fun_prop) hS]
  refine measure_mono fun Z hZ => ?_
  rw [Set.mem_ofPred_eq, hv, mulVec_smul] at hZ
  have e1 : firstSq (√(v ⬝ᵥ v) • (Zᵀ *ᵥ b)) = (v ⬝ᵥ v) * firstSq (Zᵀ *ᵥ b) := by
    simp only [firstSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum, Real.sq_sqrt h.le]
  rw [e1, ← hv] at hZ
  change firstSq (Zᵀ *ᵥ b) ≤ δ * m
  refine le_of_lt (lt_of_mul_lt_mul_left ?_ h.le)
  linarith

/-- The transpose products are long enough for a displacement computed from other columns. -/
lemma fair_prob {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {W : Mat n d → Mat n r} (hW : Measurable W)
    {S : Finset (Fin d)} (hS : ∀ X X' : Mat n d, (∀ i, ∀ j ∈ S, X i j = X' i j) → W X = W X')
    {e : Fin r → Fin (m + 1) → Fin d} (he : ∀ k, Function.Injective (e k)) (hd : ∀ k l, e k l ∉ S) :
    gmat (Fin n) (Fin d) {X | ¬ ∀ k, δ * m * ∑ i, W X i k ^ 2 ≤
      firstSq fun l => (Xᵀ * W X) (e k l) k} ≤ r * ENNReal.ofReal (exp (-(m * Exposure.rate δ))) := by
  let B : Fin r → Set (Mat n r × Mat n (m + 1)) := fun k =>
    {p | firstSq (p.2ᵀ *ᵥ fun i => p.1 i k) < δ * m * ∑ i, p.1 i k ^ 2}
  have hB : ∀ k, MeasurableSet (B k) := by
    intro k
    have h2 : Measurable fun (p : Mat n r × Mat n (m + 1)) (i : Fin n) => p.1 i k :=
      measurable_pi_iff.2 fun i => measurable_entry measurable_fst i k
    exact measurableSet_lt (measurable_firstSq.comp (measurable_mulv
      (measurable_mtrans measurable_snd) h2)) (measurable_const.mul
        (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_iff.1 h2 i).pow_const 2))
  have h2 : ∀ k, gmat (Fin n) (Fin d) {X | (W X, X.submatrix id (e k)) ∈ B k} ≤
      ENNReal.ofReal (exp (-(m * Exposure.rate δ))) := fun k =>
    fresh_bound hW hS (he k) (hd k) (hB k) fun x => by
      have h3 := long_enough (m := m) h0 h1 fun i => x i k
      rw [dot_sq] at h3
      exact h3
  have h3 : {X | ¬ ∀ k, δ * m * ∑ i, W X i k ^ 2 ≤ firstSq fun l => (Xᵀ * W X) (e k l) k} ⊆
      ⋃ k, {X | (W X, X.submatrix id (e k)) ∈ B k} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hX
    obtain ⟨k, hk⟩ := hX
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  refine (measure_mono h3).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => h2 k).trans (le_of_eq ?_)
  simp

end fair

/-! ### One correction keeps stability -/

section single
variable {n d r m : ℕ}

/-- The change of the frame in one correction, with explicit constants. -/
lemma next_near {e : Fin r → Fin (m + 1) → Fin d}
    (he : ∀ k k' l l', e k l = e k' l' → k = k' ∧ l = l') {θ s δ c L η : ℝ} (hθ : 0 ≤ θ)
    (hs : 0 ≤ s) (hδ : 0 < δ) (hc : 0 < c) (hn : 0 < n) (hm : c * n ≤ m) (hL : 0 ≤ L)
    (hη : 0 ≤ η) {x x' : State n d r} {X X' : Mat n d} (hX : Big (L * √n) X)
    (hXX : Big (η * √n) (X - X')) (hx' : Frame x'.1) (hP : x.2.1 = X * x.1) (hP' : x'.2.1 = X' * x'.1)
    (hQ : ‖x.1 - x'.1‖ ≤ η) (hY : ‖x.2.2 - x'.2.2‖ ≤ η * √n) (hF : Fair e s δ (wish θ s x) X)
    (hF' : Fair e s δ (wish θ s x') X') {B : ℝ}
    (hB : 2 / √(δ * c) * ((L + √r + 1) * η) + (L * ((L + √r + 1) * η) + 2 * √r * η) / (δ * c) ≤ B) :
    ‖(next e θ s x X).1 - (next e θ s x' X').1‖ ≤ η + r * (B + √(2 * s * B)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  have hsq : √(n : ℝ) * √n = n := mul_self_sqrt hn'.le
  have hm' : 0 < (m : ℝ) := (mul_pos hc hn').trans_le hm
  set W := wish θ s x with hW
  set W' := wish θ s x' with hW'
  -- the requested displacements
  have h1 : ‖W - W'‖ ≤ (L + √r + 1) * η * √n := by
    refine (wish_dist hθ x x').trans ?_
    have h2 : ‖x.2.1 - x'.2.1‖ ≤ L * √n * η + η * √n * √r := by
      have e1 : x.2.1 - x'.2.1 = X * (x.1 - x'.1) + (X - X') * x'.1 := by
        rw [hP, hP', Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (hX.mul_le (by positivity) _).trans (by gcongr)
      · rw [← frame_norm hx']; exact hXX.mul_le (by positivity) _
    linarith
  have h2 : ‖W'‖ ≤ 2 * √r * √n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq, Finset.sum_comm]
    refine (Finset.sum_le_sum fun k _ => (hF' k).1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
      sq_sqrt (Nat.cast_nonneg r), sq_sqrt hn'.le]
    ring
  -- the transpose products
  have h3 : ‖Xᵀ * W - X'ᵀ * W'‖ ≤ (L * ((L + √r + 1) * η) + 2 * √r * η) * n := by
    have e1 : Xᵀ * W - X'ᵀ * W' = Xᵀ * (W - W') + (X - X')ᵀ * W' := by
      rw [Matrix.mul_sub, transpose_sub, Matrix.sub_mul]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h4 := (hX.trans_le (by positivity) (W - W')).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h5 := (hXX.trans_le (by positivity) W').trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc _ ≤ L * √n * ((L + √r + 1) * η * √n) + η * √n * (2 * √r * √n) := add_le_add h4 h5
      _ = (L * ((L + √r + 1) * η) + 2 * √r * η) * (√n * √n) := by ring
      _ = _ := by rw [hsq]
  -- every column
  have hD : 0 ≤ (L + √r + 1) * η := by positivity
  have h4 : ∀ k, nm (entry e s W (Xᵀ * W) k - entry e s W' (X'ᵀ * W') k) ≤ B + √(2 * s * B) := by
    intro k
    have ha : ∀ E : Mat n r, ∑ i, E i k ^ 2 = nm (fun i => E i k) ^ 2 := fun E => (nm_sum _).symm
    obtain ⟨-, f2, f3⟩ := hF k
    obtain ⟨-, f2', f3'⟩ := hF' k
    unfold entry
    rw [ha] at f2 f3 ⊢
    rw [ha] at f2' f3' ⊢
    have hκ : √(δ * m) ^ 2 = δ * m := sq_sqrt (by positivity)
    have hκ0 : 0 < √(δ * m) := sqrt_pos.2 (by positivity)
    have key : ∀ {q G : ℝ}, 0 ≤ q → q ≤ s ^ 2 * (δ * m) → δ * m * q ≤ G → q ^ 2 ≤ s ^ 2 * G := by
      intro q G hq g1 g2
      calc q ^ 2 = q * q := sq q
        _ ≤ s ^ 2 * (δ * m) * q := by gcongr
        _ = s ^ 2 * (δ * m * q) := by ring
        _ ≤ _ := by gcongr
    refine full_near hs hκ0 (nm_nonneg _) (nm_nonneg _) (key (sq_nonneg _) f2 f3)
      (key (sq_nonneg _) f2' f3') (by rw [hκ]; exact f3) (by rw [hκ]; exact f3') (le_trans ?_ hB)
    refine add_le_add ?_ ?_
    · have h5 : |nm (fun i => W i k) - nm fun i => W' i k| ≤ (L + √r + 1) * η * √n := by
        refine le_trans ?_ ((col_norm (W - W') k).trans h1)
        have g1 := nm_add_le (fun i => W' i k) fun i => (W - W') i k
        have g2 := nm_sub_le (fun i => W i k) fun i => (W - W') i k
        have e1 : (fun i => W' i k) + (fun i => (W - W') i k) = fun i => W i k := by
          funext i; simp
        have e2 : (fun i => W i k) - (fun i => (W - W') i k) = fun i => W' i k := by
          funext i; simp
        rw [e1] at g1; rw [e2] at g2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h6 : √(δ * c) * √n ≤ √(δ * m) := by
        rw [← sqrt_mul (by positivity)]
        exact sqrt_le_sqrt (by rw [mul_assoc]; gcongr)
      have h7 : 0 < √(δ * c) := sqrt_pos.2 (by positivity)
      calc 2 / √(δ * m) * |nm (fun i => W i k) - nm fun i => W' i k|
          ≤ 2 / (√(δ * c) * √n) * ((L + √r + 1) * η * √n) := by gcongr
        _ = _ := by field_simp
    · have h5 : nm ((fun l => (Xᵀ * W) (e k l) k) - fun l => (X'ᵀ * W') (e k l) k) ≤
          (L * ((L + √r + 1) * η) + 2 * √r * η) * n := by
        refine le_trans ?_ ((col_norm (Xᵀ * W - X'ᵀ * W') k).trans h3)
        refine le_of_sq_le_sq ?_ (nm_nonneg _)
        rw [nm_sum, nm_sum]
        have hinj : Function.Injective (e k) := fun l l' hl => (he _ _ _ _ hl).2
        calc _ = ∑ l, (Xᵀ * W - X'ᵀ * W') (e k l) k ^ 2 := rfl
          _ = ∑ c ∈ Finset.univ.image (e k), (Xᵀ * W - X'ᵀ * W') c k ^ 2 := by
              rw [Finset.sum_image fun a _ b _ h => hinj h]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => sq_nonneg _
      rw [hκ]
      calc _ ≤ (L * ((L + √r + 1) * η) + 2 * √r * η) * n / (δ * (c * n)) := by gcongr
        _ = _ := by field_simp
  have hB0 : 0 ≤ B + √(2 * s * B) := by
    have : 0 ≤ B := le_trans (by positivity) hB
    positivity
  have h5 : ‖piece e s W (Xᵀ * W) - piece e s W' (X'ᵀ * W')‖ ≤ r * (B + √(2 * s * B)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [piece_dist he]
    calc _ ≤ ∑ _k : Fin r, (B + √(2 * s * B)) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (nm_nonneg _) (h4 k) 2
      _ = r * (B + √(2 * s * B)) ^ 2 := by simp
      _ ≤ r ^ 2 * (B + √(2 * s * B)) ^ 2 := by
          have : (r : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero r
          gcongr
      _ = _ := by ring
  have e1 : (next e θ s x X).1 - (next e θ s x' X').1 = √(1 - s ^ 2) • (x.1 - x'.1) +
      (piece e s W (Xᵀ * W) - piece e s W' (X'ᵀ * W')) := by
    simp only [next, ← hW, ← hW', smul_sub]; abel
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ h5)
  rw [norm_smul, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sqrt_le_one.2 (by linarith [sq_nonneg s]))).trans hQ

end single

/-- **One correction keeps stability.** -/
theorem next_calm {n d : ℕ → ℕ} {u : ℝ} (h : Growing n d u) (hu : 0 < u) {r : ℕ} {m : ℕ → ℕ}
    {e : ∀ k, Fin r → Fin (m k + 1) → Fin (d k)} {x : ∀ k, Mat (n k) (d k) → State (n k) (d k) r}
    {θ s δ c : ℝ} (hθ : 0 ≤ θ) (hs : 0 ≤ s) (hδ : 0 < δ) (hc : 0 < c)
    (he : ∀ᶠ k in atTop, ∀ a a' l l', e k a l = e k a' l' → a = a' ∧ l = l')
    (hm : ∀ᶠ k in atTop, c * n k ≤ m k)
    (hx : ∀ᶠ k in atTop, ∀ X, Frame (x k X).1 ∧ (x k X).2.1 = X * (x k X).1)
    (hQ : Calm (fun k X => (x k X).1) fun _ => 1) (hY : Calm (fun k X => (x k X).2.2) fun k => √(n k))
    (hF : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ¬ Fair (e k) s δ (wish θ s (x k X)) X}) atTop (𝓝 0)) :
    Calm (fun k X => (next (e k) θ s (x k X) X).1) fun _ => 1 := by
  obtain ⟨L, hL, hbig⟩ := big_event h hu
  refine calm_through h hu hQ hY (fun _ => one_pos) fun ε hε => ?_
  -- the bound tends to zero with the size of the change
  let b : ℝ → ℝ := fun η => 2 / √(δ * c) * ((L + √r + 1) * η) +
    (L * ((L + √r + 1) * η) + 2 * √r * η) / (δ * c)
  have hlim : Tendsto (fun η => η + r * (b η + √(2 * s * b η))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun η => η + r * (b η + √(2 * s * b η)) := by
      simp only [b]; fun_prop
    have h1 := hcont.tendsto 0
    have h2 : (0 : ℝ) + r * (b 0 + √(2 * s * b 0)) = 0 := by simp [b]
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨η, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have hη : 0 < η := h2
  refine ⟨η, hη, fun k => {X | Big (L * √(n k)) X ∧ Fair (e k) s δ (wish θ s (x k X)) X}, ?_, ?_⟩
  · have h3 := hbig.add hF
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
      fun k => (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
    exact hX hno
  · filter_upwards [he, hm, hx] with k he hm hx X hX X' hX' hXX hq hy
    rw [mul_one] at hq ⊢
    exact (next_near he hθ hs hδ hc (h.pos k) hm hL.le hη.le hX.1 hXX (hx X').1 (hx X).2 (hx X').2 hq
      hy hX.2 hX'.2 le_rfl).trans h1.le

end Band
