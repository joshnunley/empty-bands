import Excess
import Reveal
import Shrink
import TameEvent
import Columns

/-! One correction with fresh columns, for a single column of the projected array. The new entries
of the direction are computed from one transpose product with the residual. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal
namespace Band
open Access Access.Exposure

variable {n m : ℕ}

/-- Squared length of all but the last entry. -/
def firstSq (g : Fin (m + 1) → ℝ) : ℝ := ∑ l : Fin m, g l.castSucc ^ 2

/-- The factor which makes the fresh contribution equal to the residual, if the length allows. -/
def gain (s q G : ℝ) : ℝ := if q ^ 2 ≤ s ^ 2 * G then q / G else 0

/-- New entries of squared length `s ^ 2`, proportional to `g` apart from the last one. -/
def full (s q : ℝ) (g : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun l => gain s q (firstSq g) * g l.castSucc)
    √(s ^ 2 - gain s q (firstSq g) ^ 2 * firstSq g)

lemma firstSq_nonneg (g : Fin (m + 1) → ℝ) : 0 ≤ firstSq g := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gain_le (s q : ℝ) {G : ℝ} (hG : 0 ≤ G) : gain s q G ^ 2 * G ≤ s ^ 2 := by
  unfold gain
  split_ifs with h
  · rcases hG.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using sq_nonneg s
    · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  · simpa using sq_nonneg s

lemma full_last (s q : ℝ) (g : Fin (m + 1) → ℝ) :
    full s q g (Fin.last m) = √(s ^ 2 - gain s q (firstSq g) ^ 2 * firstSq g) := by
  simp [full]

lemma full_firstSq (s q : ℝ) (g : Fin (m + 1) → ℝ) (l : Fin m) :
    full s q g l.castSucc = gain s q (firstSq g) * g l.castSucc := by simp [full]

lemma full_sq (s q : ℝ) (g : Fin (m + 1) → ℝ) : full s q g ⬝ᵥ full s q g = s ^ 2 := by
  rw [dot_sq, Fin.sum_univ_castSucc]
  simp only [full_last, full_firstSq, mul_pow]
  rw [← Finset.mul_sum, Real.sq_sqrt (sub_nonneg.2 (gain_le s q (firstSq_nonneg g)))]
  change _ * firstSq g + _ = _
  ring

lemma full_last_le {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (g : Fin (m + 1) → ℝ) :
    |full s q g (Fin.last m)| ≤ s := by
  rw [full_last, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨hs, ?_⟩
  have := mul_nonneg (sq_nonneg (gain s q (firstSq g))) (firstSq_nonneg g)
  linarith

lemma measurable_firstSq : Measurable (firstSq : (Fin (m + 1) → ℝ) → ℝ) := by
  unfold firstSq; fun_prop

lemma measurable_full {α : Type*} [MeasurableSpace α] (s : ℝ) {q : α → ℝ}
    {g : α → Fin (m + 1) → ℝ} (hq : Measurable q) (hg : Measurable g) :
    Measurable fun x => full s (q x) (g x) := by
  have h0 : Measurable fun x => firstSq (g x) := measurable_firstSq.comp hg
  have h1 : Measurable fun x => gain s (q x) (firstSq (g x)) := by
    unfold gain
    exact Measurable.ite (measurableSet_le (hq.pow_const 2) (measurable_const.mul h0))
      (hq.div h0) measurable_const
  refine measurable_pi_iff.2 fun l => ?_
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp only [full_last]
    exact (measurable_const.sub ((h1.pow_const 2).mul h0)).sqrt
  · simp only [full_firstSq]
    exact h1.mul (measurable_pi_iff.1 hg _)

/-- The fresh contribution in the direction of the residual. -/
lemma full_dot {s lam : ℝ} {w : Fin (m + 1) → ℝ} (h : lam ^ 2 ≤ s ^ 2 * firstSq w) :
    w ⬝ᵥ full s (lam ^ 2) (lam • w) =
      lam + w (Fin.last m) * full s (lam ^ 2) (lam • w) (Fin.last m) := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  congr 1
  have h1 : firstSq (lam • w) = lam ^ 2 * firstSq w := by
    simp only [firstSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  simp only [full_firstSq, h1, Pi.smul_apply, smul_eq_mul]
  have h2 : ∑ x : Fin m, w x.castSucc * (gain s (lam ^ 2) (lam ^ 2 * firstSq w) *
      (lam * w x.castSucc)) = gain s (lam ^ 2) (lam ^ 2 * firstSq w) * lam * firstSq w := by
    generalize gain s (lam ^ 2) (lam ^ 2 * firstSq w) = q
    rw [firstSq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2]
  rcases eq_or_ne lam 0 with h0 | h0
  · simp [h0]
  · have h3 : 0 < lam ^ 2 := by positivity
    have h4 : 0 < firstSq w := by
      by_contra h5
      have h6 : firstSq w = 0 := le_antisymm (not_lt.1 h5) (firstSq_nonneg w)
      rw [h6, mul_zero] at h; linarith
    rw [gain, if_pos (by nlinarith)]
    field_simp

/-- What remains of a sum whose first part is small, after a larger ball is removed. -/
lemma shrink_sum {θ h x y : ℝ} (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hx : |x| ≤ θ) :
    |shrink (θ + h) (x + y)| ≤ max 0 (|y| - h) := by
  rw [← Real.norm_eq_abs, norm_shrink (by positivity), Real.norm_eq_abs]
  exact max_le_max le_rfl (by linarith [abs_add_le x y])

/-- The deterministic part: small noise leaves a small residual. -/
lemma noise_small {x G b : Fin n → ℝ} {θ h κ ε : ℝ} (hθ : 0 ≤ θ) (hh : 0 < h)
    (hx : ∀ i, |x i| ≤ θ) (hb : b ⬝ᵥ b = 1) (hκ : |κ| ≤ max (h / 4) (√n * ε / 2))
    (hG : ∑ i, (max 0 (|G i| - h / 4)) ^ 2 ≤ n * (ε ^ 2 / 4)) :
    ∑ i, shrink (θ + h / 2) (x i + (G i + b i * κ)) ^ 2 ≤ n * ε ^ 2 := by
  have h1 : ∀ i, |shrink (θ + h / 2) (x i + (G i + b i * κ))| ≤ max 0 (|G i + b i * κ| - h / 2) :=
    fun i => shrink_sum hθ (by positivity) (hx i)
  have hb1 : ∀ i, |b i| ≤ 1 := by
    intro i
    have : b i ^ 2 ≤ 1 := by
      rw [← hb, dot_sq]
      exact Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h2 : ∀ i, |G i + b i * κ| ≤ |G i| + |b i| * |κ| := fun i => by
    rw [← abs_mul]; exact abs_add_le _ _
  rcases le_max_iff.1 hκ with hk | hk
  · have h3 : ∀ i, shrink (θ + h / 2) (x i + (G i + b i * κ)) ^ 2 ≤
        (max 0 (|G i| - h / 4)) ^ 2 := by
      intro i
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((h1 i).trans (max_le_max le_rfl ?_)) 2
      have := mul_le_mul (hb1 i) hk (abs_nonneg _) zero_le_one
      linarith [h2 i]
    refine (Finset.sum_le_sum fun i _ => h3 i).trans (hG.trans ?_)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg ε]
  · have h3 : ∀ i, shrink (θ + h / 2) (x i + (G i + b i * κ)) ^ 2 ≤
        2 * (max 0 (|G i| - h / 4)) ^ 2 + 2 * κ ^ 2 * b i ^ 2 := by
      intro i
      have h4 : |shrink (θ + h / 2) (x i + (G i + b i * κ))| ≤
          max 0 (|G i| - h / 4) + |b i| * |κ| := by
        refine (h1 i).trans (max_le (by positivity) ?_)
        have := le_max_right 0 (|G i| - h / 4)
        linarith [h2 i]
      rw [← sq_abs]
      calc _ ≤ (max 0 (|G i| - h / 4) + |b i| * |κ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
        _ ≤ 2 * (max 0 (|G i| - h / 4)) ^ 2 + 2 * (|b i| * |κ|) ^ 2 := by
            nlinarith [sq_nonneg (max 0 (|G i| - h / 4) - |b i| * |κ|)]
        _ = _ := by rw [mul_pow, sq_abs, sq_abs]; ring
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← dot_sq b, hb]
    have h5 : κ ^ 2 ≤ n * ε ^ 2 / 4 := by
      rw [← sq_abs]
      calc |κ| ^ 2 ≤ (√n * ε / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hk 2
        _ = _ := by rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    linarith

/-- The first entries of a Gaussian vector are not short. -/
lemma firstSq_tail {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    gv (Fin (m + 1)) {w | firstSq w ≤ δ * m} ≤ ENNReal.ofReal (exp (-(m * rate δ))) := by
  have h2 := gv_sel (e := Fin.castSucc (n := m)) (Fin.castSucc_injective m)
  have h3 := chi_lower (ι := Fin m) h0 h1
  rw [Fintype.card_fin] at h3
  have h4 : MeasurableSet {z : Fin m → ℝ | z ⬝ᵥ z ≤ δ * m} :=
    measurableSet_le (by unfold dotProduct; fun_prop) measurable_const
  have h5 : gv (Fin (m + 1)) {w | firstSq w ≤ δ * m} = gv (Fin m) {z | z ⬝ᵥ z ≤ δ * m} := by
    rw [← h2, Measure.map_apply (by fun_prop) h4]
    refine congrArg _ (Set.ext fun w => ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, dot_sq, firstSq]
  rw [h5]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).2 h3

/-- The probability that noise of variance `s ^ 2` in `n` entries has a large excess. -/
def risk (n : ℕ) (s h ε : ℝ) : ℝ≥0∞ :=
  gv (Fin n) {g | n * (ε ^ 2 / 4) < ∑ i, excess s (h / 4) (g i)}

/-- A bound for the failure probability of one correction. -/
def cost (n m : ℕ) (δ s h ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-(m * rate δ))) +
    2 * ENNReal.ofReal (2 * exp (-((max (h / 4) (√n * ε / 2) / (2 * s)) ^ 2 / 2))) + risk n s h ε

/-- The deterministic part of one correction, for a matrix with its component along `b` replaced by
`w`. -/
lemma renew_det {a b : Fin n → ℝ} {θ h s ε δ lam ρ : ℝ} (hθ : 0 ≤ θ) (hh : 0 < h) (hs : 0 < s)
    (hρ : ρ = max (h / 4) (√n * ε / 2)) (hb : b ⬝ᵥ b = 1) (ha : ∀ i, -shrink θ (a i) = lam * b i)
    (hlam : lam ^ 2 ≤ s ^ 2 * (δ * m)) {w : Fin (m + 1) → ℝ} {Z : Mat n (m + 1)}
    {f : Fin (m + 1) → ℝ} (hf : f = full s (lam ^ 2) (lam • w)) {G : Fin n → ℝ} (hG : G = Z *ᵥ f)
    (h1 : δ * m < firstSq w) (h2 : |w (Fin.last m)| ≤ ρ / (2 * s)) (h3 : |G ⬝ᵥ b| ≤ ρ / 2)
    (h4 : ∑ i, (max 0 (|G i| - h / 4)) ^ 2 ≤ n * (ε ^ 2 / 4)) :
    ∑ i, shrink (θ + h / 2) (a i + (Z i - b i • (∑ l, b l • Z l) + b i • w) ⬝ᵥ f) ^ 2 ≤
      n * ε ^ 2 := by
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hgood : lam ^ 2 ≤ s ^ 2 * firstSq w :=
    hlam.trans (mul_le_mul_of_nonneg_left h1.le (sq_nonneg s))
  have hd := full_dot hgood
  rw [← hf] at hd
  have hl : |f (Fin.last m)| ≤ s := by rw [hf]; exact full_last_le hs.le _ _
  have hκ1 : |w (Fin.last m) * f (Fin.last m) - b ⬝ᵥ G| ≤ ρ := by
    have h5 : |w (Fin.last m) * f (Fin.last m)| ≤ ρ / 2 := by
      rw [abs_mul]
      calc _ ≤ ρ / (2 * s) * s := mul_le_mul h2 hl (abs_nonneg _) (by positivity)
        _ = ρ / 2 := by field_simp
    rw [dotProduct_comm] at h3
    calc _ ≤ |w (Fin.last m) * f (Fin.last m)| + |b ⬝ᵥ G| := abs_sub _ _
      _ ≤ ρ := by linarith
  have h5 : (∑ l, b l • Z l) ⬝ᵥ f = b ⬝ᵥ G := by
    rw [sum_dotProduct, hG]
    simp only [smul_dotProduct, smul_eq_mul]
    rfl
  have hentry : ∀ i, (Z i - b i • (∑ l, b l • Z l) + b i • w) ⬝ᵥ f =
      G i + b i * (w (Fin.last m) * f (Fin.last m) - b ⬝ᵥ G) + lam * b i := by
    intro i
    have h7 : Z i ⬝ᵥ f = G i := by rw [hG]; rfl
    rw [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, h5, hd, h7,
      smul_eq_mul, smul_eq_mul]
    ring
  have h6 := noise_small (x := fun i => a i + lam * b i) (G := G) (b := b) (θ := θ) (h := h)
    (κ := w (Fin.last m) * f (Fin.last m) - b ⬝ᵥ G) (ε := ε) hθ hh (fun i => ?_) hb
    (by rw [← hρ]; exact hκ1) h4
  · refine le_trans (le_of_eq ?_) h6
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hentry]
    congr 2
    ring
  · rw [← ha i, ← sub_eq_add_neg, ← Real.norm_eq_abs]
    exact sub_shrink hθ _

/-- A matrix as a function of row and column. -/
abbrev Rows (n k : ℕ) := Fin n → Fin k → ℝ

lemma measurable_shrink (t : ℝ) : Measurable fun x : ℝ => shrink t x := by
  unfold shrink
  exact (measurable_const.max (measurable_const.sub
    (measurable_const.div measurable_norm))).smul measurable_id

/-- The products of all rows with a vector. -/
def act {k : ℕ} (Z : Rows n k) (f : Fin k → ℝ) : Fin n → ℝ := fun i => Z i ⬝ᵥ f

lemma act_smul {k : ℕ} (Z : Rows n k) (c : ℝ) (f : Fin k → ℝ) : act Z (c • f) = c • act Z f := by
  funext i; simp [act]

lemma measurable_act {α : Type*} [MeasurableSpace α] {k : ℕ} {Z : α → Rows n k}
    {f : α → Fin k → ℝ} (hZ : Measurable Z) (hf : Measurable f) :
    Measurable fun x => act (Z x) (f x) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold act dotProduct
  exact Finset.measurable_fun_sum _ fun l _ => (measurable_pi_iff.1 (measurable_pi_iff.1 hZ i) l).mul
      (measurable_pi_iff.1 hf l)

lemma act_law {k : ℕ} (v : Fin k → ℝ) (hv : v ⬝ᵥ v = 1) :
    (gm (Fin n) (Fin k)).map (fun Z => act Z v) = gv (Fin n) := right_law v hv

lemma measurable_dotb (b : Fin n → ℝ) : Measurable fun g : Fin n → ℝ => |g ⬝ᵥ b| := by
  unfold dotProduct; fun_prop

/-- Independent rows leave a bounded failure probability for every value of the first part. -/
lemma noise_prob {b : Fin n → ℝ} {h s ε t : ℝ} (hs : 0 < s) (hb : b ⬝ᵥ b = 1) (ht : 0 ≤ t)
    {f : Fin (m + 1) → ℝ} (hf : f ⬝ᵥ f = s ^ 2) :
    gm (Fin n) (Fin (m + 1)) {Z | t < |(s⁻¹ • act Z f) ⬝ᵥ b| ∨
      n * (ε ^ 2 / 4) < ∑ i, excess s (h / 4) ((s⁻¹ • act Z f) i)} ≤
      ENNReal.ofReal (2 * exp (-(t ^ 2 / 2))) + risk n s h ε := by
  have hv : (s⁻¹ • f) ⬝ᵥ (s⁻¹ • f) = 1 := by
    simp only [smul_dotProduct, dotProduct_smul, hf, smul_eq_mul]
    field_simp
  have hB3 : MeasurableSet {g : Fin n → ℝ | t < |g ⬝ᵥ b|} :=
    measurableSet_lt measurable_const (measurable_dotb b)
  have hB4 : MeasurableSet {g : Fin n → ℝ | n * (ε ^ 2 / 4) < ∑ i, excess s (h / 4) (g i)} :=
    measurableSet_lt measurable_const sum_meas
  have h10 : gm (Fin n) (Fin (m + 1)) {Z | t < |(s⁻¹ • act Z f) ⬝ᵥ b| ∨
      n * (ε ^ 2 / 4) < ∑ i, excess s (h / 4) ((s⁻¹ • act Z f) i)} =
      gv (Fin n) ({g : Fin n → ℝ | t < |g ⬝ᵥ b|} ∪
        {g : Fin n → ℝ | n * (ε ^ 2 / 4) < ∑ i, excess s (h / 4) (g i)}) := by
    have hm : Measurable fun Z : Rows n (m + 1) => act Z (s⁻¹ • f) :=
      measurable_act measurable_id measurable_const
    rw [← act_law (n := n) (s⁻¹ • f) hv, Measure.map_apply hm (hB3.union hB4)]
    refine congrArg _ (Set.ext fun Z => ?_)
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, act_smul]
  rw [h10]
  exact (measure_union_le _ _).trans (add_le_add (dot_tail hb.le ht) le_rfl)

/-- The event that a correction fails, in terms of the transpose product `w` and the matrix. -/
def bad (a : Fin n → ℝ) (m : ℕ) (T s ε lam : ℝ) : Set ((Fin (m + 1) → ℝ) × Rows n (m + 1)) :=
  {p | n * ε ^ 2 < ∑ i, shrink T (a i + act p.2 (full s (lam ^ 2) (lam • p.1)) i) ^ 2}

lemma measurable_fill (s lam : ℝ) : Measurable fun p : (Fin (m + 1) → ℝ) × Rows n (m + 1) =>
    act p.2 (full s (lam ^ 2) (lam • p.1)) := by
  have h1 : Measurable fun p : (Fin (m + 1) → ℝ) × Rows n (m + 1) => lam • p.1 :=
    measurable_fst.const_smul lam
  exact measurable_act measurable_snd (measurable_full s measurable_const h1)

lemma bad_meas (a : Fin n → ℝ) (m : ℕ) (T s ε lam : ℝ) : MeasurableSet (bad a m T s ε lam) :=
  measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun i _ => ((measurable_shrink _).comp
      (measurable_const.add ((measurable_pi_apply i).comp (measurable_fill s lam)))).pow_const 2)

/-- Exchange the component along `b`. -/
def swap (b : Fin n → ℝ) (p : (Fin (m + 1) → ℝ) × Rows n (m + 1)) :
    (Fin (m + 1) → ℝ) × Rows n (m + 1) :=
  (p.1, fun i => p.2 i - b i • (∑ l, b l • p.2 l) + b i • p.1)

lemma swap_meas (b : Fin n → ℝ) : Measurable (swap (m := m) b) := by unfold swap; fun_prop

/-- The large values of the noise. -/
def loud (b : Fin n → ℝ) (m : ℕ) (t h s ε lam : ℝ) : Set ((Fin (m + 1) → ℝ) × Rows n (m + 1)) :=
  {p | t < |(s⁻¹ • act p.2 (full s (lam ^ 2) (lam • p.1))) ⬝ᵥ b| ∨
    n * (ε ^ 2 / 4) < ∑ i, excess s (h / 4) ((s⁻¹ • act p.2 (full s (lam ^ 2) (lam • p.1))) i)}

lemma loud_meas (b : Fin n → ℝ) (m : ℕ) (t h s ε lam : ℝ) :
    MeasurableSet (loud b m t h s ε lam) := by
  have h1 := (measurable_fill (n := n) (m := m) s lam).const_smul s⁻¹
  exact MeasurableSet.union (measurableSet_lt measurable_const ((measurable_dotb b).comp h1))
    (measurableSet_lt measurable_const (sum_meas.comp h1))

lemma loud_prob {b : Fin n → ℝ} {h s ε t : ℝ} (lam : ℝ) (hs : 0 < s) (hb : b ⬝ᵥ b = 1)
    (ht : 0 ≤ t) : ((gv (Fin (m + 1))).prod (gm (Fin n) (Fin (m + 1)))) (loud b m t h s ε lam) ≤
      ENNReal.ofReal (2 * exp (-(t ^ 2 / 2))) + risk n s h ε := by
  rw [Measure.prod_apply (loud_meas b m t h s ε lam)]
  calc _ ≤ ∫⁻ _, (ENNReal.ofReal (2 * exp (-(t ^ 2 / 2))) + risk n s h ε)
        ∂(gv (Fin (m + 1))) := lintegral_mono fun w =>
          noise_prob (n := n) (h := h) (ε := ε) hs hb ht (full_sq s _ (lam • w))
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

lemma first_prob {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (ht : 0 ≤ t) :
    ((gv (Fin (m + 1))).prod (gm (Fin n) (Fin (m + 1))))
      {p | firstSq p.1 ≤ δ * m ∨ t < |p.1 (Fin.last m)|} ≤
      ENNReal.ofReal (exp (-(m * rate δ))) + ENNReal.ofReal (2 * exp (-(t ^ 2 / 2))) := by
  have h1 : MeasurableSet {w : Fin (m + 1) → ℝ | firstSq w ≤ δ * m} :=
    measurableSet_le measurable_firstSq measurable_const
  have h2 : MeasurableSet {w : Fin (m + 1) → ℝ | t < |w (Fin.last m)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h3 : {p : (Fin (m + 1) → ℝ) × Rows n (m + 1) | firstSq p.1 ≤ δ * m ∨ t < |p.1 (Fin.last m)|} =
      Prod.fst ⁻¹' ({w | firstSq w ≤ δ * m} ∪ {w | t < |w (Fin.last m)|}) := rfl
  rw [h3, ← Measure.map_apply measurable_fst (h1.union h2), measurePreserving_fst.map_eq]
  refine (measure_union_le _ _).trans (add_le_add (firstSq_tail hδ hδ1) ?_)
  have h4 := dot_tail (ι := Fin (m + 1)) (b := Pi.single (Fin.last m) 1) (by simp) ht
  simpa using h4

lemma bad_sub {a b : Fin n → ℝ} {θ h s ε δ lam ρ : ℝ} (hθ : 0 ≤ θ) (hh : 0 < h) (hs : 0 < s)
    (hρ : ρ = max (h / 4) (√n * ε / 2)) (hb : b ⬝ᵥ b = 1) (ha : ∀ i, -shrink θ (a i) = lam * b i)
    (hlam : lam ^ 2 ≤ s ^ 2 * (δ * m)) : swap b ⁻¹' bad a m (θ + h / 2) s ε lam ⊆
      {p | firstSq p.1 ≤ δ * m ∨ ρ / (2 * s) < |p.1 (Fin.last m)|} ∪
        loud b m (ρ / (2 * s)) h s ε lam := by
  rintro ⟨w, Z⟩ hp
  by_contra hn
  simp only [loud, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hn
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn
  refine absurd hp (not_lt.2 (renew_det hθ hh hs hρ hb ha hlam (w := w) (Z := Z) rfl rfl h1 h2 ?_ ?_))
  · rw [smul_dotProduct, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hs),
      inv_mul_le_iff₀ hs] at h3
    refine h3.trans (le_of_eq ?_)
    field_simp
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h4
    rw [excess, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hs.ne']
    rfl

/-- **One correction.** The residual `lam * b` of `a` is computed, and the fresh entries depend on
the matrix only through its transpose product with this residual. -/
theorem renew_prob {a b : Fin n → ℝ} {θ h s ε δ lam : ℝ} (hθ : 0 ≤ θ) (hh : 0 < h) (hs : 0 < s)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hb : b ⬝ᵥ b = 1) (ha : ∀ i, -shrink θ (a i) = lam * b i)
    (hlam : lam ^ 2 ≤ s ^ 2 * (δ * m)) :
    gmat (Fin n) (Fin (m + 1)) {Z | n * ε ^ 2 < ∑ i, shrink (θ + h / 2)
      (a i + (Z *ᵥ full s (lam ^ 2) (Zᵀ *ᵥ (lam • b))) i) ^ 2} ≤ cost n m δ s h ε := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = max (h / 4) (√n * ε / 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hvec : ∀ Z : Mat n (m + 1), Zᵀ *ᵥ (lam • b) = lam • ∑ l, b l • (Z : Rows n (m + 1)) l := by
    intro Z
    rw [mulVec_smul]; congr 1; funext j
    rw [Finset.sum_apply]
    change ∑ i, Z i j * b i = ∑ i, b i * Z i j
    exact Finset.sum_congr rfl fun i _ => mul_comm (Z i j) (b i)
  have hrev : Measurable fun X : Rows n (m + 1) => ((∑ l, b l • X l), X) := by fun_prop
  have hD := bad_meas a m (θ + h / 2) s ε lam
  have e1 : gmat (Fin n) (Fin (m + 1)) {Z | n * ε ^ 2 < ∑ i, shrink (θ + h / 2)
      (a i + (Z *ᵥ full s (lam ^ 2) (Zᵀ *ᵥ (lam • b))) i) ^ 2} =
      ((gv (Fin (m + 1))).prod (gm (Fin n) (Fin (m + 1))))
        (swap b ⁻¹' bad a m (θ + h / 2) s ε lam) := by
    simp only [hvec]
    rw [← Measure.map_apply (swap_meas b) hD]
    have h1 : (gm (Fin n) (Fin (m + 1))).map (fun X => ((∑ l, b l • X l), X)) =
        ((gv (Fin (m + 1))).prod (gm (Fin n) (Fin (m + 1)))).map (swap b) := reveal_left b hb
    rw [← h1, Measure.map_apply hrev hD]
    rfl
  rw [e1]
  refine (measure_mono (bad_sub hθ hh hs hρ hb ha hlam)).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (first_prob hδ hδ1 (by positivity))
    (loud_prob lam hs hb (by positivity))).trans (le_of_eq ?_)
  rw [cost, ← hρ]
  generalize ENNReal.ofReal (2 * exp (-((ρ / (2 * s)) ^ 2 / 2))) = x
  rw [two_mul]
  abel

end Band
