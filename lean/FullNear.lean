import Stage
import Nudge

/-! The new entries of a correction depend continuously on the residual and on its transpose
product, as long as this product is not too short. -/

noncomputable section
open Matrix Real
open scoped Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- Rescaling a vector `g` to the length `a ^ 2 / |g|` is stable, also near `a = 0`. -/
lemma scaled_near {κ : Type*} [Fintype κ] {g g' : κ → ℝ} {a a' c : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (h : c * a ≤ nm g) (h' : c * a' ≤ nm g') :
    nm ((a ^ 2 / nm g ^ 2) • g - (a' ^ 2 / nm g' ^ 2) • g') ≤
      2 / c * |a - a'| + nm (g - g') / c ^ 2 := by
  -- the roles of the two vectors may be exchanged
  wlog hle : a' ≤ a generalizing g g' a a'
  · have h1 := this ha' ha h' h (le_of_not_ge hle)
    rw [abs_sub_comm, ← neg_sub g' g, nm_neg, ← nm_neg, neg_sub]
    exact h1
  rcases ha.eq_or_lt with h0 | h0
  · have h1 : a' = 0 := le_antisymm (h0 ▸ hle) ha'
    rw [← h0, h1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_smul, sub_self,
      nm_zero, abs_zero, mul_zero, zero_add]
    exact div_nonneg (nm_nonneg _) (sq_nonneg c)
  set N := nm g with hN
  set N' := nm g' with hN'
  have hN0 : 0 < N := (mul_pos hc h0).trans_le h
  have h1 : a ^ 2 / N ^ 2 * N ≤ a / c := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc]
    calc a ^ 2 * N * c = a * N * (c * a) := by ring
      _ ≤ a * N * N := by gcongr
      _ = _ := by ring
  rcases ha'.eq_or_lt with h2 | h2
  · rw [← h2]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_smul,
      sub_zero, nm_smul, abs_of_nonneg (show 0 ≤ a ^ 2 / N ^ 2 by positivity), abs_of_pos h0]
    refine h1.trans ?_
    have h3 : 0 ≤ nm (g - g') / c ^ 2 := div_nonneg (nm_nonneg _) (sq_nonneg c)
    have h4 : 2 / c * a = a / c + a / c := by ring
    have h5 : 0 ≤ a / c := by positivity
    linarith
  have hN'0 : 0 < N' := (mul_pos hc h2).trans_le h'
  have h3 : nm ((N ^ 2)⁻¹ • g - (N' ^ 2)⁻¹ • g') = nm (g - g') / (N * N') := by
    have h4 : nm ((N ^ 2)⁻¹ • g - (N' ^ 2)⁻¹ • g') ^ 2 = (nm (g - g') / (N * N')) ^ 2 := by
      rw [div_pow, nm_sq (g - g'), nm_sq (_ - _)]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← nm_sq g, ← nm_sq g', dotProduct_comm g' g, ← hN, ← hN']
      field_simp
      ring
    exact (sq_eq_sq₀ (nm_nonneg _) (div_nonneg (nm_nonneg _) (by positivity))).1 h4
  have e : (a ^ 2 / N ^ 2) • g - (a' ^ 2 / N' ^ 2) • g' = ((a ^ 2 - a' ^ 2) / N ^ 2) • g +
      a' ^ 2 • ((N ^ 2)⁻¹ • g - (N' ^ 2)⁻¹ • g') := by
    rw [smul_sub, smul_smul, smul_smul, ← div_eq_mul_inv, ← div_eq_mul_inv, sub_div, sub_smul]
    abel
  rw [e]
  refine (nm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h5 : 0 ≤ a ^ 2 - a' ^ 2 := by nlinarith
    rw [nm_smul, abs_of_nonneg (by positivity), ← hN, abs_of_nonneg (by linarith),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h6 : a ^ 2 - a' ^ 2 ≤ 2 * a * (a - a') := by nlinarith
    calc (a ^ 2 - a' ^ 2) * N ≤ 2 * a * (a - a') * N := by gcongr
      _ = 2 / c * (a - a') * (c * a) * N := by field_simp
      _ ≤ 2 / c * (a - a') * N * N := by
          have : 0 ≤ 2 / c * (a - a') := mul_nonneg (by positivity) (by linarith)
          gcongr
      _ = _ := by ring
  · rw [nm_smul, abs_of_nonneg (sq_nonneg a'), h3, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : c * a' ≤ N := (mul_le_mul_of_nonneg_left hle hc.le).trans h
    calc a' ^ 2 * nm (g - g') * c ^ 2 = nm (g - g') * ((c * a') * (c * a')) := by ring
      _ ≤ nm (g - g') * (N * N') := by
          have := nm_nonneg (g - g')
          gcongr

section entries
variable {m : ℕ}

/-- All but the last entry. -/
def inits (g : Fin (m + 1) → ℝ) : Fin m → ℝ := fun l => g l.castSucc

lemma inits_sq (g : Fin (m + 1) → ℝ) : nm (inits g) ^ 2 = firstSq g := by
  rw [nm_sum]; rfl

lemma nm_split (g : Fin (m + 1) → ℝ) : nm g ^ 2 = nm (inits g) ^ 2 + g (Fin.last m) ^ 2 := by
  rw [nm_sum, nm_sum, Fin.sum_univ_castSucc]; rfl

lemma inits_le (g : Fin (m + 1) → ℝ) : nm (inits g) ≤ nm g := by
  refine le_of_sq_le_sq ?_ (nm_nonneg _)
  rw [nm_split g]; linarith [sq_nonneg (g (Fin.last m))]

lemma inits_sub (g g' : Fin (m + 1) → ℝ) : inits (g - g') = inits g - inits g' := rfl

lemma inits_full {s a : ℝ} {g : Fin (m + 1) → ℝ} (h : (a ^ 2) ^ 2 ≤ s ^ 2 * firstSq g) :
    inits (full s (a ^ 2) g) = (a ^ 2 / nm (inits g) ^ 2) • inits g := by
  funext l
  change full s (a ^ 2) g l.castSucc = _
  rw [full_firstSq, gain, if_pos h, inits_sq]; rfl

lemma sqrt_near {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |√x - √y| ≤ √|x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (sqrt_le_sqrt h)), abs_of_nonneg (by linarith)]
  have h1 : √x ≤ √y + √(x - y) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 := sq_sqrt hy
    have h3 := sq_sqrt (show 0 ≤ x - y by linarith)
    have h4 : 0 ≤ √y * √(x - y) := by positivity
    nlinarith
  linarith

/-- The new entries are stable when both products are long enough. -/
theorem full_near {s a a' c B : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    {g g' : Fin (m + 1) → ℝ} (h1 : (a ^ 2) ^ 2 ≤ s ^ 2 * firstSq g)
    (h2 : (a' ^ 2) ^ 2 ≤ s ^ 2 * firstSq g') (h3 : c ^ 2 * a ^ 2 ≤ firstSq g)
    (h4 : c ^ 2 * a' ^ 2 ≤ firstSq g')
    (hB : 2 / c * |a - a'| + nm (g - g') / c ^ 2 ≤ B) :
    nm (full s (a ^ 2) g - full s (a' ^ 2) g') ≤ B + √(2 * s * B) := by
  have low : ∀ {b : ℝ} {z : Fin (m + 1) → ℝ}, c ^ 2 * b ^ 2 ≤ firstSq z → c * b ≤ nm (inits z) := by
    intro b z h
    refine le_of_sq_le_sq ?_ (nm_nonneg _)
    rw [mul_pow, inits_sq]; exact h
  set v := full s (a ^ 2) g with hv
  set v' := full s (a' ^ 2) g' with hv'
  have h5 : nm (inits (v - v')) ≤ B := by
    rw [inits_sub, hv, hv', inits_full h1, inits_full h2]
    refine (scaled_near hc ha ha' (low h3) (low h4)).trans (le_trans ?_ hB)
    have := inits_le (g - g')
    rw [inits_sub] at this
    gcongr
  have hB0 : 0 ≤ B := (nm_nonneg _).trans h5
  have hlen : ∀ (b : ℝ) (z : Fin (m + 1) → ℝ), nm (full s b z) = s := fun b z =>
    (sq_eq_sq₀ (nm_nonneg _) hs).1 (by rw [nm_sq, full_sq])
  have hpart : ∀ (b : ℝ) (z : Fin (m + 1) → ℝ), nm (inits (full s b z)) ≤ s := fun b z =>
    (inits_le _).trans (hlen b z).le
  have hlast : ∀ (b : ℝ) (z : Fin (m + 1) → ℝ), full s b z (Fin.last m) =
      √(s ^ 2 - nm (inits (full s b z)) ^ 2) := by
    intro b z
    have h6 := nm_split (full s b z)
    rw [hlen] at h6
    rw [h6, add_sub_cancel_left, sqrt_sq]
    rw [full_last]; exact sqrt_nonneg _
  have h6 : |(v - v') (Fin.last m)| ≤ √(2 * s * B) := by
    rw [Pi.sub_apply, hv, hv', hlast, hlast]
    have hp := hpart (a ^ 2) g
    have hp' := hpart (a' ^ 2) g'
    set p := nm (inits (full s (a ^ 2) g)) with hpd
    set p' := nm (inits (full s (a' ^ 2) g')) with hpd'
    have h0 : 0 ≤ p := nm_nonneg _
    have h0' : 0 ≤ p' := nm_nonneg _
    refine (sqrt_near (sub_nonneg.2 (pow_le_pow_left₀ h0 hp 2))
      (sub_nonneg.2 (pow_le_pow_left₀ h0' hp' 2))).trans (sqrt_le_sqrt ?_)
    have h7 : |p - p'| ≤ B := by
      refine le_trans (abs_le.2 ⟨?_, ?_⟩) h5
      · have := nm_sub_le (inits v') (inits v' - inits v)
        rw [sub_sub_cancel, ← nm_neg (inits v' - inits v), neg_sub] at this
        have e : p = nm (inits v) := rfl
        have e' : p' = nm (inits v') := rfl
        have h8 := nm_add_le (inits v) (inits v' - inits v)
        rw [add_sub_cancel, ← nm_neg (inits v' - inits v), neg_sub] at h8
        rw [inits_sub]; linarith
      · have h8 := nm_add_le (inits v') (inits v - inits v')
        rw [add_sub_cancel] at h8
        have e : p = nm (inits v) := rfl
        have e' : p' = nm (inits v') := rfl
        rw [inits_sub]; linarith
    have h8 : s ^ 2 - p ^ 2 - (s ^ 2 - p' ^ 2) = (p' + p) * (p' - p) := by ring
    rw [h8, abs_mul, abs_of_nonneg (by linarith), abs_sub_comm]
    calc (p' + p) * |p - p'| ≤ (s + s) * B := by gcongr
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (add_nonneg hB0 (sqrt_nonneg _))
  rw [nm_split, ← sq_abs ((v - v') (Fin.last m))]
  have h7 := pow_le_pow_left₀ (nm_nonneg _) h5 2
  have h8 := pow_le_pow_left₀ (abs_nonneg _) h6 2
  have h9 := mul_nonneg hB0 (sqrt_nonneg (2 * s * B))
  linarith

end entries

section array
variable {n d r m : ℕ}

/-- The distance between two new parts of the frame. -/
lemma piece_dist {e : Fin r → Fin (m + 1) → Fin d}
    (he : ∀ k k' l l', e k l = e k' l' → k = k' ∧ l = l') (s : ℝ) (E E' : Mat n r) (G G' : Mat d r) :
    ‖piece e s E G - piece e s E' G'‖ ^ 2 = ∑ k, nm (entry e s E G k - entry e s E' G' k) ^ 2 := by
  have h1 : ∀ (E : Mat n r) (G : Mat d r) k l, piece e s E G (e k l) k = entry e s E G k l := by
    intro E G k l
    rw [piece, Finset.sum_eq_single l]
    · simp
    · intro l' _ hl; exact if_neg fun h => hl (he _ _ _ _ h).2
    · simp
  rw [norm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : ∀ c, (piece e s E G - piece e s E' G') c k ^ 2 =
      piece e s E G c k * (piece e s E G - piece e s E' G') c k -
        piece e s E' G' c k * (piece e s E G - piece e s E' G') c k := fun c => by
    rw [Matrix.sub_apply]; ring
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, part_sum e s E G (fun c => (piece e s E G - piece e s E' G') c k) k,
    part_sum e s E' G' (fun c => (piece e s E G - piece e s E' G') c k) k,
    ← Finset.sum_sub_distrib, nm_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.sub_apply, h1, h1, Pi.sub_apply]; ring

lemma piece_norm {e : Fin r → Fin (m + 1) → Fin d}
    (he : ∀ k k' l l', e k l = e k' l' → k = k' ∧ l = l') {s : ℝ} (hs : 0 ≤ s) (E : Mat n r)
    (G : Mat d r) : ‖piece e s E G‖ = s * √r := by
  have h1 := congrArg trace (part_gram e s E G he)
  rw [← pairing_trace, pairing_self, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h1
  rw [← sqrt_sq (norm_nonneg (piece e s E G)), h1, sqrt_mul (sq_nonneg s), sqrt_sq hs]

lemma col_norm (E : Mat n r) (k : Fin r) : nm (fun i => E i k) ≤ ‖E‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [nm_sum, norm_sq, Finset.sum_comm]
  exact Finset.single_le_sum (f := fun k => ∑ i, E i k ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)

lemma wish_dist {θ s : ℝ} (hθ : 0 ≤ θ) (x x' : State n d r) :
    ‖wish θ s x - wish θ s x'‖ ≤ ‖x.2.1 - x'.2.1‖ + ‖x.2.2 - x'.2.2‖ := by
  have hc0 := sqrt_nonneg (1 - s ^ 2)
  have hc1 : √(1 - s ^ 2) ≤ 1 := sqrt_le_one.2 (by linarith [sq_nonneg s])
  have h1 : ‖wish θ s x - wish θ s x'‖ ≤ ‖√(1 - s ^ 2) • (x.2.1 - x'.2.1) - (x.2.2 - x'.2.2)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sq, norm_sq]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    rw [← sq_abs, ← sq_abs ((_ • _ - _ : Mat n r) i k)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h2 := shrink_dist hθ (√(1 - s ^ 2) * x.2.1 i k - x.2.2 i k)
      (√(1 - s ^ 2) * x'.2.1 i k - x'.2.2 i k)
    simp only [norm_eq_abs] at h2
    simp only [wish, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [neg_sub_neg, abs_sub_comm]
    refine h2.trans (le_of_eq (congrArg _ (by ring)))
  refine h1.trans ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl))
  rw [norm_smul, norm_eq_abs, abs_of_nonneg hc0]
  exact mul_le_of_le_one_left (norm_nonneg _) hc1

end array

end Band
