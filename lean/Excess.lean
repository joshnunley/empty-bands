import GaussFacts
import Tail
import Mathlib.Probability.Moments.Variance

/-! How much many independent Gaussian entries exceed a level, in mean square. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace Band
open Access.Exposure

/-- The squared excess of `|s x|` over the level `a`. -/
def excess (s a x : ℝ) : ℝ := (max 0 (|s * x| - a)) ^ 2

lemma excess_nonneg (s a x : ℝ) : 0 ≤ excess s a x := sq_nonneg _

lemma excess_cont (s a : ℝ) : Continuous (excess s a) := by unfold excess; fun_prop

variable {s a : ℝ}

lemma excess_le (ha : 0 ≤ a) (x : ℝ) : excess s a x ≤ s ^ 2 * x ^ 2 := by
  have h : max 0 (|s * x| - a) ≤ |s * x| := max_le (abs_nonneg _) (by linarith)
  calc excess s a x ≤ |s * x| ^ 2 := pow_le_pow_left₀ (le_max_left _ _) h 2
    _ = s ^ 2 * x ^ 2 := by rw [sq_abs]; ring

lemma excess_exp (hs : 0 < s) (ha : 0 ≤ a) (x : ℝ) :
    excess s a x ≤ 8 * s ^ 2 * exp (-(a ^ 2 / (4 * s ^ 2))) * exp (3 / 8 * x ^ 2) := by
  rcases le_or_gt |s * x| a with h | h
  · have : excess s a x = 0 := by
      rw [excess, max_eq_left (by linarith)]; norm_num
    rw [this]; positivity
  · refine (excess_le ha x).trans ?_
    have h1 : a ^ 2 ≤ s ^ 2 * x ^ 2 := by
      calc a ^ 2 ≤ |s * x| ^ 2 := pow_le_pow_left₀ ha h.le 2
        _ = s ^ 2 * x ^ 2 := by rw [sq_abs]; ring
    have h2 : a ^ 2 / (4 * s ^ 2) ≤ x ^ 2 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h3 : x ^ 2 ≤ 8 * exp (x ^ 2 / 8) := by linarith [add_one_le_exp (x ^ 2 / 8)]
    have h4 : exp (x ^ 2 / 8) ≤ exp (-(a ^ 2 / (4 * s ^ 2))) * exp (3 / 8 * x ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    calc s ^ 2 * x ^ 2 ≤ s ^ 2 * (8 * (exp (-(a ^ 2 / (4 * s ^ 2))) * exp (3 / 8 * x ^ 2))) := by
          gcongr; linarith
      _ = _ := by ring

lemma exp_part_int : Integrable (fun x : ℝ => exp (3 / 8 * x ^ 2)) (gaussianReal 0 1) := by
  by_contra h
  have h1 := integral_exp_sq (t := 3 / 8) (by norm_num)
  rw [integral_undef h] at h1
  have : 0 < √(1 / (1 - 2 * (3 / 8 : ℝ))) := Real.sqrt_pos.2 (by norm_num)
  linarith

lemma excess_int (ha : 0 ≤ a) : Integrable (excess s a) (gaussianReal 0 1) := by
  have h : Integrable (fun x : ℝ => s ^ 2 * x ^ 2) (gaussianReal 0 1) := by
    have := (pow_int 1 2).const_mul (s ^ 2)
    simpa [gauss] using this
  exact h.mono' (excess_cont s a).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [norm_of_nonneg (excess_nonneg _ _ _)]; exact excess_le ha x)

/-- The mean excess is small when the level is many standard deviations away. -/
lemma excess_mean (hs : 0 < s) (ha : 0 ≤ a) :
    ∫ x, excess s a x ∂gaussianReal 0 1 ≤ 16 * s ^ 2 * exp (-(a ^ 2 / (4 * s ^ 2))) := by
  calc ∫ x, excess s a x ∂gaussianReal 0 1
      ≤ ∫ x, 8 * s ^ 2 * exp (-(a ^ 2 / (4 * s ^ 2))) * exp (3 / 8 * x ^ 2) ∂gaussianReal 0 1 :=
        integral_mono (excess_int ha) (exp_part_int.const_mul _) (excess_exp hs ha)
    _ = _ := by
        rw [integral_const_mul, integral_exp_sq (by norm_num)]
        have : √(1 / (1 - 2 * (3 / 8 : ℝ))) = 2 := by
          rw [show 1 / (1 - 2 * (3 / 8 : ℝ)) = 2 ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        rw [this]; ring

lemma excess_two (ha : 0 ≤ a) : MemLp (excess s a) 2 (gaussianReal 0 1) ∧
    ∫ x, excess s a x ^ 2 ∂gaussianReal 0 1 ≤ 3 * s ^ 4 := by
  have h4 : Integrable (fun x : ℝ => s ^ 4 * x ^ 4) (gaussianReal 0 1) := by
    have := (pow_int 1 4).const_mul (s ^ 4)
    simpa [gauss] using this
  have h1 : ∀ x, excess s a x ^ 2 ≤ s ^ 4 * x ^ 4 := fun x => by
    calc excess s a x ^ 2 ≤ (s ^ 2 * x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (excess_nonneg _ _ _) (excess_le ha x) 2
      _ = _ := by ring
  have h2 : Integrable (fun x => excess s a x ^ 2) (gaussianReal 0 1) :=
    h4.mono' ((excess_cont s a).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [norm_of_nonneg (sq_nonneg _)]; exact h1 x)
  refine ⟨(memLp_two_iff_integrable_sq (excess_cont s a).aestronglyMeasurable).2 h2, ?_⟩
  calc ∫ x, excess s a x ^ 2 ∂gaussianReal 0 1 ≤ ∫ x, s ^ 4 * x ^ 4 ∂gaussianReal 0 1 :=
        integral_mono h2 h4 h1
    _ = 3 * s ^ 4 := by
        have := moment_even.1
        simp only [gauss, Real.toNNReal_one] at this
        rw [integral_const_mul, this]; ring

variable {n : ℕ}

lemma sum_meas : Measurable fun g : Fin n → ℝ => ∑ i, excess s a (g i) :=
  Finset.measurable_fun_sum _ fun i _ => (excess_cont s a).measurable.comp (measurable_pi_apply i)

/-- The total excess is unlikely to be larger than its mean by a large factor. -/
theorem excess_markov (hs : 0 < s) (ha : 0 ≤ a) {η : ℝ} (hη : 0 < η) :
    gv (Fin n) {g | n * η < ∑ i, excess s a (g i)} ≤
      ENNReal.ofReal (16 * s ^ 2 * exp (-(a ^ 2 / (4 * s ^ 2))) / η) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ∀ i : Fin n, Integrable (fun g : Fin n → ℝ => excess s a (g i)) (gv (Fin n)) :=
    fun i => (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).integrable_comp_of_integrable
      (excess_int ha)
  have h1 : ∫ g, ∑ i, excess s a (g i) ∂gv (Fin n) =
      n * ∫ x, excess s a x ∂gaussianReal 0 1 := by
    rw [integral_finsetSum _ fun i _ => hi i]
    have : ∀ i : Fin n, ∫ g, excess s a (g i) ∂gv (Fin n) = ∫ x, excess s a x ∂gaussianReal 0 1 :=
      fun i => by
        rw [← (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq,
          integral_map (measurable_pi_apply i).aemeasurable (excess_cont s a).aestronglyMeasurable]
        rfl
    simp [this]
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := gv (Fin n))
    (f := fun g : Fin n → ℝ => ∑ i, excess s a (g i))
    (Filter.Eventually.of_forall fun g => Finset.sum_nonneg fun i _ => excess_nonneg _ _ _)
    (integrable_finsetSum _ fun i _ => hi i) (n * η)
  rw [h1] at h2
  have h3 : (gv (Fin n)).real {g | n * η ≤ ∑ i, excess s a (g i)} ≤
      16 * s ^ 2 * exp (-(a ^ 2 / (4 * s ^ 2))) / η := by
    rw [le_div_iff₀ hη]
    have h4 := excess_mean hs ha
    have h5 : n * ((gv (Fin n)).real {g | n * η ≤ ∑ i, excess s a (g i)} * η) ≤
        n * (16 * s ^ 2 * exp (-(a ^ 2 / (4 * s ^ 2)))) := by
      calc _ = n * η * (gv (Fin n)).real {g | n * η ≤ ∑ i, excess s a (g i)} := by ring
        _ ≤ _ := h2.trans (by gcongr)
    exact le_of_mul_le_mul_left h5 hn'
  refine (measure_mono fun g hg => ?_).trans (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (by positivity) |>.2 h3)
  exact le_of_lt (Set.mem_ofPred_eq ▸ hg)

/-- For many entries the total excess concentrates. -/
theorem excess_cheb (hs : 0 < s) (ha : 0 ≤ a) (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (h : 16 * s ^ 2 * exp (-(a ^ 2 / (4 * s ^ 2))) ≤ η / 2) :
    gv (Fin n) {g | n * η < ∑ i, excess s a (g i)} ≤
      ENNReal.ofReal (12 * s ^ 4 / (n * η ^ 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h2, h3⟩ := excess_two (s := s) (a := a) ha
  set Y : (Fin n → ℝ) → ℝ := ∑ i, fun g => excess s a (g i) with hY
  have hv := variance_sum_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (X := fun _ => excess s a) fun _ => h2
  have hv1 : Var[excess s a; gaussianReal 0 1] ≤ 3 * s ^ 4 :=
    (variance_le_expectation_sq h2.1).trans h3
  have hmem : MemLp Y 2 (gv (Fin n)) := memLp_finsetSum' _ fun i _ =>
    h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
  have hvar : Var[Y; gv (Fin n)] ≤ n * (3 * s ^ 4) := by
    have : Var[Y; gv (Fin n)] = ∑ _i : Fin n, Var[excess s a; gaussianReal 0 1] := hv
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
  have hmean : ∫ g, Y g ∂gv (Fin n) = n * ∫ x, excess s a x ∂gaussianReal 0 1 := by
    have hi : ∀ i : Fin n, Integrable (fun g : Fin n → ℝ => excess s a (g i)) (gv (Fin n)) :=
      fun i => (measurePreserving_eval
        (fun _ : Fin n => gaussianReal 0 1) i).integrable_comp_of_integrable (excess_int ha)
    simp only [hY, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => hi i]
    have : ∀ i : Fin n, ∫ g, excess s a (g i) ∂gv (Fin n) = ∫ x, excess s a x ∂gaussianReal 0 1 :=
      fun i => by
        rw [← (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq,
          integral_map (measurable_pi_apply i).aemeasurable (excess_cont s a).aestronglyMeasurable]
        rfl
    simp [this]
  have h4 := meas_ge_le_variance_div_sq hmem (show 0 < n * (η / 2) by positivity)
  refine (measure_mono fun g hg => ?_).trans (h4.trans (ENNReal.ofReal_le_ofReal ?_))
  · have h5 : n * η < Y g := by simpa [hY] using hg
    have h6 := excess_mean hs ha
    have h7 : ∫ g, Y g ∂gv (Fin n) ≤ n * (η / 2) := by rw [hmean]; gcongr; linarith
    change n * (η / 2) ≤ |Y g - ∫ g, Y g ∂gv (Fin n)|
    refine le_trans ?_ (le_abs_self _)
    linarith
  · calc Var[Y; gv (Fin n)] / (n * (η / 2)) ^ 2 ≤ n * (3 * s ^ 4) / (n * (η / 2)) ^ 2 := by gcongr
      _ = 12 * s ^ 4 / (n * η ^ 2) := by field_simp; ring

/-- Two-sided tail of a linear statistic. -/
lemma dot_tail {ι : Type*} [Fintype ι] {b : ι → ℝ} (hb : b ⬝ᵥ b ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    gv ι {z | t < |z ⬝ᵥ b|} ≤ ENNReal.ofReal (2 * exp (-(t ^ 2 / 2))) := by
  have one : ∀ c : ι → ℝ, c ⬝ᵥ c ≤ 1 → gv ι {z | t < z ⬝ᵥ c} ≤ ENNReal.ofReal (exp (-(t ^ 2 / 2))) := by
    intro c hc
    have hi := integrable_exp_linear (ι := ι) (t • c)
    have hi' : Integrable (fun z => exp (t * (z ⬝ᵥ c))) (gv ι) := by
      simpa only [dotProduct_smul, smul_eq_mul] using hi
    have h1 := measure_ge_le_exp_mul_mgf (μ := gv ι) (X := fun z => z ⬝ᵥ c) t ht hi'
    have h2 : mgf (fun z => z ⬝ᵥ c) (gv ι) t = exp (t ^ 2 * (c ⬝ᵥ c) / 2) := by
      have := integral_exp_linear (ι := ι) (t • c)
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
      rw [mgf, this]; congr 1; ring
    rw [h2, ← exp_add] at h1
    refine (measure_mono fun z hz => le_of_lt (Set.mem_ofPred_eq ▸ hz)).trans
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).2 (h1.trans ?_))
    exact exp_le_exp.2 (by nlinarith [sq_nonneg t])
  have h1 := one b hb
  have h2 := one (-b) (by simpa using hb)
  have h3 : {z : ι → ℝ | t < |z ⬝ᵥ b|} ⊆ {z | t < z ⬝ᵥ b} ∪ {z | t < z ⬝ᵥ (-b)} := by
    intro z hz
    rcases lt_abs.1 (Set.mem_ofPred_eq ▸ hz) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [dotProduct_neg] using h)
  refine (measure_mono h3).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Band
