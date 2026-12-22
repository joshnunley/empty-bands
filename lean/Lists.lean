import Permute

/-! Deterministic lists. A law `μ` at bounded distance from the limit of given lists is the limit
of lists that stay at this distance from the given ones in every position. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- A measurable choice of a best permutation. -/
lemma exists_match {n r : ℕ} (B : Mat n r) : ∃ σ : Mat n r → Equiv.Perm (Fin n),
    (∀ (q : ℕ) (C : Mat n q), Measurable (fun A => fun i => C (σ A i) : Mat n r → Mat n q)) ∧
      ∀ A (τ : Equiv.Perm (Fin n)), ∑ i, (A i - B (σ A i)) ⬝ᵥ (A i - B (σ A i)) ≤
        ∑ i, (A i - B (τ i)) ⬝ᵥ (A i - B (τ i)) := by
  classical
  let f : Equiv.Perm (Fin n) → Mat n r → ℝ := fun τ A => ∑ i, (A i - B (τ i)) ⬝ᵥ (A i - B (τ i))
  have hf : ∀ τ, Measurable (f τ) := fun τ => by
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    have h : Measurable fun A : Mat n r => A i j :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact (h.sub_const _).mul (h.sub_const _)
  obtain ⟨G, hG⟩ := exists_surjective_nat (Equiv.Perm (Fin n))
  have hp : ∀ A, ∃ N, ∀ τ, f (G N) A ≤ f τ A := fun A => by
    obtain ⟨σ, hσ⟩ := Finite.exists_min fun τ => f τ A
    obtain ⟨N, rfl⟩ := hG σ
    exact ⟨N, hσ⟩
  have hm : ∀ N, MeasurableSet {A | ∀ τ, f (G N) A ≤ f τ A} := fun N => by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun τ => measurableSet_le (hf _) (hf _)
  refine ⟨fun A => G (Nat.find (hp A)), fun q C => ?_, fun A => Nat.find_spec (hp A)⟩
  exact Measurable.find (f := fun N (_ : Mat n r) => (fun i => C (G N i) : Mat n q))
    (fun N => measurable_const) hm hp

lemma rowLaw_perm {n r : ℕ} (B : Mat n r) (σ : Equiv.Perm (Fin n)) :
    rowLaw (fun i => B (σ i) : Mat n r) = rowLaw B := by
  have h1 : Measurable fun j : Fin n => B j := measurable_of_countable _
  have h2 : Measurable σ := measurable_of_countable _
  have h3 : (unif n).map σ = unif n := by
    ext s hs
    rw [Measure.map_apply h2 hs, unif, Measure.smul_apply, Measure.smul_apply,
      Measure.count_apply (h2 hs), Measure.count_apply hs, ← σ.image_symm_eq_preimage,
      σ.symm.injective.encard_image]
  unfold rowLaw
  conv_rhs => rw [← h3]
  rw [Measure.map_map h1 h2]
  rfl

lemma W2_rows {n r : ℕ} (hn : 0 < n) {A B : Mat n r} {e : ℝ} (he : 0 ≤ e)
    (h : ∑ i, (A i - B i) ⬝ᵥ (A i - B i) ≤ n * e ^ 2) :
    W2 (rowLaw A) (rowLaw B) ≤ ENNReal.ofReal e := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (W2_rowLaw A B hn).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨he, ?_⟩))
  rwa [inv_mul_le_iff₀ hn']

/-- **Lists at bounded distance.** -/
theorem exists_lists {r : ℕ} {π : Measure ((Fin r → ℝ) × (Fin r → ℝ))} [IsProbabilityMeasure π]
    {c : ℝ} (hc : ∀ᵐ p ∂π, √((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ≤ c)
    (h1 : MemLp Prod.fst 2 π) (h2 : MemLp Prod.snd 2 π) {n : ℕ → ℕ} (hn0 : ∀ k, 0 < n k)
    (hn : Tendsto n atTop atTop) {Y : ∀ k, Mat (n k) r}
    (hY : Tendsto (fun k => W2 (rowLaw (Y k)) (π.map Prod.snd)) atTop (𝓝 0)) :
    ∃ Z : ∀ k, Mat (n k) r, (∀ k i, √((Z k i - Y k i) ⬝ᵥ (Z k i - Y k i)) ≤ c) ∧
      Tendsto (fun k => W2 (rowLaw (Z k)) (π.map Prod.fst)) atTop (𝓝 0) := by
  have hP2 : IsProbabilityMeasure (π.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  -- one good sequence of samples
  have a1 := ae_all_iff.2 fun j : ℕ => empirical_ae π measurable_fst h1
    (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
  have a2 := ae_all_iff.2 fun j : ℕ => empirical_ae π measurable_snd h2
    (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
  have a3 : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => π), ∀ i : ℕ,
      √(((x i).1 - (x i).2) ⬝ᵥ ((x i).1 - (x i).2)) ≤ c := by
    refine ae_all_iff.2 fun i => ?_
    have h3 : MeasurePreserving (fun x : ℕ → (Fin r → ℝ) × (Fin r → ℝ) => x i)
        (Measure.infinitePi fun _ : ℕ => π) π :=
      ⟨measurable_pi_apply i, Measure.infinitePi_map_eval (fun _ : ℕ => π) i⟩
    exact h3.quasiMeasurePreserving.ae hc
  obtain ⟨x, x1, x2, x3⟩ := (a1.and (a2.and a3)).exists
  let A : ∀ k, Mat (n k) r := fun k i => (x i).1
  let B : ∀ k, Mat (n k) r := fun k i => (x i).2
  have hA : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, W2 (rowLaw (A k)) (π.map Prod.fst) ≤
      ENNReal.ofReal δ := by
    intro δ hδ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    filter_upwards [hn.eventually (x1 j)] with k hk
    exact hk.trans (ENNReal.ofReal_le_ofReal hj.le)
  have hB : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, W2 (rowLaw (B k)) (π.map Prod.snd) ≤
      ENNReal.ofReal δ := by
    intro δ hδ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    filter_upwards [hn.eventually (x2 j)] with k hk
    exact hk.trans (ENNReal.ofReal_le_ofReal hj.le)
  choose σ _ hσ using fun k => exists_match (B k)
  let Z : ∀ k, Mat (n k) r := fun k i => Y k i + (A k (σ k (Y k) i) - B k (σ k (Y k) i))
  refine ⟨Z, fun k i => ?_, ?_⟩
  · have h3 : Z k i - Y k i = A k (σ k (Y k) i) - B k (σ k (Y k) i) := add_sub_cancel_left _ _
    rw [h3]
    exact x3 _
  · refine tendsto_of_small fun δ hδ => ?_
    have hδ' : 0 < δ / 4 := by positivity
    filter_upwards [hA _ hδ', hB _ hδ', (ENNReal.tendsto_nhds_zero.1 hY) (ENNReal.ofReal (δ / 4))
      (by simpa using hδ')] with k k1 k2 k3
    have hBP := rowLaw_prob (hn0 k) (B k)
    have hAP := rowLaw_prob (hn0 k) (A k)
    have k4 : W2 (rowLaw (Y k)) (rowLaw (B k)) < ENNReal.ofReal (3 * (δ / 4)) := by
      calc W2 (rowLaw (Y k)) (rowLaw (B k)) ≤
            W2 (rowLaw (Y k)) (π.map Prod.snd) + W2 (π.map Prod.snd) (rowLaw (B k)) :=
          W2_triangle _ _ _
        _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := by
          rw [W2_symm (π.map Prod.snd)]; exact add_le_add k3 k2
        _ < _ := by
          rw [← ENNReal.ofReal_add hδ'.le hδ'.le]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    obtain ⟨τ, hτ⟩ := exists_perm (hn0 k) _ _ k4
    have k5 := (hσ k (Y k) τ).trans hτ
    have k6 : W2 (rowLaw (Z k)) (rowLaw (A k)) ≤ ENNReal.ofReal (3 * (δ / 4)) := by
      rw [← rowLaw_perm (A k) (σ k (Y k))]
      refine W2_rows (hn0 k) (by positivity) (le_of_eq_of_le ?_ k5)
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : Z k i - A k (σ k (Y k) i) = Y k i - B k (σ k (Y k) i) := by
        change Y k i + (_ - _) - _ = _
        abel
      rw [h3]
    calc W2 (rowLaw (Z k)) (π.map Prod.fst) ≤ _ := W2_triangle _ (rowLaw (A k)) _
      _ ≤ ENNReal.ofReal (3 * (δ / 4)) + ENNReal.ofReal (δ / 4) := add_le_add k6 k1
      _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) hδ'.le]; congr 1; ring

/-- **Matched targets.** For lists `Z` whose laws tend to `μ` there are measurable targets, each a
rearrangement of `Z`, close in mean square to every array with a law near `μ`. -/
theorem exists_targets {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ] {n : ℕ → ℕ}
    (hn0 : ∀ k, 0 < n k) {Z : ∀ k, Mat (n k) r}
    (hZ : Tendsto (fun k => W2 (rowLaw (Z k)) μ) atTop (𝓝 0)) :
    ∃ T : ∀ k, Mat (n k) r → Mat (n k) r, (∀ k, Measurable (T k)) ∧
      (∀ k U, ∃ σ : Equiv.Perm (Fin (n k)), ∀ i, T k U i = Z k (σ i)) ∧
      ∀ δ > 0, ∃ ε > 0, ∀ᶠ k in atTop, ∀ M : Mat (n k) r,
        W2 (rowLaw M) μ < ENNReal.ofReal ε → ‖M - T k M‖ ≤ δ * √(n k) := by
  choose σ hσm hσ using fun k => exists_match (Z k)
  refine ⟨fun k U i => Z k (σ k U i), fun k => hσm k r (Z k), fun k U => ⟨σ k U, fun i => rfl⟩, fun δ hδ => ?_⟩
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hZ) (ENNReal.ofReal (δ / 2))
    (by simpa using hδ)] with k hk M hM
  have h1 : W2 (rowLaw M) (rowLaw (Z k)) < ENNReal.ofReal δ := by
    calc W2 (rowLaw M) (rowLaw (Z k)) ≤ W2 (rowLaw M) μ + W2 μ (rowLaw (Z k)) := W2_triangle _ _ _
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        rw [W2_symm μ]
        exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk) hM hk
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  obtain ⟨τ, hτ⟩ := exists_perm (hn0 k) _ _ h1
  have h2 := (hσ k M τ).trans hτ
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h2
  simp only [dotProduct, sq]
  rfl

end Band
