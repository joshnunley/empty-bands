import GridLimit
import PriceMix

/-! One displacement for finitely many prices. The attainable costs on a grid form a convex set, by
mixing with the seed, and a mixture of prices is again a price. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal unitInterval
namespace Band
open Access (Input inputs before Schedule)

section
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (M : Motion P)

/-- A displacement of the motion out of the band is one on a grid, with the same errors. -/
lemma Motion.to_bounds {a : ℝ} (n : ℕ) {D : Ω → ℝ} (hD : M.Admits D)
    (hout : ∀ᵐ ω ∂P, a ≤ |M.path 1 ω + D ω|) :
    (Fin.cons (∫ ω, D ω ^ 2 ∂P) fun j : Fin (n + 1) => M.miss D (tick n j) :
      Fin (n + 1 + 1) → ℝ) ∈ bounds (n + 1 + 1) (even n) a (n + 1) := by
  have hS := even_schedule n
  have hlast : even n (n + 1) = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, even_tick le_rfl, tick_last]; simp
  have hle := Access.before_le 1 (n + 1 + 1)
  obtain ⟨Y, h1, h2, ⟨ρ, h3, h4⟩, h5, h6⟩ := M.grid_limit hS hlast (pure () : Ultrafilter Unit)
    (D := fun _ => D) (fun _ => hD) (R := ∫ ω, D ω ^ 2 ∂P) (fun _ => le_rfl)
  have h7 : ρ = M.joint D hD := tendsto_nhds_unique h4 tendsto_const_nhds
  have hwm : Measurable fun p : Input 1 (n + 1 + 1) => (walk (n + 1) p, Y p) :=
    (walk_before.mono (hle _) le_rfl).prodMk (h1.mono (hle _) le_rfl)
  have hs : MeasurableSet {q : ℝ × ℝ | a ≤ |q.1 + q.2|} :=
    measurableSet_le measurable_const (by fun_prop)
  have h8 : ∀ᵐ p ∂(inputs (n + 1 + 1) (even n)), a ≤ |walk (n + 1) p + Y p| := by
    have e : (inputs (n + 1 + 1) (even n)).map (fun p => (walk (n + 1) p, Y p)) =
        P.map fun ω => (M.path 1 ω, D ω) := by rw [← h3, h7]; rfl
    have h9 : ∀ᵐ q ∂(P.map fun ω => (M.path 1 ω, D ω)), a ≤ |q.1 + q.2| :=
      (ae_map_iff (M.path_admits.meas.prodMk hD.meas).aemeasurable hs).2 hout
    rw [← e] at h9
    exact (ae_map_iff hwm.aemeasurable hs).1 h9
  let Z : Input 1 (n + 1 + 1) → ℝ := fun p =>
    if a ≤ |walk (n + 1) p + Y p| then Y p else a - walk (n + 1) p
  have hZY : Z =ᵐ[inputs (n + 1 + 1) (even n)] Y := h8.mono fun p hp => if_pos hp
  have hZm : Measurable[before 1 (n + 1 + 1) (n + 1)] Z := by
    have hq : Measurable[before 1 (n + 1 + 1) (n + 1)] fun p : Input 1 (n + 1 + 1) =>
        (walk (n + 1) p, Y p) := walk_before.prodMk h1
    have hg : Measurable fun q : ℝ × ℝ => if a ≤ |q.1 + q.2| then q.2 else a - q.1 :=
      Measurable.ite hs (by fun_prop) (by fun_prop)
    exact hg.comp hq
  refine ⟨Z, ⟨hZm, (memLp_congr_ae hZY).2 h2, fun p => ?_⟩, ?_, fun j => ?_⟩
  · by_cases h : a ≤ |walk (n + 1) p + Y p|
    · simp only [Z, if_pos h]; exact h
    · simp only [Z, if_neg h, add_sub_cancel]; exact le_abs_self a
  · refine le_trans (le_of_eq (integral_congr_ae (hZY.mono fun p hp => ?_)))
      (h5 _ (Eventually.of_forall fun _ => le_rfl))
    simp only [hp]
  · obtain ⟨G, g1, g2, g3⟩ := h6 j (by omega)
    refine ⟨G, g1, g2, ?_⟩
    refine le_trans (le_of_eq (integral_congr_ae (hZY.mono fun p hp => ?_)))
      (g3 _ (Eventually.of_forall fun _ => le_of_eq ?_))
    · simp only [hp]
    · simp only [Fin.cons_succ]; rw [even_tick (by omega)]

/-- A displacement on a grid is one of the motion, predicted at least as well. -/
lemma Motion.of_bounds {a : ℝ} {n : ℕ} {x : Fin (n + 1 + 1) → ℝ}
    (hx : x ∈ bounds (n + 1 + 1) (even n) a (n + 1)) :
    ∃ D, M.Admits D ∧ (∀ ω, a ≤ |M.path 1 ω + D ω|) ∧ ∫ ω, D ω ^ 2 ∂P ≤ x 0 ∧
      ∀ j : Fin (n + 1), M.miss D (tick n j) ≤ x j.succ := by
  obtain ⟨Y, h1, h2, h3⟩ := hx
  have hle := Access.before_le 1 (n + 1 + 1)
  refine ⟨_, M.pull_admits h1.meas h1.sq, fun ω => ?_, ?_, fun j => ?_⟩
  · have h := h1.out (M.sample (n + 1 + 1) (even n) ω)
    rwa [M.pull_walk] at h
  · exact (M.pull_integral (f := fun p => Y p ^ 2)
      ((h1.meas.mono (hle _) le_rfl).pow_const 2)).trans_le h2
  · obtain ⟨G, g1, g2, g3⟩ := h3 j
    exact (M.pull_miss (by omega) h1.meas h1.sq g1 g2).trans g3

/-- **Finitely many prices.** If every price has a displacement out of the band of cost close to `c`
times its mean, then finitely many prices have a common one. -/
theorem Motion.many_prices {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (k : Price), ∀ ε > 0, ∃ D, M.Admits D ∧ (∀ᵐ ω ∂P, a ≤ |M.path 1 ω + D ω|) ∧
      M.cost k D ≤ c * k.budget + ε)
    {ι : Type*} [Fintype ι] [Nonempty ι] (k : ι → Price) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, M.Admits D ∧ (∀ ω, a ≤ |M.path 1 ω + D ω|) ∧
      ∀ i, M.cost (k i) D ≤ c * (k i).budget + ε := by
  obtain ⟨i₁, hi₁⟩ := Finite.exists_min fun i => (k i).val 0
  obtain ⟨i₂, hi₂⟩ := Finite.exists_max fun i => (k i).budget
  set κ := (k i₁).val 0 with hκ
  set K := (k i₂).budget with hK
  have hκ0 : 0 < κ := (k i₁).pos 0
  have hK0 : 0 < K := (k i₂).budget_pos
  set R := (c * K + 1) / κ with hR
  have hR0 : 0 < R := by positivity
  set δ := ε / (4 * R) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδR : δ * R = ε / 4 := by rw [hδ]; field_simp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i, ∀ j ≤ n, (k i).rise n j ≤ δ :=
    (eventually_all.2 fun i => (k i).fine hδ0).exists
  let up : ι → (Fin (n + 1 + 1) → ℝ) → ℝ := fun i x =>
    (k i).val 0 * x 0 + ∑ j : Fin (n + 1), (k i).rise n j * x j.succ
  let V : Set (ι → ℝ) :=
    {v | ∃ x ∈ bounds (n + 1 + 1) (even n) a (n + 1), ∀ i, up i x ≤ v i}
  have hVc : Convex ℝ V := by
    rintro v ⟨x, hx, hxv⟩ v' ⟨y, hy, hyv⟩ θ η hθ hη hs
    refine ⟨θ • x + η • y, bounds_convex a (n + 1) hx hy hθ hη hs, fun i => ?_⟩
    have e : up i (θ • x + η • y) = θ * up i x + η * up i y := by
      simp only [up, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
        Finset.sum_add_distrib]
      have e1 : ∀ (z : Fin (n + 1 + 1) → ℝ) (s : ℝ), ∑ j : Fin (n + 1),
          (k i).rise n j * (s * z j.succ) = ∑ j : Fin (n + 1), s * ((k i).rise n j * z j.succ) :=
        fun z s => Finset.sum_congr rfl fun j _ => by ring
      rw [e1, e1]; ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left (hxv i) hθ) (mul_le_mul_of_nonneg_left (hyv i) hη)
  have hVu : ∀ x ∈ V, ∀ y : ι → ℝ, (∀ i, x i ≤ y i) → y ∈ V := by
    rintro v ⟨x, hx, hxv⟩ y hy
    exact ⟨x, hx, fun i => (hxv i).trans (hy i)⟩
  have hmem : (fun i => c * (k i).budget + ε) ∈ V := by
    by_contra hno
    obtain ⟨w, w0, w1, w2⟩ := separated hVc hVu hno
    set W := ∑ i, w i with hW
    have hW0 : 0 < W := by
      obtain ⟨i, hi⟩ := w1
      exact Finset.sum_pos' (fun i _ => w0 i) ⟨i, Finset.mem_univ i, hi⟩
    set p := Price.mix w k w0 w1 with hp
    obtain ⟨D, d1, d2, d3⟩ := h p (W * min 1 (ε / 4)) (by positivity)
    have hb : p.budget = ∑ i, w i * (k i).budget := Price.budget_mix w k w0 w1
    have hbK : p.budget ≤ W * K := by
      rw [hb, hW, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi₂ i) (w0 i)
    have hp0 : W * κ ≤ p.val 0 := by
      rw [hW, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi₁ i) (w0 i)
    set m := ∫ ω, D ω ^ 2 ∂P with hm
    have hm0 : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
    have hmR : m ≤ R := by
      have h1 := M.total_le p d1.sq
      have h2 : W * κ * m ≤ W * (c * K + 1) := by
        refine (mul_le_mul_of_nonneg_right hp0 hm0).trans (h1.trans (d3.trans ?_))
        have h3 := mul_le_mul_of_nonneg_left hbK hc
        have h4 := mul_le_mul_of_nonneg_left (min_le_left 1 (ε / 4)) hW0.le
        linarith
      rw [hR, le_div_iff₀ hκ0]
      have h3 : W * (m * κ) ≤ W * (c * K + 1) := by linarith
      exact le_of_mul_le_mul_left h3 hW0
    have hrise : ∀ j, p.rise n j = ∑ i, w i * (k i).rise n j := fun j => by
      simp only [Price.rise, mul_sub, Finset.sum_sub_distrib]; rfl
    have h5 := M.upper_le p d1.sq (n := n) (δ := W * δ) (by positivity) fun j hj => by
      rw [hrise, hW, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i j hj) (w0 i)
    have hx := M.to_bounds n d1 d2
    set x : Fin (n + 1 + 1) → ℝ :=
      Fin.cons (∫ ω, D ω ^ 2 ∂P) fun j : Fin (n + 1) => M.miss D (tick n j) with hx'
    have h6 := w2 (fun i => up i x) ⟨x, hx, fun i => le_rfl⟩
    have h7 : ∑ i, w i * up i x = p.val 0 * m +
        ∑ j ∈ Finset.range (n + 1), p.rise n j * M.miss D (tick n j) := by
      simp only [up, mul_add, Finset.sum_add_distrib]
      congr 1
      · change _ = (∑ i, w i * (k i).val 0) * m
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp [hx', hm, mul_assoc]
      · rw [Finset.sum_range]
        simp_rw [hrise, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        simp [hx', mul_assoc]
    have h8 : ∑ i, w i * (c * (k i).budget + ε) = c * p.budget + W * ε := by
      rw [hb, hW, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h7, h8] at h6
    have h9 : W * δ * m ≤ W * (ε / 4) := by
      rw [← hδR, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmR hδ0.le) hW0.le
    have h10 := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / 4)) hW0.le
    have h11 : 0 < W * ε := by positivity
    linarith
  obtain ⟨x, hx, hxv⟩ := hmem
  obtain ⟨D, d1, d2, d3, d4⟩ := M.of_bounds hx
  refine ⟨D, d1, d2, fun i => (M.cost_le (k i) d1.sq n).trans (le_trans ?_ (hxv i))⟩
  refine add_le_add (mul_le_mul_of_nonneg_left d3 ((k i).pos 0).le) ?_
  rw [Finset.sum_range]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (d4 j) ((k i).rise_nonneg _ _)

end

end Band
