import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The analytic propagation of errors in (6). The inputs are the local absolute-error
inequalities on the common part of two field recursions. The tree certificate lists
every stopped depth with multiplicity. A vertex at which the two recursions terminate
in agreement is represented by a node with no children and hence no charged stops.
-/

namespace CubicLimit

open Filter Topology
noncomputable section

/-- At depth k the two errors are H (effective field) and D (field derivative).
B stands for bK, C for the high-temperature susceptibility bound. -/
inductive StopTree (t C B : ℝ) : ℕ → ℝ → ℝ → List ℕ → Prop where
  | stop {k : ℕ} {H D : ℝ} (hH : H ≤ 2 * B) (hD : D ≤ 2 * C) :
      StopTree t C B k H D [k]
  | node {n k : ℕ} {H D : ℝ} {h d : Fin n → ℝ} {leaves : Fin n → List ℕ}
      (children : ∀ i, StopTree t C B (k + 1) (h i) (d i) (leaves i))
      (hH : H ≤ t * ∑ i, h i)
      (hD : D ≤ t * ∑ i, (d i + 2 * C * h i)) :
      StopTree t C B k H D (List.ofFn leaves).flatten

/-- The derivative contribution from one stopped path. -/
def stopCost (t C B : ℝ) (k : ℕ) : ℝ :=
  2 * C * (1 + 2 * B * k) * t ^ k

variable {t C B H D : ℝ} {leaves : List ℕ}

/-- For a signed field or derivative discrepancy, charge its absolute value. -/
theorem StopTree.endpoint {k : ℕ} {x y dx dy : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hdx : |dx| ≤ C) (hdy : |dy| ≤ C) :
    StopTree t C B k |x - y| |dx - dy| [k] := by
  apply StopTree.stop
  · rw [two_mul]
    exact (abs_sub x y).trans (add_le_add hx hy)
  · rw [two_mul]
    exact (abs_sub dx dy).trans (add_le_add hdx hdy)

/-- Building an interior node from the two field recursions, with equal shifts
and child order. The hypotheses on g and p express the Lipschitz bounds for the
message and its derivative. Only one side's child derivative bound is needed. -/
theorem StopTree.responses {n k : ℕ} {h h' d d' : Fin n → ℝ} {parts : Fin n → List ℕ}
    (children : ∀ i, StopTree t C B (k + 1) |h i - h' i| |d i - d' i| (parts i))
    (g p : ℝ → ℝ) (s : ℝ) (ht : 0 ≤ t) (hd : ∀ i, |d' i| ≤ C)
    (hg : ∀ x y, |g x - g y| ≤ t * |x - y|)
    (hp : ∀ x, |p x| ≤ t)
    (hl : ∀ x y, |p x - p y| ≤ 2 * t * |x - y|) :
    StopTree t C B k
      |(s + ∑ i, g (h i)) - (s + ∑ i, g (h' i))|
      |(1 + ∑ i, p (h i) * d i) - (1 + ∑ i, p (h' i) * d' i)|
      (List.ofFn parts).flatten := by
  apply StopTree.node children
  · rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hg _ _)
  · rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    calc
      _ = |p (h i) * (d i - d' i) + (p (h i) - p (h' i)) * d' i| := by
        congr 1
        ring
      _ ≤ |p (h i) * (d i - d' i)| + |(p (h i) - p (h' i)) * d' i| := abs_add_le _ _
      _ ≤ t * |d i - d' i| + (2 * t * |h i - h' i|) * C := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hp _) (abs_nonneg _))
          (mul_le_mul (hl _ _) (hd i) (abs_nonneg _) (by positivity))
      _ = _ := by ring

/-- The coefficient of H must increase by exactly 2C on each step. -/
theorem StopTree.propagate {k : ℕ}
    (tree : StopTree t C B k H D leaves) (ht : 0 ≤ t) (hC : 0 ≤ C) :
    t ^ k * (D + 2 * C * k * H) ≤ (leaves.map (stopCost t C B)).sum := by
  induction tree with
  | @stop k H D hH hD =>
    calc
      _ ≤ t ^ k * (2 * C + 2 * C * k * (2 * B)) := by gcongr
      _ = _ := by simp [stopCost]; ring
  | @node n k H D h d parts _ hH hD ih =>
    rw [List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    calc
      _ ≤ t ^ k * (t * ∑ i, (d i + 2 * C * h i) +
          2 * C * k * (t * ∑ i, h i)) := by gcongr
      _ = ∑ i, t ^ (k + 1) * (d i + 2 * C * ((k + 1 : ℕ) : ℝ) * h i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => ih i

/-- Sum of contributions at the root, with arbitrary finite branching. -/
theorem StopTree.root (tree : StopTree t C B 0 H D leaves) (ht : 0 ≤ t) (hC : 0 ≤ C) :
    D ≤ (leaves.map (stopCost t C B)).sum := by
  simpa using tree.propagate ht hC

/-- The charge for all unexplored paths at depth J tends to zero. The first
factor b/(b-1) allows b choices at the root and b-1 thereafter. -/
theorem stop_remainder {b : ℝ} (hb : 1 < b) (ht : 0 ≤ t) (hr : (b - 1) * t < 1)
    (C B : ℝ) :
    Tendsto (fun J : ℕ => b / (b - 1) * (b - 1) ^ J * stopCost t C B J)
      atTop (𝓝 0) := by
  have h0 := mul_nonneg (sub_nonneg.mpr hb.le) ht
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hr).add
    ((tendsto_self_mul_const_pow_of_lt_one h0 hr).const_mul (2 * B))
  have g := h.const_mul (b / (b - 1) * (2 * C))
  simp only [mul_zero, add_zero] at g
  apply g.congr'
  filter_upwards with j
  simp only [stopCost, mul_pow]
  ring

/-- A combinatorial input. The first term counts paths stopped at the cutoff J.
In the rest, j denotes the stem length and l+1 the length of the changed return.
The estimate is required for every nonnegative depth weight. -/
def StopCount (b : ℝ) (a : ℕ → ℕ) (J : ℕ) (depths : List ℕ) : Prop :=
  ∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) →
    (depths.map f).sum ≤ b / (b - 1) * (b - 1) ^ J * f J +
    ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J,
      b / (b - 1) * (b - 1) ^ j * a (l + 1) * f (j + l)

/-- Summing the linear factor arising from the derivative comparison. -/
theorem stem_series {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * r ^ j) (1 / (1 - r) ^ 2) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_lt_one h0 h1)
  have he : r / (1 - r) ^ 2 + (1 - r)⁻¹ = 1 / (1 - r) ^ 2 := by
    have := sub_pos.mpr h1
    field_simp
    ring
  rw [he] at h
  exact h.congr_fun fun j => by ring

/-- Separate one contribution into a stem and a cycle term. -/
theorem stop_term {b : ℝ} (hb : 1 < b) (ht : 0 < t) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (j l A : ℕ) :
    b / (b - 1) * (b - 1) ^ j * A * stopCost t C B (j + l) ≤
    (2 * C * (1 + 2 * B) * b / (b - 1) / t) *
      (((j : ℝ) + 1) * ((b - 1) * t) ^ j) *
      (((l : ℝ) + 1) * A * t ^ (l + 1)) := by
  have hb' : 0 < b - 1 := sub_pos.mpr hb
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hsep : 1 + 2 * B * ((j + l : ℕ) : ℝ) ≤
      (1 + 2 * B) * ((j : ℝ) + 1) * ((l : ℝ) + 1) := by
    rw [Nat.cast_add, ← sub_nonneg]
    ring_nf
    positivity
  unfold stopCost
  calc
    _ ≤ b / (b - 1) * (b - 1) ^ j * A *
        (2 * C * ((1 + 2 * B) * ((j : ℝ) + 1) * ((l : ℝ) + 1)) * t ^ (j + l)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsep (by positivity))
        (by positivity)) (by positivity)
    _ = _ := by
      rw [pow_add, pow_succ, mul_pow]
      field_simp

/-- Finite-depth form of (6), prior to bounding the two series. -/
theorem StopTree.counted {b : ℝ} {a : ℕ → ℕ} {J : ℕ}
    (tree : StopTree t C B 0 H D leaves) (hc : StopCount b a J leaves)
    (hb : 1 < b) (ht : 0 < t) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    D ≤ b / (b - 1) * (b - 1) ^ J * stopCost t C B J +
      2 * C * (1 + 2 * B) * b / (b - 1) / t *
      (∑ j ∈ Finset.range J, ((j : ℝ) + 1) * ((b - 1) * t) ^ j) *
      (∑ l ∈ Finset.range J, ((l : ℝ) + 1) * a (l + 1) * t ^ (l + 1)) := by
  refine (tree.root ht.le hC).trans ((hc _ (fun k => by unfold stopCost; positivity)).trans ?_)
  apply add_le_add_right
  conv_rhs =>
    lhs
    rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => stop_term hb ht hC hB j l _

/-- The constant in (6) after exhaustion. The two graph-specific inputs are
the local inequalities encoded by StopTree and the counting bound StopCount.
The cycle series hypothesis specifies its actual sum. -/
theorem stop_bound {b W : ℝ} {a : ℕ → ℕ} {errors : ℕ → ℝ}
    (hb : 1 < b) (ht : 0 < t) (hC : 0 ≤ C) (hB : 0 ≤ B) (hr : (b - 1) * t < 1)
    (trees : ∀ J, ∃ H depths, StopTree t C B 0 H (errors J) depths ∧ StopCount b a J depths)
    (hlim : Tendsto errors atTop (𝓝 D))
    (cycles : HasSum (fun l : ℕ => (l : ℝ) * a l * t ^ l) W) :
    D ≤ 2 * C * (1 + 2 * B) * b / ((b - 1) * (1 - (b - 1) * t) ^ 2) * (1 / t) * W := by
  have hs := stem_series (mul_nonneg (sub_nonneg.mpr hb.le) ht.le) hr
  have hw : HasSum (fun l : ℕ => ((l : ℝ) + 1) * a (l + 1) * t ^ (l + 1)) W := by
    simpa using (hasSum_nat_add_iff' 1).mpr cycles
  have right := (stop_remainder hb ht.le hr C B).add
    ((hs.tendsto_sum_nat.const_mul (2 * C * (1 + 2 * B) * b / (b - 1) / t)).mul
      hw.tendsto_sum_nat)
  have bound := le_of_tendsto_of_tendsto' hlim right fun J => by
    obtain ⟨H, depths, tree, count⟩ := trees J
    exact tree.counted count hb ht hC hB
  refine bound.trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv, zero_add]
  ring

open Real

/-- Written as a difference of logarithms, since both coshes are positive. -/
def fieldMessage (K x : ℝ) : ℝ := (log (cosh (x + K)) - log (cosh (x - K))) / 2

def fieldSlope (K x : ℝ) : ℝ :=
  sinh (2 * K) / (cosh (x + K) * cosh (x - K)) / 2

theorem fieldMessage_deriv (K x : ℝ) :
    HasDerivAt (fieldMessage K) (fieldSlope K x) x := by
  have ha := cosh_pos (x + K)
  have hb := cosh_pos (x - K)
  have da := ((hasDerivAt_id' x).add_const K).cosh.log ha.ne'
  have db := ((hasDerivAt_id' x).sub_const K).cosh.log hb.ne'
  have h : sinh (2 * K) = sinh (x + K) * cosh (x - K) - cosh (x + K) * sinh (x - K) := by
    rw [← sinh_sub, show x + K - (x - K) = 2 * K by ring]
  convert (da.sub db).div_const 2 using 1
  unfold fieldSlope
  rw [h]
  field_simp

theorem fieldSlope_deriv (K x : ℝ) :
    HasDerivAt (fieldSlope K)
      (-(fieldSlope K x) * (tanh (x + K) + tanh (x - K))) x := by
  have ha := cosh_pos (x + K)
  have hb := cosh_pos (x - K)
  have da := ((hasDerivAt_id' x).add_const K).cosh
  have db := ((hasDerivAt_id' x).sub_const K).cosh
  have dc := hasDerivAt_const x (sinh (2 * K))
  convert (dc.div (da.mul db) (mul_pos ha hb).ne').div_const 2 using 1
  unfold fieldSlope
  simp only [Pi.mul_apply]
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp
  ring

theorem fieldSlope_bound {K : ℝ} (hK : 0 ≤ K) (x : ℝ) :
    |fieldSlope K x| ≤ tanh K := by
  have hk := cosh_pos K
  have hn := sinh_nonneg_iff.mpr hK
  have e : cosh (x + K) * cosh (x - K) = cosh K ^ 2 + sinh x ^ 2 := by
    rw [cosh_add, cosh_sub]
    calc
      _ = cosh x ^ 2 * cosh K ^ 2 - sinh x ^ 2 * sinh K ^ 2 := by ring
      _ = _ := by rw [cosh_sq x, cosh_sq K]; ring
  unfold fieldSlope
  rw [e, sinh_two_mul, tanh_eq_sinh_div_cosh, abs_of_nonneg (by positivity)]
  field_simp
  nlinarith [mul_nonneg hn (sq_nonneg (sinh x))]

private theorem global_mvt {g p : ℝ → ℝ} {M : ℝ}
    (dg : ∀ x, HasDerivAt g (p x) x) (bd : ∀ x, |p x| ≤ M) (x y : ℝ) :
    |g x - g y| ≤ M * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := p)
      (fun z _ => (dg z).hasDerivWithinAt)
      (fun z _ => (Real.norm_eq_abs _).trans_le (bd z)) convex_univ
      (Set.mem_univ y) (Set.mem_univ x)

theorem fieldMessage_lipschitz {K : ℝ} (hK : 0 ≤ K) (x y : ℝ) :
    |fieldMessage K x - fieldMessage K y| ≤ tanh K * |x - y| :=
  global_mvt (fieldMessage_deriv K) (fieldSlope_bound hK) x y

theorem fieldSlope_lipschitz {K : ℝ} (hK : 0 ≤ K) (x y : ℝ) :
    |fieldSlope K x - fieldSlope K y| ≤ 2 * tanh K * |x - y| := by
  refine global_mvt (p := fun z => -(fieldSlope K z) * (tanh (z + K) + tanh (z - K)))
    (fieldSlope_deriv K) (fun z => ?_) x y
  have hp := fieldSlope_bound hK z
  have hs : |tanh (z + K) + tanh (z - K)| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    linarith [abs_tanh_lt_one (z + K), abs_tanh_lt_one (z - K)]
  rw [abs_mul, abs_neg, mul_comm 2]
  exact mul_le_mul hp hs (abs_nonneg _) ((abs_nonneg _).trans hp)

/-- Identity with the log-ratio formula in the manuscript. -/
theorem fieldMessage_eq_ratio (K x : ℝ) :
    fieldMessage K x = log (cosh (x + K) / cosh (x - K)) / 2 := by
  rw [Real.log_div (cosh_pos _).ne' (cosh_pos _).ne']
  rfl

/-- Each real child field contributes a message of absolute value at most K. -/
theorem fieldMessage_bound {K : ℝ} (hK : 0 ≤ K) (x : ℝ) :
    |fieldMessage K x| ≤ K := by
  have hd : ∀ z, HasDerivAt (fun y => log (cosh y)) (tanh z) z := by
    intro z
    rw [tanh_eq_sinh_div_cosh]
    exact (hasDerivAt_cosh z).log (cosh_pos z).ne'
  have h := global_mvt (g := fun y => log (cosh y)) (p := tanh) hd
    (fun z => (abs_tanh_lt_one z).le) (x + K) (x - K)
  rw [one_mul, show x + K - (x - K) = 2 * K by ring,
    abs_of_nonneg (show 0 ≤ 2 * K by positivity)] at h
  unfold fieldMessage
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith

/-- Differentiate a node with any fixed inherited shift and any finite list of
children. The original field occurs once, yielding the initial 1. -/
theorem fieldNode_deriv {n : ℕ} (K shift x : ℝ) {u : Fin n → ℝ → ℝ}
    {d : Fin n → ℝ} (hu : ∀ i, HasDerivAt (u i) (d i) x) :
    HasDerivAt (fun y => y + shift + ∑ i, fieldMessage K (u i y))
      (1 + ∑ i, fieldSlope K (u i x) * d i) x := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i => fieldMessage K ∘ u i) (A' := fun i => fieldSlope K (u i x) * d i)
    (fun i _ => (fieldMessage_deriv K (u i x)).comp x (hu i))
  exact ((hasDerivAt_id' x).add_const shift).add h

/-- The specialization of the interior-node estimate to the Ising interaction. -/
theorem StopTree.ising {n k : ℕ} {K : ℝ} {h h' d d' : Fin n → ℝ}
    {parts : Fin n → List ℕ}
    (children : ∀ i, StopTree (tanh K) C B (k + 1) |h i - h' i| |d i - d' i| (parts i))
    (s : ℝ) (hK : 0 ≤ K) (hd : ∀ i, |d' i| ≤ C) :
    StopTree (tanh K) C B k
      |(s + ∑ i, fieldMessage K (h i)) - (s + ∑ i, fieldMessage K (h' i))|
      |(1 + ∑ i, fieldSlope K (h i) * d i) - (1 + ∑ i, fieldSlope K (h' i) * d' i)|
      (List.ofFn parts).flatten :=
  StopTree.responses children (fieldMessage K) (fieldSlope K) s
    ((abs_nonneg _).trans (fieldSlope_bound hK 0)) hd (fieldMessage_lipschitz hK)
    (fieldSlope_bound hK) (fieldSlope_lipschitz hK)

end
end CubicLimit
