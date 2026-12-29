import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open Set Filter Topology
open scoped BigOperators

/-!
# Path comparison

The differential comparison is integrated via a compact minimum of a family of
scalar barriers. No derivative of a minimizer and no regularity of its choice
are needed. The square-root cost is obtained by weighting by the *final*
losses. Zero weights are handled by monotonicity on the closed interval.
-/
namespace CubicLimit.Path

private theorem left_min {f : ℝ → ℝ} {a t : ℝ}
    (hd : HasDerivAt f a t) (h : ∀ᶠ s in 𝓝[<] t, f t ≤ f s) : a ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [h, self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs)
    (sub_nonpos.mpr (le_of_lt (show s < t from hst)))

private theorem loss_mono {d r : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt d (r t) t)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ r t) : MonotoneOn d (Icc 0 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := r) (convex_Icc 0 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hr t (interior_subset ht))

private theorem zero_cost {d : ℝ → ℝ} {r t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (hd : HasDerivAt d r t)
    (hm : MonotoneOn d (Icc 0 1)) (h : d 1 = d 0) : r ≤ 0 := by
  apply left_min hd
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1),
    self_mem_nhdsWithin] with s hs hst
  have hs' : s ∈ Icc (0:ℝ) 1 :=
    ⟨le_of_lt hs, (le_of_lt (show s < t from hst)).trans ht.2⟩
  exact (hm (Ioc_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) ht.2).trans
    (h.le.trans (hm (left_mem_Icc.mpr zero_le_one) hs' hs'.1))

private theorem weighted {ι : Type*} (s : Finset ι) (r w : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∀ i ∈ s, w i = 0 → r i = 0) :
    (∑ i ∈ s, Real.sqrt (r i)) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, r i / w i := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s hw
    (fun i hi => div_nonneg (hr i hi) (hw i hi))
  intro i hi
  rw [Real.sq_sqrt (hr i hi)]
  by_cases h : w i = 0
  · simp [hz i hi h]
  · rw [mul_div_cancel₀ _ h]

private theorem weighted_final {x : ℝ} (hx : 0 ≤ x) :
    x / Real.sqrt x = Real.sqrt x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  · rw [div_eq_iff (Real.sqrt_pos.mpr h).ne', ← sq, Real.sq_sqrt hx]

private theorem barrier {ι : Type*} [Fintype ι] (k : ι)
    (d r : ι → ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (h0 : ∀ i, d i 0 = 0) (hm : ∀ i, MonotoneOn (d i) (Icc 0 1))
    (hd : ∀ i t, t ∈ Icc (0:ℝ) 1 → HasDerivAt (d i) (r i t) t)
    (W R : ℝ → ℝ) (hW : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt W (R t) t)
    (hR : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ R t)
    (hb : ∀ i t, t ∈ Ioc (0:ℝ) 1 → 0 ≤ A - d i t →
      (∀ j, A - d i t ≤ max (A - d j t) 0) → (A - d i t)^2 * r i t ≤ R t) :
    A^3 + 3 * W 0 ≤ (max (A - d k 1) 0)^3 + 3 * W 1 := by
  by_contra! h
  obtain ⟨ε, hε, hgap⟩ := exists_between (sub_pos.mpr h)
  let F : ι → ℝ → ℝ := fun i t => max (A - d i t) 0 ^ 3 + (3 * W t + ε * t)
  have hc : ∀ i, ContinuousOn (F i) (Icc 0 1) := by
    intro i t ht
    have c1 : ContinuousAt (fun x => max (A - d i x) 0) t :=
      (continuousAt_const.sub (hd i t ht).continuousAt).max continuousAt_const
    have c2 : ContinuousAt (fun x => 3 * W x + ε * x) t :=
      (continuousAt_const.mul (hW t ht).continuousAt).add (continuousAt_const.mul (continuousAt_id' t))
    exact ((c1.pow 3).add c2).continuousWithinAt
  choose T hT hmin using fun i => isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) (hc i)
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun i => F i (T i))
    ⟨k, Finset.mem_univ _⟩
  let t := T i
  have hleast (j : ι) (s : ℝ) (hs : s ∈ Icc 0 1) : F i t ≤ F j s :=
    (hi j (Finset.mem_univ _)).trans (hmin j hs)
  have ht : t ∈ Icc (0:ℝ) 1 := hT _
  have ht' : t ∈ Ioc (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩
    intro hz
    have hh := hleast k 1 (right_mem_Icc.mpr zero_le_one)
    rw [← hz] at hh
    simp only [F, h0, sub_zero, max_eq_left hA, mul_zero, add_zero, mul_one] at hh
    linarith
  have hleft : ∀ᶠ s in 𝓝[<] t, s ∈ Icc (0:ℝ) 1 ∧ s ≤ t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht'.1),
      self_mem_nhdsWithin] with s hs hst
    have hl := le_of_lt (show s < t from hst)
    exact ⟨⟨le_of_lt hs, hl.trans ht.2⟩, hl⟩
  have haux := ((hW t ht).const_mul 3).fun_add ((hasDerivAt_id' t).const_mul ε)
  rcases le_or_gt 0 (A - d i t) with ha|ha
  · have hact (j : ι) : A - d i t ≤ max (A - d j t) 0 := by
      have hh := hleast j t ht
      simp only [F, max_eq_left ha, add_le_add_iff_right] at hh
      exact (show Odd 3 by decide).strictMono_pow.le_iff_le.mp hh
    have hder := (((hd i t ht).const_sub A).pow 3).fun_add haux
    have hn := left_min hder (by
      filter_upwards [hleft] with s hs
      have hs' : 0 ≤ A - d i s := ha.trans (sub_le_sub_left (hm i hs.1 ht hs.2) A)
      have hh := hleast i s hs.1
      simp only [F, max_eq_left ha, max_eq_left hs'] at hh
      exact hh)
    norm_num at hn
    linarith [hb i t ht' ha hact]
  · have hn := left_min haux (by
      have he := ((hd i t ht).const_sub A).continuousAt.eventually (gt_mem_nhds ha)
      filter_upwards [hleft, he.filter_mono nhdsWithin_le_nhds] with s hs hs'
      have hl : A - d i s ≤ 0 := le_of_lt hs'
      have hh := hleast i s hs.1
      simpa only [F, max_eq_right ha.le, max_eq_right hl, add_le_add_iff_left] using hh)
    linarith [hR t ht']


/-- Integrate a simultaneous square-root rate bound for finitely many losses.
The finite sum is indexed by edge occurrences. The map `edge` need not
be injective, so repeated edges present no problem. -/
theorem interpolate {ι κ : Type*} [Fintype ι] (k : ι) (s : Finset κ)
    (edge : κ → ι) (d r : ι → ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (h0 : ∀ i, d i 0 = 0)
    (hd : ∀ i t, t ∈ Icc (0:ℝ) 1 → HasDerivAt (d i) (r i t) t)
    (hr : ∀ i t, t ∈ Icc (0:ℝ) 1 → 0 ≤ r i t)
    (hb : ∀ i t, t ∈ Ioc (0:ℝ) 1 → ∀ μ : ℝ, 0 ≤ μ →
      (∀ j, μ ≤ max (A - d j t) 0) →
      μ^2 * r i t ≤ (∑ e ∈ s, Real.sqrt (r (edge e) t))^2) :
    A^3 - (max (A - d k 1) 0)^3 ≤ 3 * (∑ e ∈ s, Real.sqrt (d (edge e) 1))^2 := by
  let w := fun e => Real.sqrt (d (edge e) 1)
  let S := ∑ e ∈ s, w e
  let W := fun t => S * ∑ e ∈ s, d (edge e) t / w e
  let R := fun t => S * ∑ e ∈ s, r (edge e) t / w e
  have hm (i : ι) := loss_mono (hd i) (hr i)
  have he (i : ι) : 0 ≤ d i 1 := (h0 i).ge.trans
    (hm i (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
  have hw (e : κ) : 0 ≤ w e := Real.sqrt_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun e _ => hw e
  have hW (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt W (R t) t :=
    HasDerivAt.const_mul S <| HasDerivAt.fun_sum
      (A := fun e x => d (edge e) x / w e)
      (fun e _ => (hd (edge e) t ht).div_const (w e))
  have hR (t : ℝ) (ht : t ∈ Ioc 0 1) : 0 ≤ R t :=
    mul_nonneg hS <| Finset.sum_nonneg fun e _ =>
      div_nonneg (hr _ t (Ioc_subset_Icc_self ht)) (hw e)
  have h := barrier k d r A hA h0 hm hd W R hW hR (by
    intro i t ht ha hact
    have ht' := Ioc_subset_Icc_self ht
    apply (hb i t ht _ ha hact).trans
    apply weighted s (fun e => r (edge e) t) w (fun e _ => hr _ t ht') (fun e _ => hw e)
    intro e _ hz
    have hz' : d (edge e) 1 = d (edge e) 0 := by
      rw [h0, ← Real.sq_sqrt (he (edge e))]
      exact pow_eq_zero_of_le (by decide : 1 ≤ 2) (by simpa only [pow_one] using hz)
    exact le_antisymm (zero_cost ht (hd _ t ht') (hm _) hz') (hr _ t ht'))
  have h1 : W 1 = S^2 := by
    rw [sq]
    exact congrArg (S * ·) (Finset.sum_congr rfl fun e _ => weighted_final (he (edge e)))
  have hz : W 0 = 0 := by simp [W, h0]
  rw [h1, hz] at h
  change _ ≤ 3 * S ^ 2
  linarith


/-- The finite Minkowski step, squared to avoid an extra outer root. -/
theorem sum_squares {β κ : Type*} [Fintype β] (s : Finset κ)
    (r : κ → β → ℝ) (hr : ∀ i b, 0 ≤ r i b) :
    (∑ b, (∑ i ∈ s, Real.sqrt (r i b))^2) ≤ (∑ i ∈ s, Real.sqrt (∑ b, r i b))^2 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => Real.sum_sqrt_mul_sqrt_le _ (hr j) (hr i)

/-- Any two sites on a finite walk are at most the length of the walk apart. -/
private theorem along {ι E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (z : ℕ → ι) (visit : ∀ i, ∃ l ≤ n, z l = i) (w : ι → E) (x y : ι) :
    dist (w x) (w y) ≤ ∑ j ∈ Finset.range n, dist (w (z j)) (w (z (j+1))) := by
  obtain ⟨i, hi, rfl⟩ := visit x
  obtain ⟨j, hj, rfl⟩ := visit y
  have h (u v : ℕ) (huv : u ≤ v) (hv : v ≤ n) :
      dist (w (z u)) (w (z v)) ≤ ∑ j ∈ Finset.range n, dist (w (z j)) (w (z (j+1))) := by
    refine (dist_le_Ico_sum_dist (fun k => w (z k)) huv).trans ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun k hk => Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hv)
    · exact fun _ _ _ => dist_nonneg
  rcases le_total i j with hij|hji
  · exact h i j hij hj
  · rw [dist_comm]
    exact h j i hji hi

/-- A single bond's rate. The coupling weight may be absorbed into `p`
as its square root, or into the distance as a common scale. -/
theorem one_bond {ι E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (z : ℕ → ι) (visit : ∀ i, ∃ l ≤ n, z l = i)
    (D : ι → ι → ℝ) (w : ι → E) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hD : ∀ i j, D i j = p i * p j * dist (w i) (w j) ^ 2)
    (μ : ℝ) (hμ : 0 ≤ μ) (hc : ∀ i j, μ * p j ≤ p i) (x y : ι) :
    μ * Real.sqrt (D x y) ≤ ∑ j ∈ Finset.range n, Real.sqrt (D (z j) (z (j+1))) := by
  have root (i j : ι) : Real.sqrt (D i j) =
      Real.sqrt (p i * p j) * dist (w i) (w j) := by
    rw [hD, Real.sqrt_mul (mul_nonneg (hp i) (hp j)), Real.sqrt_sq dist_nonneg]
  rw [root, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (along z visit w x y)
    (mul_nonneg hμ (Real.sqrt_nonneg _))).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [root]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [← Real.sqrt_sq hμ, ← Real.sqrt_mul (sq_nonneg μ)]
  apply Real.sqrt_le_sqrt
  rw [show μ ^ 2 * (p x * p y) = (μ * p x) * (μ * p y) by ring]
  exact mul_le_mul (hc _ _) (hc _ _) (mul_nonneg hμ (hp _)) (hp _)


open scoped MatrixOrder
open Matrix

/-- The signed-field Hessian condition. In the application `D` is the
bond covariance, and `U` and `V` are correlations to its endpoints. -/
def HessianBound {ι : Type*} (D : ι → ι → ℝ) (U V : ι → ℝ) : Prop :=
  (Matrix.of fun i j => U i * V j + V i * U j - D i j).PosSemidef

private theorem complete_square {ι : Type*} [Fintype ι] (D : ι → ι → ℝ) (U V : ι → ℝ)
    (h : HessianBound D U V) :
    (Matrix.of fun i j => 2 * ((U i + V i)/2) * ((U j + V j)/2) - D i j).PosSemidef := by
  let q := fun i => (U i - V i) / 2
  have hq := Matrix.posSemidef_vecMulVec_self_star q
  unfold HessianBound at h
  convert h.add (hq.add hq) using 1
  ext i j
  simp [q, Matrix.vecMulVec_apply]
  ring

/-- Normalize a Gram factorization. The vector assigned to a zero row can
be zero because the corresponding distance is multiplied by a zero factor. -/
theorem gram_distance {ι : Type*} [Fintype ι] (D : ι → ι → ℝ) (U V : ι → ℝ)
    (h : HessianBound D U V) (hdiag : ∀ i, D i i = 0) :
    ∃ w : ι → EuclideanSpace ℝ ι, ∀ i j,
      D i j = ((U i + V i)/2) * ((U j + V j)/2) * dist (w i) (w j) ^ 2 := by
  classical
  let p := fun i => (U i + V i) / 2
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (complete_square D U V h).nonneg
  let v : ι → EuclideanSpace ℝ ι := fun i => WithLp.toLp 2 (B.transpose i)
  have hv (i j : ι) : inner ℝ (v i) (v j) = 2 * p i * p j - D i j := by
    exact (inner_matrix_col_col B B i j).trans (congrArg (fun M => M i j) hB.symm)
  let c := fun i => Real.sqrt 2 * p i
  let w := fun i => (c i)⁻¹ • v i
  have hvw (i : ι) : c i • w i = v i := by
    by_cases hz : p i = 0
    · have hzero : v i = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        rw [hv, hz, hdiag]
        ring
      simp [w,hzero]
    · have hc : c i ≠ 0 := mul_ne_zero (by positivity) hz
      exact smul_inv_smul₀ hc _

  have hw (i j : ι) : 2 * p i * p j * inner ℝ (w i) (w j) =
      2 * p i * p j - D i j := by
    rw [← hv, ← hvw i, ← hvw j, real_inner_smul_left _ _ (c i),
      real_inner_smul_right _ _ (c j), ← mul_assoc, show c i * c j = 2 * p i * p j by
        dsimp only [c]
        rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_assoc]]
  have hn (i : ι) (hi : p i ≠ 0) : ‖w i‖ ^ 2 = 1 := by
    have hh := hw i i
    rw [hdiag, sub_zero, real_inner_self_eq_norm_sq] at hh
    exact mul_left_cancel₀ (show 2 * p i * p i ≠ 0 by positivity) (hh.trans (mul_one _).symm)
  refine ⟨w, fun i j => ?_⟩
  change D i j = p i * p j * dist (w i) (w j) ^ 2
  have hh := hw i j
  by_cases hi : p i = 0
  · rw [hi] at hh ⊢
    linarith
  by_cases hj : p j = 0
  · rw [hj] at hh ⊢
    linarith
  rw [dist_eq_norm, norm_sub_sq_real, hn i hi, hn j hj]
  linarith


/-- Explicit analytic inputs for finite, nested, zero-field systems. `ι`
indexes sites visited by the walk, `β` indexes physical bonds, and `weight`
is the nonnegative decrease in each coupling. Time runs from strong to weak.
No compatibility of Gram factorizations at different times is assumed. -/
structure Interpolation (ι β : Type*) [Fintype β] where
  G : ℝ → ι → ι → ℝ
  D : ℝ → β → ι → ι → ℝ
  U : ℝ → β → ι → ℝ
  V : ℝ → β → ι → ℝ
  weight : β → ℝ
  weight_nonneg : ∀ b, 0 ≤ weight b
  nonneg : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, 0 ≤ G t i j
  U_nonneg : ∀ t ∈ Icc (0:ℝ) 1, ∀ b i, 0 ≤ U t b i
  V_nonneg : ∀ t ∈ Icc (0:ℝ) 1, ∀ b i, 0 ≤ V t b i
  U_gks : ∀ t ∈ Icc (0:ℝ) 1, ∀ b i j, G t i j * U t b j ≤ U t b i
  V_gks : ∀ t ∈ Icc (0:ℝ) 1, ∀ b i j, G t i j * V t b j ≤ V t b i
  hessian : ∀ t ∈ Icc (0:ℝ) 1, ∀ b, HessianBound (D t b) (U t b) (V t b)
  diag : ∀ t ∈ Icc (0:ℝ) 1, ∀ b i, D t b i i = 0
  deriv : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, HasDerivAt (fun s => G s i j)
    (-(∑ b, weight b * D t b i j)) t

variable {ι β : Type*} [Fintype ι] [Fintype β] (P : Interpolation ι β)

private theorem rate_nonneg (t : ℝ) (ht : t ∈ Icc 0 1) (b : β) (i j : ι) :
    0 ≤ P.weight b * P.D t b i j := by
  obtain ⟨_, hw⟩ := gram_distance _ _ _ (P.hessian t ht b) (P.diag t ht b)
  rw [hw]
  have hp (k : ι) := add_nonneg (P.U_nonneg t ht b k) (P.V_nonneg t ht b k)
  exact mul_nonneg (P.weight_nonneg b) (mul_nonneg
    (mul_nonneg (div_nonneg (hp i) (by norm_num)) (div_nonneg (hp j) (by norm_num))) (sq_nonneg _))

private theorem bond_step {n : ℕ} (z : ℕ → ι) (visit : ∀ i, ∃ l ≤ n, z l = i)
    (t : ℝ) (ht : t ∈ Icc 0 1) (μ : ℝ) (hμ : 0 ≤ μ) (hc : ∀ i j, μ ≤ P.G t i j)
    (x y : ι) (b : β) :
    μ ^ 2 * (P.weight b * P.D t b x y) ≤
      (∑ e ∈ Finset.range n, Real.sqrt (P.weight b * P.D t b (z e) (z (e+1)))) ^ 2 := by
  obtain ⟨w, hw⟩ := gram_distance _ _ _ (P.hessian t ht b) (P.diag t ht b)
  let p := fun i => (P.U t b i + P.V t b i) / 2
  have hp (i : ι) : 0 ≤ p i :=
    div_nonneg (add_nonneg (P.U_nonneg t ht b i) (P.V_nonneg t ht b i)) (by norm_num)
  have hc' (i j : ι) : μ * p j ≤ p i := by
    refine (mul_le_mul_of_nonneg_right (hc i j) (hp j)).trans ?_
    dsimp only [p]
    linarith [P.U_gks t ht b i j, P.V_gks t ht b i j]
  have h := mul_le_mul_of_nonneg_left (one_bond z visit (P.D t b) w p hp hw μ hμ hc' x y)
    (Real.sqrt_nonneg (P.weight b))
  rw [← mul_assoc, mul_comm _ μ, mul_assoc, ← Real.sqrt_mul (P.weight_nonneg b),
    Finset.mul_sum] at h
  simp_rw [← Real.sqrt_mul (P.weight_nonneg b)] at h
  have hsq := pow_le_pow_left₀ (mul_nonneg hμ (Real.sqrt_nonneg _)) h 2
  rwa [mul_pow, Real.sq_sqrt (rate_nonneg P t ht b x y)] at hsq


/-- The absolute loss bound for any two visited sites. Taking a pair with
maximal loss yields the simultaneous inequality of the path audit. -/
theorem path_loss {n : ℕ} (z : ℕ → ι) (visit : ∀ i, ∃ l ≤ n, z l = i)
    (A : ℝ) (hA : 0 ≤ A) (hinit : ∀ i j, A ≤ P.G 0 i j) (x y : ι) :
    A^3 - (max (A - (P.G 0 x y - P.G 1 x y)) 0)^3 ≤
      3 * (∑ e ∈ Finset.range n, Real.sqrt
          (P.G 0 (z e) (z (e+1)) - P.G 1 (z e) (z (e+1))))^2 := by
  let d := fun (i : ι × ι) (t : ℝ) => P.G 0 i.1 i.2 - P.G t i.1 i.2
  let r := fun (i : ι × ι) (t : ℝ) => ∑ b, P.weight b * P.D t b i.1 i.2
  let edge := fun e => (z e, z (e+1))
  apply interpolate (x,y) (Finset.range n) edge d r A hA
  · intro i
    exact sub_self _
  · intro i t ht
    simpa only [neg_neg] using (P.deriv t ht i.1 i.2).const_sub (P.G 0 i.1 i.2)
  · intro i t ht
    exact Finset.sum_nonneg fun b _ => rate_nonneg P t ht b _ _
  intro i t ht μ hμ hact
  have ht' := Ioc_subset_Icc_self ht
  have hc (j k : ι) : μ ≤ P.G t j k := by
    refine (hact (j,k)).trans (max_le ?_ (P.nonneg t ht' j k))
    change A - (P.G 0 j k - P.G t j k) ≤ P.G t j k
    linarith [hinit j k]
  dsimp only [r,edge]
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => bond_step P z visit t ht' μ hμ hc i.1 i.2 b)).trans
    (sum_squares (Finset.range n) (fun e b => P.weight b * P.D t b (z e) (z (e+1)))
      (fun e b => rate_nonneg P t ht' b _ _))

/-- The cubic lower bound used in the rate argument, valid for every pair
on the walk and every nonnegative initial lower bound. -/
theorem path_bound {n : ℕ} (z : ℕ → ι) (visit : ∀ i, ∃ l ≤ n, z l = i)
    (A : ℝ) (hA : 0 ≤ A) (hinit : ∀ i j, A ≤ P.G 0 i j) (x y : ι) :
    A^3 - 3 * (∑ e ∈ Finset.range n, Real.sqrt
      (P.G 0 (z e) (z (e+1)) - P.G 1 (z e) (z (e+1))))^2 ≤ (P.G 1 x y)^3 := by
  have h := path_loss P z visit A hA hinit x y
  have hc : max (A - (P.G 0 x y - P.G 1 x y)) 0 ≤ P.G 1 x y :=
    max_le (by linarith [hinit x y]) (P.nonneg _ (right_mem_Icc.mpr zero_le_one) x y)
  exact (sub_le_comm.mp h).trans (pow_le_pow_left₀ (le_max_right _ _) hc 3)

/-- The non-strict squared-cost threshold gives both half-loss and half-retention. -/
theorem half_retention {n : ℕ} (z : ℕ → ι) (visit : ∀ i, ∃ l ≤ n, z l = i)
    (A : ℝ) (hA : 0 < A) (hinit : ∀ i j, A ≤ P.G 0 i j)
    (hcost : (∑ e ∈ Finset.range n, Real.sqrt
      (P.G 0 (z e) (z (e+1)) - P.G 1 (z e) (z (e+1))))^2 ≤ 7/24 * A^3)
    (x y : ι) : P.G 0 x y - P.G 1 x y ≤ A/2 ∧ A/2 ≤ P.G 1 x y := by
  have h := path_loss P z visit A hA.le hinit x y
  have hh : A/2 ≤ max (A - (P.G 0 x y - P.G 1 x y)) 0 := by
    apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
    dsimp
    linarith
  rcases le_max_iff.mp hh with hl|hr
  · constructor <;> linarith [hinit x y]
  · linarith


/-- A twice differentiable scalar function has nonpositive second derivative
at a global maximum. Only the second derivative at the maximum is needed. -/
private theorem curvature_nonpos (f g : ℝ → ℝ) (a : ℝ)
    (hmax : ∀ t, f t ≤ f 0) (hd : ∀ t, HasDerivAt f (g t) t)
    (h2 : HasDerivAt g a 0) : a ≤ 0 := by
  have h0 : 0 ≤ g 0 := by
    have hh := left_min (hd 0).neg (Eventually.of_forall fun s => neg_le_neg (hmax s))
    exact neg_nonpos.mp hh
  by_contra! h
  have he : {x | 0 < slope g 0 x} ∈ 𝓝[>] (0:ℝ) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp h2).2 (Ioi_mem_nhds h)
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f g (show 0 < u from hu)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have hc' : 0 < slope g 0 c := hs hc
  rw [slope_def_field, sub_zero, lt_div_iff₀ hc.1] at hc'
  have hg : g c ≤ 0 := heq.le.trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax u)) (sub_nonneg.mpr (le_of_lt hu)))
  linarith

/-- Scalar DSS and the zero-field directional derivative identity imply the
matrix hypothesis of `Interpolation`. For signed direction `a`, `C a t` is
the truncated bond correlation in field `t • a` and `T a` its derivative. -/
theorem hessian_of_DSS (D : ι → ι → ℝ) (U V : ι → ℝ) (hs : ∀ i j, D i j = D j i)
    (C T : (ι → ℝ) → ℝ → ℝ)
    (dss : ∀ a t, C a t ≤ C a 0)
    (hd : ∀ a t, HasDerivAt (C a) (T a t) t)
    (h2 : ∀ a, HasDerivAt (T a)
      (-(∑ i, a i * ∑ j, (U i * V j + V i * U j - D i j) * a j)) 0) :
    HessianBound D U V := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, hs j i]
    ring
  · intro a
    have hh := neg_nonpos.mp (curvature_nonpos _ _ _ (dss a) (hd a) (h2 a))
    simpa only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial] using hh


/-- Pass to simultaneous exhaustion. The list is fixed and only its pair
correlations must converge. The physical bonds may vary with volume. The
initial lower bound is imposed only on the limiting strong system. -/
theorem path_limit {B : ℕ → Type*} [∀ m, Fintype (B m)]
    (Q : (m : ℕ) → Interpolation ι (B m))
    {n : ℕ} (z : ℕ → ι) (visit : ∀ i, ∃ l ≤ n, z l = i)
    (strong weak : ι → ι → ℝ)
    (hs : ∀ i j, Tendsto (fun m => (Q m).G 0 i j) atTop (𝓝 (strong i j)))
    (hw : ∀ i j, Tendsto (fun m => (Q m).G 1 i j) atTop (𝓝 (weak i j)))
    (A : ℝ) (hA : 0 ≤ A) (hinit : ∀ i j, A ≤ strong i j) (x y : ι) :
    A^3 - (max (A - (strong x y - weak x y)) 0)^3 ≤
      3 * (∑ e ∈ Finset.range n, Real.sqrt
          (strong (z e) (z (e+1)) - weak (z e) (z (e+1))))^2 := by
  let s := (Finset.univ : Finset (ι × ι))
  have hn : s.Nonempty := ⟨(x,y), Finset.mem_univ _⟩
  let f := fun (i : ι × ι) m => (Q m).G 0 i.1 i.2
  let g := fun (i : ι × ι) => strong i.1 i.2
  let a := fun m => min A (s.inf' hn (fun i => f i m))
  have hmin : Tendsto a atTop (𝓝 A) := by
    have hh := Tendsto.finset_inf'_nhds_apply (f := f) (g := g) hn (fun i _ => hs i.1 i.2)
    have hlim : A ≤ s.inf' hn g := Finset.le_inf' hn g (fun i _ => hinit i.1 i.2)
    have ha := (tendsto_const_nhds (x := A)).min hh
    rw [min_eq_left hlim] at ha
    exact ha
  have ha (m : ℕ) : 0 ≤ a m := le_min hA (Finset.le_inf' hn _
    (fun i _ => (Q m).nonneg 0 (left_mem_Icc.mpr zero_le_one) i.1 i.2))
  have hb (m : ℕ) (i j : ι) : a m ≤ (Q m).G 0 i j :=
    (min_le_right _ _).trans (Finset.inf'_le (fun k => f k m) (Finset.mem_univ (i,j)))
  have hd (i j : ι) := (hs i j).sub (hw i j)
  have hc := tendsto_finset_sum (Finset.range n)
    (fun e _ => (hd (z e) (z (e+1))).sqrt)
  exact le_of_tendsto_of_tendsto'
    ((hmin.pow 3).sub (((hmin.sub (hd x y)).max tendsto_const_nhds).pow 3))
    (tendsto_const_nhds.mul (hc.pow 2)) (fun m =>
      path_loss (Q m) z visit (a m) (ha m) (hb m) x y)


private theorem quadratic (D : ι → ι → ℝ) (U V a : ι → ℝ) :
    (∑ i, a i * ∑ j, (U i * V j + V i * U j - D i j) * a j) =
      (∑ i, a i * U i) * (∑ i, a i * V i) +
      (∑ i, a i * V i) * (∑ i, a i * U i) -
      (∑ i, a i * ∑ j, D i j * a j) := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Derive the covariance Hessian from the individual spin moments. Along a
signed field ray `a`, `X` and `Y` are one-spin means and `M` is the two-spin
moment. Their ordinary response formulas and scalar DSS are the inputs. -/
theorem hessian_of_moments (D : ι → ι → ℝ) (U V : ι → ℝ) (hs : ∀ i j, D i j = D j i)
    (X Y M X' Y' M' : (ι → ℝ) → ℝ → ℝ)
    (dss : ∀ a t, M a t - X a t * Y a t ≤ M a 0 - X a 0 * Y a 0)
    (hx : ∀ a t, HasDerivAt (X a) (X' a t) t)
    (hy : ∀ a t, HasDerivAt (Y a) (Y' a t) t)
    (hm : ∀ a t, HasDerivAt (M a) (M' a t) t)
    (hxx : ∀ a, DifferentiableAt ℝ (X' a) 0)
    (hyy : ∀ a, DifferentiableAt ℝ (Y' a) 0)
    (hx0 : ∀ a, X a 0 = 0) (hy0 : ∀ a, Y a 0 = 0)
    (hx1 : ∀ a, X' a 0 = ∑ i, a i * U i) (hy1 : ∀ a, Y' a 0 = ∑ i, a i * V i)
    (hm2 : ∀ a, HasDerivAt (M' a) (∑ i, a i * ∑ j, D i j * a j) 0) :
    HessianBound D U V := by
  apply hessian_of_DSS D U V hs (fun a => M a - X a * Y a)
    (fun a => M' a - (X' a * Y a + X a * Y' a)) dss
  · intro a t
    exact (hm a t).sub ((hx a t).mul (hy a t))
  intro a
  have hh := (hm2 a).sub ((((hxx a).hasDerivAt).mul (hy a 0)).add
    ((hx a 0).mul (hyy a).hasDerivAt))
  rw [hx0, hy0, hx1, hy1] at hh
  rw [quadratic]
  convert hh using 1
  ring

end CubicLimit.Path

