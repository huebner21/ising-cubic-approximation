import Mathlib.Data.Int.Interval
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Real MeasureTheory Filter

/-!
# Integrated bond losses and the cold comparison

All graph-dependent inputs are explicit hypotheses. In particular these
estimates do not infer spin inequalities from arbitrary nonnegative data.
The path is fixed before a coupling is selected for each target.
-/

namespace CubicLimit.Geometry

variable {ι : Type*} {a b L δ c : ℝ}

/-- Interval Cauchy–Schwarz for the square roots of two nonnegative deficits.
The discriminant proof also works when either integrated loss vanishes. -/
theorem pair_integral {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g)
    (fp : ∀ t ∈ Set.Icc a b, 0 ≤ f t) (gp : ∀ t ∈ Set.Icc a b, 0 ≤ g t) :
    (∫ t in a..b, √(f t) * √(g t)) ≤ √(∫ t in a..b, f t) * √(∫ t in a..b, g t) := by
  let k := fun t => √(f t) * √(g t)
  have hk : Continuous k := hf.sqrt.mul hg.sqrt
  have H (z : ℝ) : 0 ≤ (∫ t in a..b, f t) * (z * z) +
      (∫ t in a..b, k t) * 2 * z + (∫ t in a..b, g t) := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (f := fun t => f t * (z * z))
        (g := fun t => k t * 2 * z) ((hf.mul continuous_const).intervalIntegrable _ _)
        (((hk.mul continuous_const).mul continuous_const).intervalIntegrable _ _),
      ← intervalIntegral.integral_add (f := fun t => f t * (z * z) + k t * 2 * z)
        (((hf.mul continuous_const).add
          ((hk.mul continuous_const).mul continuous_const)).intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)]
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    dsimp [k]
    nlinarith only [sq_nonneg (√(f t) * z + √(g t)),
      congrArg (fun u => u * z ^ 2) (sq_sqrt (fp t ht)), sq_sqrt (gp t ht)]
  have hd := discrim_le_zero H
  unfold discrim at hd
  rw [← sqrt_mul (intervalIntegral.integral_nonneg hab fp)]
  apply le_sqrt_of_sq_le
  change (∫ t in a..b, k t) ^ 2 ≤ _
  linarith only [hd]

/-- Minkowski on the temperature interval, for an arbitrary finite edge set. -/
theorem integrated_path (s : Finset ι) (d : ι → ℝ → ℝ) (hab : a ≤ b)
    (hc : ∀ i ∈ s, Continuous (d i))
    (hp : ∀ i ∈ s, ∀ t ∈ Set.Icc a b, 0 ≤ d i t) :
    (∫ t in a..b, (∑ i ∈ s, √(d i t)) ^ 2) ≤ (∑ i ∈ s, √(∫ t in a..b, d i t)) ^ 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum (f := fun i t => ∑ j ∈ s, √(d i t) * √(d j t)) (fun i hi =>
    (continuous_finset_sum (f := fun j t => √(d i t) * √(d j t)) s (fun j hj => (hc i hi).sqrt.mul (hc j hj).sqrt)).intervalIntegrable _ _)]
  refine sum_le_sum fun i hi => ?_
  rw [intervalIntegral.integral_finset_sum (f := fun j t => √(d i t) * √(d j t)) (fun j hj =>
    ((hc i hi).sqrt.mul (hc j hj).sqrt).intervalIntegrable _ _)]
  exact sum_le_sum fun j hj => pair_integral hab (hc i hi) (hc j hj) (hp i hi) (hp j hj)

/-- Selection of the temperature, for a path already chosen. -/
theorem select_coupling (s : Finset ι) (d : ι → ℝ → ℝ) (hab : a < b)
    (hc : ∀ i ∈ s, Continuous (d i))
    (hp : ∀ i ∈ s, ∀ t ∈ Set.Icc a b, 0 ≤ d i t)
    {B : ℝ} (hB : (∑ i ∈ s, √(∫ t in a..b, d i t)) ^ 2 ≤ (b - a) * B) :
    ∃ t ∈ Set.Icc a b, (∑ i ∈ s, √(d i t)) ^ 2 ≤ B := by
  by_contra! h
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => B) (g := fun t => (∑ i ∈ s, √(d i t)) ^ 2) hab
    continuousOn_const ((continuous_finset_sum (f := fun i t => √(d i t)) s fun i hi => (hc i hi).sqrt).pow 2).continuousOn
    (fun t ht => (h t ⟨ht.1.le, ht.2⟩).le) ⟨a, ⟨le_rfl, hab.le⟩, h a ⟨le_rfl, hab.le⟩⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlt
  exact (not_lt_of_ge ((integrated_path s d hab.le hc hp).trans hB)) hlt

/-! ### Incidence estimates for a single leg -/

/-- The square on the left comes from the two independent coordinate choices. -/
theorem incidence {r k H : ℝ} (hr : 0 < r) (hk : r ≤ k) (hH : k ≤ H) :
    (3 * (H / k + 1) / (H + 1)) ^ 2 ≤ 36 / r ^ 2 := by
  have kp := hr.trans_le hk
  have Hp := kp.trans_le hH
  calc
    _ ≤ (6 / r) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hk Hp.le,
        mul_le_mul_of_nonneg_left (hk.trans hH) kp.le, kp]
    _ = _ := by rw [div_pow]; norm_num

/-- The expected number of steps and a uniform incidence bound control the
second moment on edge space. -/
theorem shell_l2 (s : Finset ι) (p : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hcap : ∀ i ∈ s, p i ≤ 36 / r ^ 2)
    (hlen : ∑ i ∈ s, p i ≤ 3 * r) :
    ∑ i ∈ s, p i ^ 2 ≤ 108 / r := by
  calc
    _ ≤ ∑ i ∈ s, 36 / r ^ 2 * p i := sum_le_sum fun i hi => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hcap i hi) (hp i hi)
    _ = 36 / r ^ 2 * ∑ i ∈ s, p i := (Finset.mul_sum ..).symm
    _ ≤ 36 / r ^ 2 * (3 * r) := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = _ := by field_simp; ring

/-- Squared version of the edge-space Cauchy bound. -/
theorem shell_cost (s : Finset ι) (p W : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hcap : ∀ i ∈ s, p i ≤ 36 / r ^ 2)
    (hlen : ∑ i ∈ s, p i ≤ 3 * r) (hW : ∀ i ∈ s, 0 ≤ W i) :
    (∑ i ∈ s, p i * √(W i)) ^ 2 ≤ 108 / r * ∑ i ∈ s, W i := by
  refine (sum_mul_sq_le_sq_mul_sq s p (fun i => √(W i))).trans ?_
  rw [sum_congr rfl (fun i hi => sq_sqrt (hW i hi))]
  exact mul_le_mul_of_nonneg_right (shell_l2 s p hr hp hcap hlen) (sum_nonneg hW)

theorem near_shell (s : Finset ι) (p W : ι → ℝ) {r : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hs : (s.card : ℝ) ≤ 375 * r ^ 3) (hloc : ∀ i ∈ s, W i ≤ 12 / L)
    (hcost : (∑ i ∈ s, p i * √(W i)) ^ 2 ≤ 108 / r * ∑ i ∈ s, W i) :
    ∑ i ∈ s, p i * √(W i) ≤ 700 * r / √L := by
  have hw : ∑ i ∈ s, W i ≤ 375 * r ^ 3 * (12 / L) := by
    refine (sum_le_card_nsmul s W _ hloc).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  refine (le_sqrt_of_sq_le (hcost.trans (mul_le_mul_of_nonneg_left hw
    (by positivity)))).trans (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [div_pow, sq_sqrt hL.le]
  field_simp
  nlinarith only [sq_nonneg r, pow_nonneg hr.le 3]

theorem far_shell (s : Finset ι) (p W : ι → ℝ) {r : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hcell : ∑ i ∈ s, W i ≤ (4 * r / L + 2) ^ 2)
    (hcost : (∑ i ∈ s, p i * √(W i)) ^ 2 ≤ 108 / r * ∑ i ∈ s, W i) :
    ∑ i ∈ s, p i * √(W i) ≤ 11 * (4 * √r / L + 2 / √r) := by
  refine (le_sqrt_of_sq_le (hcost.trans (mul_le_mul_of_nonneg_left hcell
    (by positivity)))).trans ?_
  rw [sqrt_mul (by positivity), sqrt_div (by norm_num), sqrt_sq (by positivity)]
  have hs : √108 ≤ 11 := sqrt_le_iff.mpr (by norm_num)
  calc
    _ ≤ 11 / √r * (4 * r / L + 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs (by positivity)) (by positivity)
    _ = _ := by field_simp; rw [sq_sqrt hr.le]; ring

/-! ### Balance of powers and removal of the restorations -/

/-- The loss has order L^(-1/3) after squaring. -/
theorem square_scale (hL : 0 < L) :
    (4000 * L ^ (-(1:ℝ) / 6)) ^ 2 = 16000000 * L ^ (-(1:ℝ) / 3) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hL.le]
  norm_num

/-- Sufficient power balance for the loss to consume at most half the
intact cube of the correlation. -/
theorem cold_scale (hL : 0 < L) (hc : 0 < c)
    (hd : 128 * c ^ (-(3:ℝ) / 4) * L ^ (-(1:ℝ) / 12) ≤ δ) :
    192000000 * L ^ (-(1:ℝ) / 3) ≤ (c * δ) ^ 3 * δ := by
  have he : c ^ 3 * (128 * c ^ (-(3:ℝ) / 4) * L ^ (-(1:ℝ) / 12)) ^ 4 =
      268435456 * L ^ (-(1:ℝ) / 3) := by
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hc.le,
      ← Real.rpow_mul_natCast hL.le, show -(3:ℝ) / 4 * (↑(4:ℕ) : ℝ) = -↑(3:ℕ) by norm_num,
      show -(1:ℝ) / 12 * (↑(4:ℕ) : ℝ) = -1 / 3 by norm_num, Real.rpow_neg hc.le,
      Real.rpow_natCast]
    field_simp
    ring
  calc
    _ ≤ 268435456 * L ^ (-(1:ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := he.symm
    _ ≤ c ^ 3 * δ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by positivity)
    _ = _ := by ring

/-- The selected coupling may depend on the target and its fixed path.
The input `path` comprises the intact lower bound and the path comparison. -/
theorem cold_target (s : Finset ι) (d : ι → ℝ → ℝ) (G : ℝ → ℝ)
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ) (hlen : b - a = δ / 2)
    (hd : 128 * c ^ (-(3:ℝ) / 4) * L ^ (-(1:ℝ) / 12) ≤ δ)
    (hcont : ∀ i ∈ s, Continuous (d i))
    (hpos : ∀ i ∈ s, ∀ t ∈ Set.Icc a b, 0 ≤ d i t)
    (cost : ∑ i ∈ s, √(∫ t in a..b, d i t) ≤ 4000 * L ^ (-(1:ℝ) / 6))
    (path : ∀ t ∈ Set.Icc a b, (c * δ) ^ 3 - 3 * (∑ i ∈ s, √(d i t)) ^ 2 ≤ G t ^ 3) :
    ∃ t ∈ Set.Icc a b, c * δ / 2 ≤ G t := by
  have hB : (∑ i ∈ s, √(∫ t in a..b, d i t)) ^ 2 ≤
      (b - a) * (32000000 * L ^ (-(1:ℝ) / 3) / δ) := by
    refine (pow_le_pow_left₀ (sum_nonneg (fun _ _ => sqrt_nonneg _)) cost 2).trans ?_
    rw [square_scale hL, hlen]
    field_simp
    norm_num
  obtain ⟨t, ht, ht'⟩ := select_coupling s d (by linarith) hcont hpos hB
  have hbb : 6 * (32000000 * L ^ (-(1:ℝ) / 3) / δ) ≤ (c * δ) ^ 3 := by
    rw [← mul_div_assoc, div_le_iff₀ hδ]
    linarith only [cold_scale hL hc hd]
  refine ⟨t, ht, ?_⟩
  have hg : (c * δ) ^ 3 / 2 ≤ G t ^ 3 := by linarith only [hbb, ht', path t ht]
  have hcd : 0 < c * δ := by positivity
  have hgp : 0 ≤ G t := by
    by_contra! h
    linarith only [hg, pow_pos hcd 3, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (G t)) h.le]
  apply (pow_le_pow_iff_left₀ (by positivity) hgp (by decide : (3:ℕ) ≠ 0)).mp
  linarith only [hg, pow_pos hcd 3]

/-- A tilt by one restored bond. Here `q` is the detour correlation and
`v` is the four-spin expectation. Take m=25 when t≥1/5 or m=36 when t≥1/6. -/
theorem one_detour {x y t q v m : ℝ} (ht : 0 < t) (hm : 0 ≤ m) (hmt : 1 ≤ m * t ^ 2)
    (hx : 0 ≤ x) (hq : t ^ 3 ≤ q) (hg : q * v ≤ x)
    (tilt : y = (x + t * v) / (1 + t * q)) :
    y ≤ (1 + m) * x := by
  have qp : 0 < q := (pow_pos ht 3).trans_le hq
  have hmq : t ≤ m * q := by
    calc
      _ ≤ m * t ^ 2 * t := by simpa using mul_le_mul_of_nonneg_right hmt ht.le
      _ = m * t ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hm
  have htv : t * v ≤ m * x := by
    apply le_of_mul_le_mul_left _ qp
    calc
      _ = t * (q * v) := by ring
      _ ≤ t * x := mul_le_mul_of_nonneg_left hg ht.le
      _ ≤ m * q * x := mul_le_mul_of_nonneg_right hmq hx
      _ = _ := by ring
  rw [tilt, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (1 + m) * x := by linarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith)

/-- Undo both restorations, then increase to the common coupling. -/
theorem undo_pair {G B A X k : ℝ} (hk : 0 < k) (hG : c * δ / 2 ≤ G)
    (h₁ : G ≤ k * B) (h₂ : B ≤ k * A) (hmon : A ≤ X) :
    c * δ / (2 * k ^ 2) ≤ X := by
  rw [div_le_iff₀ (by positivity)]
  have h := hG.trans (h₁.trans (mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left hmon hk.le)) hk.le))
  linarith

theorem target_count (hL : 1 ≤ L) :
    L ≤ 4 * (⌊√L⌋₊ : ℝ) * ((⌊√L⌋₊ : ℝ) + 1) := by
  have hL' : 0 ≤ L := by linarith
  have hn : (1:ℝ) ≤ (⌊√L⌋₊ : ℝ) := by
    have hu := Nat.le_floor (a := √L) (n := 1) (by
      push_cast; exact le_sqrt_of_sq_le (by simpa using hL))
    exact_mod_cast hu
  nlinarith only [sq_sqrt hL', pow_le_pow_left₀ (sqrt_nonneg L)
    (Nat.lt_floor_add_one (√L)).le 2, hn, sq_nonneg (⌊√L⌋₊ : ℝ)]

/-- Sum pointwise estimates. The denominator is 1352 if k=26 and 2738
if k=37. Extra nonnegative contributions are permitted. -/
theorem cold_sum (s : Finset ι) (G : ι → ℝ) {k X : ℝ}
    (hδ : 0 ≤ c * δ) (hcard : L ≤ (s.card : ℝ))
    (h : ∀ i ∈ s, c * δ / (2 * k ^ 2) ≤ G i)
    (hx : ∑ i ∈ s, G i ≤ X) :
    c * δ * L / (2 * k ^ 2) ≤ X := by
  calc
    _ = L * (c * δ / (2 * k ^ 2)) := by ring
    _ ≤ (s.card : ℝ) * (c * δ / (2 * k ^ 2)) :=
      mul_le_mul_of_nonneg_right hcard (div_nonneg hδ (by positivity))
    _ = ∑ _i ∈ s, c * δ / (2 * k ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (sum_le_sum h).trans hx

/-! ### Dyadic sums and the common endpoint -/

/-- Summing through the largest scale, with no assumption that the last
shell is complete. Reversing the order gives the decaying version. -/
theorem geometric {α : Type*} [LinearOrder α] (s : Finset α)
    (w : α → ℝ) {k B : ℝ} (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hstep : ∀ i j, i < j → k * w i ≤ (k - 1) * w j)
    (hbound : ∀ i ∈ s, w i ≤ B) :
    ∑ i ∈ s, w i ≤ k * B := by
  induction s using Finset.induction_on_max generalizing B with
  | empty => rw [sum_empty]; exact mul_nonneg (by linarith) hB
  | insert j s hlt ih =>
    rw [sum_insert (fun h => lt_irrefl _ (hlt _ h))]
    have hp : 0 < k := by linarith
    have H := ih (B := (k - 1) * B / k) (div_nonneg (mul_nonneg (by linarith) hB) hp.le)
      (fun i hi => (le_div_iff₀' hp).mpr ((hstep i j (hlt i hi)).trans
        (mul_le_mul_of_nonneg_left (hbound j (mem_insert_self ..)) (by linarith))))
    rw [mul_div_cancel₀ _ hp.ne'] at H
    linarith only [H, hbound j (mem_insert_self ..)]

theorem geometric_down {α : Type*} [LinearOrder α] (s : Finset α)
    (w : α → ℝ) {k B : ℝ} (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hstep : ∀ i j, j < i → k * w i ≤ (k - 1) * w j)
    (hbound : ∀ i ∈ s, w i ≤ B) :
    ∑ i ∈ s, w i ≤ k * B := by
  induction s using Finset.induction_on_min generalizing B with
  | empty => rw [sum_empty]; exact mul_nonneg (by linarith) hB
  | insert j s hlt ih =>
    rw [sum_insert (fun h => lt_irrefl _ (hlt _ h))]
    have hp : 0 < k := by linarith
    have H := ih (B := (k - 1) * B / k) (div_nonneg (mul_nonneg (by linarith) hB) hp.le)
      (fun i hi => (le_div_iff₀' hp).mpr ((hstep i j (hlt i hi)).trans
        (mul_le_mul_of_nonneg_left (hbound j (mem_insert_self ..)) (by linarith))))
    rw [mul_div_cancel₀ _ hp.ne'] at H
    linarith only [H, hbound j (mem_insert_self ..)]

theorem dyadic_gap {i j : ℕ} (h : i < j) : 2 * (2:ℝ) ^ i ≤ 2 ^ j := by
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

theorem dyadic_root {i j : ℕ} (h : i < j) :
    4 * √((2:ℝ) ^ i) ≤ 3 * √((2:ℝ) ^ j) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  linarith only [dyadic_gap h, pow_nonneg (by norm_num : (0:ℝ) ≤ 2) i]

theorem near_total (s : Finset ℕ) (f : ℕ → ℝ) (hL : 0 < L)
    (hs : ∀ i ∈ s, (2:ℝ) ^ i ≤ L ^ ((1:ℝ) / 3))
    (hf : ∀ i ∈ s, f i ≤ 700 * 2 ^ i / √L) :
    ∑ i ∈ s, f i ≤ 1400 * L ^ (-(1:ℝ) / 6) := by
  have H := geometric s (fun i => (2:ℝ) ^ i) (k := 2) (by norm_num)
    (by positivity : 0 ≤ L ^ ((1:ℝ) / 3))
    (fun i j h => by norm_num; exact dyadic_gap h) hs
  refine (sum_le_sum hf).trans ?_
  rw [← sum_div, ← Finset.mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H
    (by norm_num : (0:ℝ) ≤ 700)) (sqrt_nonneg L)).trans ?_
  rw [sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hL.le]
  calc
    _ = 1400 * (L ^ ((1:ℝ) / 3) * L ^ (-(1 / 2:ℝ))) := by ring
    _ ≤ 1400 * L ^ (-(1:ℝ) / 6) := by rw [← Real.rpow_add hL]; norm_num

theorem far_total (s : Finset ℕ) (f : ℕ → ℝ) (hL : 1 ≤ L)
    (hs : ∀ i ∈ s, L ^ ((1:ℝ) / 3) ≤ (2:ℝ) ^ i)
    (hH : ∀ i ∈ s, (2:ℝ) ^ i ≤ 2 * L ^ ((3:ℝ) / 2))
    (hf : ∀ i ∈ s, f i ≤ 11 * (4 * √(2 ^ i) / L + 2 / √(2 ^ i))) :
    ∑ i ∈ s, f i ≤ 440 * L ^ (-(1:ℝ) / 6) := by
  have lp : 0 < L := by linarith
  have hu : ∀ i ∈ s, √((2:ℝ) ^ i) ≤ 2 * L ^ ((3:ℝ) / 4) := by
    intro i hi
    rw [sqrt_le_left (by positivity), mul_pow, ← Real.rpow_mul_natCast lp.le,
      show (3:ℝ) / 4 * (↑(2:ℕ) : ℝ) = 3 / 2 by norm_num]
    exact (hH i hi).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hv : ∀ i ∈ s, 1 / √((2:ℝ) ^ i) ≤ L ^ (-(1:ℝ) / 6) := by
    intro i hi
    refine (one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt (hs i hi))).trans ?_
    rw [one_div, sqrt_eq_rpow, ← Real.rpow_mul lp.le, ← Real.rpow_neg lp.le]
    norm_num
  have U := geometric s (fun i => √((2:ℝ) ^ i)) (k := 4) (by norm_num)
    (by positivity : 0 ≤ 2 * L ^ ((3:ℝ) / 4))
    (fun i j h => by norm_num; exact dyadic_root h) hu
  have V := geometric_down s (fun i => 1 / √((2:ℝ) ^ (i : ℕ))) (k := 4) (by norm_num)
    (by positivity : 0 ≤ L ^ (-(1:ℝ) / 6))
    (fun i j h => by
      field_simp
      linarith only [dyadic_root h]) hv
  have hdiv : 4 * (∑ i ∈ s, √((2:ℝ) ^ i)) / L ≤ 32 * L ^ (-(1:ℝ) / 6) := by
    rw [div_le_iff₀ lp, mul_assoc, ← Real.rpow_add_one lp.ne']
    have hex := Real.rpow_le_rpow_of_exponent_le hL
      (by norm_num : (3:ℝ) / 4 ≤ -1 / 6 + 1)
    linarith only [U, hex]
  refine (sum_le_sum hf).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, ← sum_div, ← Finset.mul_sum]
  have htwo : ∑ i ∈ s, 2 / √((2:ℝ) ^ i) ≤ 8 * L ^ (-(1:ℝ) / 6) := by
    calc
      _ = 2 * ∑ i ∈ s, 1 / √((2:ℝ) ^ i) := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := by linarith only [V]
  linarith only [hdiv, htwo]

/-- A leg includes a separate cost z at stage zero and dyadic shells
at later stages. The height assumption follows from H=2⌊L^(3/2)⌋. -/
theorem leg_cost (s : Finset ℕ) (f : ℕ → ℝ) {z : ℝ} (hL : 1 ≤ L)
    (hz : z ≤ 3 * √(12 / L))
    (hH : ∀ i ∈ s, (2:ℝ) ^ i ≤ 2 * L ^ ((3:ℝ) / 2))
    (hn : ∀ i ∈ s, (2:ℝ) ^ i ≤ L ^ ((1:ℝ) / 3) → f i ≤ 700 * 2 ^ i / √L)
    (hf : ∀ i ∈ s, L ^ ((1:ℝ) / 3) < (2:ℝ) ^ i →
      f i ≤ 11 * (4 * √(2 ^ i) / L + 2 / √(2 ^ i))) :
    z + ∑ i ∈ s, f i ≤ 2000 * L ^ (-(1:ℝ) / 6) := by
  have lp : 0 < L := by linarith
  let P := fun i : ℕ => (2:ℝ) ^ i ≤ L ^ ((1:ℝ) / 3)
  have N := near_total (s.filter P) f lp (fun _ hi => (mem_filter.mp hi).2)
    (fun i hi => hn i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  have F := far_total (s.filter (fun i => ¬ P i)) f hL
    (fun _ hi => le_of_not_ge (mem_filter.mp hi).2)
    (fun i hi => hH i (mem_filter.mp hi).1)
    (fun i hi => hf i (mem_filter.mp hi).1 (lt_of_not_ge (mem_filter.mp hi).2))
  have Z : z ≤ 12 * L ^ (-(1:ℝ) / 6) := by
    refine hz.trans ?_
    rw [sqrt_div (by norm_num), sqrt_eq_rpow L, div_eq_mul_inv, ← Real.rpow_neg lp.le]
    have h₁ : √12 ≤ 4 := sqrt_le_iff.mpr (by norm_num)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : -(1 / 2:ℝ) ≤ -1 / 6)
    linarith only [mul_le_mul h₁ h₂ (by positivity) (by norm_num)]
  rw [← sum_filter_add_sum_filter_not s P]
  linarith only [N, F, Z, Real.rpow_pos_of_pos lp (-(1:ℝ) / 6)]

/-- Use a single draw for both legs. Only the two marginal bounds are needed. -/
theorem common_endpoint {Ω : Type*} (s : Finset Ω) (hs : s.Nonempty)
    (f g : Ω → ℝ)
    (hf : ∑ i ∈ s, f i ≤ s.card * (2000 * L ^ (-(1:ℝ) / 6)))
    (hg : ∑ i ∈ s, g i ≤ s.card * (2000 * L ^ (-(1:ℝ) / 6))) :
    ∃ i ∈ s, f i + g i ≤ 4000 * L ^ (-(1:ℝ) / 6) := by
  apply exists_le_of_sum_le (f := fun i => f i + g i)
    (g := fun _ => 4000 * L ^ (-(1:ℝ) / 6)) hs
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  linarith

/-! ### Integrated budgets from pressure data -/

/-- Integrate a pointwise derivative comparison on the chosen interval.
The hypotheses separate the analytic step from the graph-specific count
of parallel placements or removed bonds. -/
theorem pressure_budget {d P p : ℝ → ℝ} {w B : ℝ}
    (hab : a ≤ b) (hd : Continuous d) (hp : Continuous p)
    (hder : ∀ t ∈ Set.Icc a b, HasDerivAt P (p t) t)
    (hdom : ∀ t ∈ Set.Icc a b, w * d t ≤ p t)
    (ha : 0 ≤ P a) (hb : P b ≤ B) :
    w * (∫ t in a..b, d t) ≤ B := by
  rw [← intervalIntegral.integral_const_mul]
  have hder' : ∀ t ∈ Set.uIcc a b, HasDerivAt P (p t) t := by
    rw [Set.uIcc_of_le hab]; exact hder
  refine (intervalIntegral.integral_mono_on hab
    ((continuous_const.mul hd).intervalIntegrable _ _) (hp.intervalIntegrable _ _) hdom).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder' (hp.intervalIntegrable _ _)]
  linarith

/-- Apply the tile surface budget to one bond, with ℓ=L/2. -/
theorem near_budget {d P p : ℝ → ℝ} (hL : 4 ≤ L)
    (hab : a ≤ b) (hd : Continuous d) (hp : Continuous p)
    (hder : ∀ t ∈ Set.Icc a b, HasDerivAt P (p t) t)
    (hdom : ∀ t ∈ Set.Icc a b, (L / 2 - 1) * (L / 2) ^ 2 * d t ≤ p t)
    (ha : 0 ≤ P a) (hb : P b ≤ 3 * (L / 2) ^ 2) :
    (∫ t in a..b, d t) ≤ 12 / L := by
  have lp : 0 < L := by linarith
  have ep : 0 < L / 2 - 1 := by linarith
  have H := pressure_budget hab hd hp hder hdom ha hb
  apply le_of_mul_le_mul_left _ (mul_pos ep (pow_pos (by positivity : 0 < L / 2) 2))
  refine H.trans ?_
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← mul_div_assoc, le_div_iff₀ lp]
  linarith

/-- All full periodic cells have equal budget. Passing to selected cells
allows arbitrary smaller deficits after restoration. -/
theorem periodic_budget {κ : Type*} (all : Finset κ) (hn : all.Nonempty)
    (cells : Finset ι) (D : ι → ℝ) {u r : ℝ}
    (htotal : ∑ _i ∈ all, u ≤ (all.card : ℝ))
    (hdom : ∀ i ∈ cells, D i ≤ u)
    (hcount : (cells.card : ℝ) ≤ (4 * r / L + 2) ^ 2) :
    ∑ i ∈ cells, D i ≤ (4 * r / L + 2) ^ 2 := by
  rw [sum_const, nsmul_eq_mul] at htotal
  have hp : (0:ℝ) < all.card := by exact_mod_cast card_pos.mpr hn
  have hu : u ≤ 1 := le_of_mul_le_mul_left (by simpa using htotal) hp
  refine (sum_le_card_nsmul cells D 1 (fun i hi => (hdom i hi).trans hu)).trans ?_
  simpa [nsmul_eq_mul] using hcount

/-! ### Counting rounded legs -/

/-- The rounded line takes horizontal increments of magnitude at most one,
including for negative slopes. -/
theorem rounded_step {k u : ℝ} (hu : |u| ≤ 1) :
    |⌊(k + 1) * u⌋ - ⌊k * u⌋| ≤ (1:ℤ) := by
  obtain ⟨hl, hh⟩ := abs_le.mp hu
  have H := Int.floor_le_floor (show (k + 1) * u ≤ k * u + 1 by linarith)
  have G := Int.floor_le_floor (show k * u - 1 ≤ (k + 1) * u by linarith)
  rw [Int.floor_add_one] at H
  rw [Int.floor_sub_one] at G
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- An integer set inside a real interval has cardinality at most its
width plus one. Applied to coordinates and to horizontal cell labels. -/
theorem integer_width (s : Finset ℤ) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ i ∈ s, ∀ j ∈ s, (j:ℝ) - i ≤ w) :
    (s.card : ℝ) ≤ w + 1 := by
  rcases s.eq_empty_or_nonempty with h0 | hn
  · rw [h0, card_empty, Nat.cast_zero]; linarith
  let i := s.min' hn
  let j := s.max' hn
  have hi : i ∈ s := min'_mem s hn
  have hj : j ∈ s := max'_mem s hn
  have hij : i ≤ j := min'_le s j hj
  have hsub : s ⊆ Icc i j := fun z hz => mem_Icc.mpr ⟨min'_le s z hz, le_max' s z hz⟩
  have hcard : ((Icc i j).card : ℝ) = (j:ℝ) + 1 - i := by
    exact_mod_cast Int.card_Icc_of_le i j (by omega)
  calc
    _ ≤ ((Icc i j).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := by rw [hcard]; linarith only [h i hi j hj]

/-- Every admissible horizontal endpoint lands in one of three consecutive
floor values. Counting their full span avoids a separate union bound. -/
theorem floor_fiber (s : Finset ℤ) {H k x y : ℝ} (hH : 0 < H) (hk : 0 < k)
    (hf : ∀ i ∈ s, |(⌊k * ((i:ℝ) - x) / H⌋ : ℝ) - y| ≤ 1) :
    (s.card : ℝ) ≤ 3 * (H / k + 1) := by
  refine (integer_width s (w := 3 * H / k) (by positivity) ?_).trans ?_
  · intro i hi j hj
    have hu := (abs_le.mp (hf j hj)).2
    have hl := (abs_le.mp (hf i hi)).1
    have hei : y - 1 ≤ k * ((i:ℝ) - x) / H :=
      le_trans (by linarith only [hl]) (Int.floor_le _)
    have hej : k * ((j:ℝ) - x) / H < y + 2 :=
      lt_of_lt_of_le (Int.lt_floor_add_one _) (by linarith only [hu])
    rw [le_div_iff₀ hH] at hei
    rw [div_lt_iff₀ hH] at hej
    rw [le_div_iff₀ hk]
    linarith only [hei, hej]
  · rw [mul_add, ← mul_div_assoc]
    linarith

theorem cell_count (s : Finset ℤ) {r x : ℝ} (hL : 0 < L) (hr : 0 ≤ r)
    (h : ∀ i ∈ s, (i:ℝ) * L ≤ x + 2 * r ∧ x - 2 * r ≤ ((i:ℝ) + 1) * L) :
    (s.card : ℝ) ≤ 4 * r / L + 2 := by
  refine (integer_width s (w := 4 * r / L + 1) (by positivity) ?_).trans (by linarith)
  intro i hi j hj
  rw [← sub_le_iff_le_add, le_div_iff₀ hL]
  linarith only [(h i hi).2, (h j hj).1]

/-- Edge incidence from coordinate fibres at stage k. The set of draws
using this edge need only be contained in the product of the two fibres. -/
theorem incidence_product (draws : Finset (ℤ × ℤ)) (u v : Finset ℤ)
    {r k H : ℝ} (hr : 0 < r) (hk : r ≤ k) (hH : k ≤ H)
    (hu : (u.card : ℝ) ≤ 3 * (H / k + 1)) (hv : (v.card : ℝ) ≤ 3 * (H / k + 1))
    (hsub : draws ⊆ u ×ˢ v) :
    (draws.card : ℝ) / (H + 1) ^ 2 ≤ 36 / r ^ 2 := by
  refine le_trans ?_ (incidence hr hk hH)
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hc : (draws.card : ℝ) ≤ ((u ×ˢ v).card : ℝ) := by exact_mod_cast card_le_card hsub
  rw [card_product, Nat.cast_mul] at hc
  rw [sq]
  exact hc.trans (mul_le_mul hu hv (by positivity) (le_trans (by positivity) hu))


/-- For an edge in the shell, membership restricts both coordinates of
the draw to a three-value strip at its unique stage. This proves the
incidence cap without any independence assumptions on edge events. -/
theorem rounded_incidence (hits : Finset (ℤ × ℤ)) {r k H x y u v : ℝ}
    (hr : 0 < r) (hk : r ≤ k) (hH : k ≤ H)
    (hx : ∀ z ∈ hits, |(⌊k * ((z.1:ℝ) - x) / H⌋ : ℝ) - u| ≤ 1)
    (hy : ∀ z ∈ hits, |(⌊k * ((z.2:ℝ) - y) / H⌋ : ℝ) - v| ≤ 1) :
    (hits.card : ℝ) / (H + 1) ^ 2 ≤ 36 / r ^ 2 := by
  have kp := hr.trans_le hk
  have Hp := kp.trans_le hH
  refine incidence_product hits (hits.image Prod.fst) (hits.image Prod.snd) hr hk hH ?_ ?_ ?_
  · apply floor_fiber _ (x := x) (y := u) Hp kp
    intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    exact hx z hz
  · apply floor_fiber _ (x := y) (y := v) Hp kp
    intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    exact hy z hz
  · intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩

/-- Count lifted horizontal cells meeting a square of radius 2r. -/
theorem box_cells (cells : Finset (ℤ × ℤ)) {r x y : ℝ} (hL : 0 < L) (hr : 0 ≤ r)
    (hx : ∀ z ∈ cells, (z.1:ℝ) * L ≤ x + 2 * r ∧ x - 2 * r ≤ ((z.1:ℝ) + 1) * L)
    (hy : ∀ z ∈ cells, (z.2:ℝ) * L ≤ y + 2 * r ∧ y - 2 * r ≤ ((z.2:ℝ) + 1) * L) :
    (cells.card : ℝ) ≤ (4 * r / L + 2) ^ 2 := by
  have hsub : cells ⊆ (cells.image Prod.fst) ×ˢ (cells.image Prod.snd) :=
    fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  have hc : (cells.card : ℝ) ≤ (((cells.image Prod.fst) ×ˢ (cells.image Prod.snd)).card : ℝ) :=
    by exact_mod_cast card_le_card hsub
  rw [card_product, Nat.cast_mul] at hc
  rw [sq]
  refine hc.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · apply cell_count _ (x := x) hL hr
    intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    exact hx z hz
  · apply cell_count _ (x := y) hL hr
    intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    exact hy z hz

/-- Rewrite the uniform expectation of a path sum as an edge sum, also
usable with unit weights to bound the total incidence. -/
theorem expected_sum {Ω : Type*} (draws : Finset Ω) (edges : Finset ι)
    (useEdge : Ω → ι → Prop) [∀ ω i, Decidable (useEdge ω i)] (w : ι → ℝ) :
    (∑ ω ∈ draws, ∑ i ∈ edges with useEdge ω i, w i) / draws.card =
      ∑ i ∈ edges, ((draws.filter (fun ω => useEdge ω i)).card : ℝ) / draws.card * w i := by
  simp_rw [sum_filter]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- At most 3r steps for each draw imply the needed ℓ¹ bound. -/
theorem total_incidence {Ω : Type*} (draws : Finset Ω) (edges : Finset ι)
    (useEdge : Ω → ι → Prop) [∀ ω i, Decidable (useEdge ω i)] {r : ℝ}
    (hne : draws.Nonempty)
    (hsteps : ∀ ω ∈ draws, ((edges.filter (useEdge ω)).card : ℝ) ≤ 3 * r) :
    ∑ i ∈ edges, ((draws.filter (fun ω => useEdge ω i)).card : ℝ) / draws.card ≤ 3 * r := by
  have H := expected_sum draws edges useEdge (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at H
  rw [← H, div_le_iff₀ (by exact_mod_cast card_pos.mpr hne : (0:ℝ) < draws.card)]
  simpa [nsmul_eq_mul, mul_comm] using sum_le_card_nsmul draws _ _ hsteps

/-- The small-shell cutoff falls inside the local pressure region. -/
theorem local_radius {r : ℝ} (hL : 64 ≤ L) (hr : r ≤ L ^ ((1:ℝ) / 3)) :
    2 * r ≤ L / 8 := by
  have lp : 0 < L := by linarith
  have h : L ^ ((1:ℝ) / 3) ≤ L / 16 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast lp.le, show (1:ℝ) / 3 * (↑(3:ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one, div_pow]
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hL 2
    linarith only [mul_le_mul_of_nonneg_right hsq lp.le]
  linarith only [h, hr]

/-- Shell-to-leg estimate from incidence and the two spatial budgets. -/
theorem budget_leg (s : Finset ℕ) (E : ℕ → Finset ι) (p : ℕ → ι → ℝ)
    (W : ι → ℝ) {z : ℝ} (hL : 64 ≤ L) (hz : z ≤ 3 * √(12 / L))
    (hH : ∀ i ∈ s, (2:ℝ) ^ i ≤ 2 * L ^ ((3:ℝ) / 2))
    (hp : ∀ i ∈ s, ∀ e ∈ E i, 0 ≤ p i e)
    (hcap : ∀ i ∈ s, ∀ e ∈ E i, p i e ≤ 36 / (2 ^ i) ^ 2)
    (hlen : ∀ i ∈ s, ∑ e ∈ E i, p i e ≤ 3 * 2 ^ i)
    (hW : ∀ e, 0 ≤ W e)
    (hcard : ∀ i ∈ s, ((E i).card : ℝ) ≤ 3 * (4 * 2 ^ i + 1) ^ 3)
    (hnear : ∀ i ∈ s, 2 * 2 ^ i ≤ L / 8 → ∀ e ∈ E i, W e ≤ 12 / L)
    (hfar : ∀ i ∈ s, ∑ e ∈ E i, W e ≤ (4 * 2 ^ i / L + 2) ^ 2) :
    z + ∑ i ∈ s, ∑ e ∈ E i, p i e * √(W e) ≤ 2000 * L ^ (-(1:ℝ) / 6) := by
  have lp : 0 < L := by linarith
  have hcost (i) (hi : i ∈ s) := shell_cost (E i) (p i) W (r := 2 ^ i) (by positivity)
    (hp i hi) (hcap i hi) (hlen i hi) (fun e _ => hW e)
  refine leg_cost s (fun i => ∑ e ∈ E i, p i e * √(W e)) (by linarith) hz hH ?_ ?_
  · intro i hi hir
    refine near_shell _ _ _ (by positivity : 0 < (2:ℝ) ^ i) lp ?_
      (hnear i hi (local_radius hL hir)) (hcost i hi)
    have h1 : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have h2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 4 * 2 ^ i + 1)
      (by linarith only [h1] : (4:ℝ) * 2 ^ i + 1 ≤ 5 * 2 ^ i) 3
    linarith only [hcard i hi, h2]
  · intro i hi _
    exact far_shell _ _ _ (by positivity : 0 < (2:ℝ) ^ i) lp (hfar i hi) (hcost i hi)


/-- Expected cost of a leg under a finite uniform draw. The event that a
particular edge is used is allowed to be dependent on every other such
event. `incidence_product` supplies the pointwise cap on these events. -/
theorem uniform_leg {Ω : Type*} (draws : Finset Ω) (hne : draws.Nonempty)
    (s : Finset ℕ) (E : ℕ → Finset ι) (used : ℕ → Ω → ι → Prop)
    [∀ i ω e, Decidable (used i ω e)] (W : ι → ℝ) (initial cost : Ω → ℝ)
    (hL : 64 ≤ L) (hz : ∀ ω ∈ draws, initial ω ≤ 3 * √(12 / L))
    (hH : ∀ i ∈ s, (2:ℝ) ^ i ≤ 2 * L ^ ((3:ℝ) / 2))
    (hcap : ∀ i ∈ s, ∀ e ∈ E i,
      ((draws.filter (fun ω => used i ω e)).card : ℝ) / draws.card ≤ 36 / (2 ^ i) ^ 2)
    (hlen : ∀ i ∈ s, ∀ ω ∈ draws,
      (((E i).filter (used i ω)).card : ℝ) ≤ 3 * 2 ^ i)
    (hW : ∀ e, 0 ≤ W e)
    (hcard : ∀ i ∈ s, ((E i).card : ℝ) ≤ 3 * (4 * 2 ^ i + 1) ^ 3)
    (hnear : ∀ i ∈ s, 2 * 2 ^ i ≤ L / 8 → ∀ e ∈ E i, W e ≤ 12 / L)
    (hfar : ∀ i ∈ s, ∑ e ∈ E i, W e ≤ (4 * 2 ^ i / L + 2) ^ 2)
    (hc : ∀ ω ∈ draws,
      cost ω ≤ initial ω + ∑ i ∈ s, ∑ e ∈ E i with used i ω e, √(W e)) :
    ∑ ω ∈ draws, cost ω ≤ draws.card * (2000 * L ^ (-(1:ℝ) / 6)) := by
  let p := fun i e => ((draws.filter (fun ω => used i ω e)).card : ℝ) / draws.card
  have hp : (0:ℝ) < draws.card := by exact_mod_cast card_pos.mpr hne
  have h0 : (∑ ω ∈ draws, initial ω) / draws.card ≤ 3 * √(12 / L) := by
    rw [div_le_iff₀' hp]
    simpa [nsmul_eq_mul] using sum_le_card_nsmul draws initial _ hz
  have H := budget_leg s E p W hL h0 hH (fun _ _ _ _ => by unfold p; positivity)
    hcap (fun i hi => total_incidence draws (E i) (used i) hne (hlen i hi))
    hW hcard hnear hfar
  refine (sum_le_sum hc).trans ?_
  rw [← div_le_iff₀' hp, sum_add_distrib, add_div, sum_comm, sum_div (s := s)]
  refine le_trans (le_of_eq ?_) H
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  exact expected_sum draws (E i) (used i) (fun e => √(W e))

/-! ### Assembly for a family of targets -/

/-- Cold comparison for a family of paths. Different targets may use
different draws, edges, losses and coupling values. The final observable
X is at one common coupling. The two one-edge inequalities can be
supplied by `one_detour`, with k=26 or k=37 depending on the window. -/
theorem cold_comparison {τ Ω : Type*} (targets : Finset τ) (draws : Finset Ω)
    (edges : τ → Ω → Finset ι) (d : τ → ι → ℝ → ℝ)
    (left right : τ → Ω → ℝ) (restored mid base : τ → ℝ → ℝ)
    (finalG : τ → ℝ) {k X : ℝ} (hk : 0 < k)
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ) (hlen : b - a = δ / 2)
    (hd : 128 * c ^ (-(3:ℝ) / 4) * L ^ (-(1:ℝ) / 12) ≤ δ)
    (hne : draws.Nonempty) (hcard : L ≤ (targets.card : ℝ))
    (hleft : ∀ w ∈ targets, ∑ ω ∈ draws, left w ω ≤
      draws.card * (2000 * L ^ (-(1:ℝ) / 6)))
    (hright : ∀ w ∈ targets, ∑ ω ∈ draws, right w ω ≤
      draws.card * (2000 * L ^ (-(1:ℝ) / 6)))
    (hcost : ∀ w ∈ targets, ∀ ω ∈ draws,
      ∑ i ∈ edges w ω, √(∫ t in a..b, d w i t) ≤ left w ω + right w ω)
    (hcont : ∀ w ∈ targets, ∀ i, Continuous (d w i))
    (hpos : ∀ w ∈ targets, ∀ i, ∀ t ∈ Set.Icc a b, 0 ≤ d w i t)
    (hpath : ∀ w ∈ targets, ∀ ω ∈ draws, ∀ t ∈ Set.Icc a b,
      (c * δ) ^ 3 - 3 * (∑ i ∈ edges w ω, √(d w i t)) ^ 2 ≤ restored w t ^ 3)
    (h₁ : ∀ w ∈ targets, ∀ t ∈ Set.Icc a b, restored w t ≤ k * mid w t)
    (h₂ : ∀ w ∈ targets, ∀ t ∈ Set.Icc a b, mid w t ≤ k * base w t)
    (hmon : ∀ w ∈ targets, ∀ t ∈ Set.Icc a b, base w t ≤ finalG w)
    (hX : ∑ w ∈ targets, finalG w ≤ X) :
    c * δ * L / (2 * k ^ 2) ≤ X := by
  refine cold_sum targets finalG (by positivity) hcard ?_ hX
  intro w hw
  obtain ⟨ω, hω, H⟩ := common_endpoint draws hne (left w) (right w) (hleft w hw) (hright w hw)
  obtain ⟨t, ht, ht'⟩ := cold_target (edges w ω) (d w) (restored w) hL hc hδ hlen hd
    (fun i _ => hcont w hw i) (fun i _ => hpos w hw i)
    ((hcost w hw ω hω).trans H) (hpath w hw ω hω)
  exact undo_pair hk ht' (h₁ w hw t ht) (h₂ w hw t ht) (hmon w hw t ht)


/-- The order L^(-1/12) leaves an increasing factor L^(11/12) in the
crossing test. The quantified implication is uniform in the second block. -/
theorem eventual_crossing {k D : ℝ} (hc : 0 < c) (hD : 0 < D) (hk : 0 < k) :
    ∀ᶠ l : ℝ in Filter.atTop, ∀ X F : ℝ,
      c * (D * l ^ (-(1:ℝ) / 12)) * l / (2 * k ^ 2) ≤ X →
      5 * (1 / 6 : ℝ) ^ 7 * X ≤ F → 1 < F := by
  let C := 5 * (1 / 6 : ℝ) ^ 7 * c * D / (2 * k ^ 2)
  have cp : 0 < C := by unfold C; positivity
  have H := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 11 / 12)).eventually
    (Filter.eventually_gt_atTop (1 / C))
  filter_upwards [H, Filter.eventually_gt_atTop (0:ℝ)] with l hl hlp
  intro X F hX hF
  change 1 / C < l ^ ((11:ℝ) / 12) at hl
  calc
    1 < C * l ^ ((11:ℝ) / 12) := (div_lt_iff₀' cp).mp hl
    _ = 5 * (1 / 6 : ℝ) ^ 7 *
        (c * (D * l ^ (-(1:ℝ) / 12)) * l / (2 * k ^ 2)) := by
      rw [show (11:ℝ) / 12 = -1 / 12 + 1 by norm_num, Real.rpow_add_one hlp.ne']
      unfold C
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hX (by positivity)).trans hF

end CubicLimit.Geometry


