import CubicLimit.Threshold
import Mathlib.Analysis.SpecificLimits.Basic

/-! Spectral sampling on a folded periodic grid. A half row has n steps.
The zero and Nyquist entries have weight one on the full grid.
The analytic spectral and bulk estimates remain explicit inputs. -/
namespace CubicLimit.Hot
open Finset
noncomputable section

def row (n : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ range n, (f j + f (j+1))

theorem row_add (n m : ℕ) (f : ℕ → ℝ) :
    row (n+m) f = row n f + row m (fun i => f (n+i)) := by
  simp [row, sum_range_add, Nat.add_assoc]

theorem row_formula (n : ℕ) (f : ℕ → ℝ) :
    row n f = 2 * ∑ j ∈ range n, f (j+1) + f 0 - f n := by
  have hh := sum_range_sub f n
  rw [sum_sub_distrib] at hh
  unfold row
  rw [sum_add_distrib]
  linarith

theorem row_lower (n : ℕ) {f : ℕ → ℝ} (hf : Antitone f) :
    2 * n * f n ≤ row n f := by
  calc
    _ = ∑ _j ∈ range n, (f n + f n) := by simp; ring
    _ ≤ _ := sum_le_sum (fun j hj => by
      have h := mem_range.mp hj
      exact add_le_add (hf h.le) (hf h))

theorem blocks (n h : ℕ) {f : ℕ → ℝ} (hf : Antitone f) :
    2*h * (∑ j ∈ range n, f ((j+1)*h)) ≤ row (n*h) f := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [sum_range_succ, Nat.succ_mul, row_add, mul_add]
    exact add_le_add ih (row_lower h (f := fun i => f (n*h+i))
      (fun _ _ hij => hf (Nat.add_le_add_left hij _)))

theorem sampled (n h : ℕ) {f : ℕ → ℝ} (hf : Antitone f) (hn : 0 ≤ f (n*h)) :
    h * (row n (fun i => f (i*h)) - f 0) ≤ row (n*h) f := by
  rw [row_formula, zero_mul]
  nlinarith [blocks n h hf, mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) hn]

/-- At fixed transverse momentum the geometric transfer profile is ordered. -/
theorem profile {r a b : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (hab : b ≤ a) (ha : a ≤ 1) :
    (1-r^2)/(1+r^2-2*r*b) ≤ (1-r^2)/(1+r^2-2*r*a) := by
  have p : 0 < 1+r^2-2*r*a := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]
  exact div_le_div_of_nonneg_left (by nlinarith) p (by nlinarith)

/-- Combining the four frequency regions in dimension three. -/
theorem grid {L M χ C H bulk faces axis origin S X : ℝ}
    (hb : bulk ≤ 1) (hf : faces ≤ H / L)
    (ha : axis ≤ C * Real.sqrt χ / L^2)
    (ho : origin ≤ χ/(L^2*M))
    (hs : S = bulk+faces+axis+origin) (hx : X ≤ 2*S-1) :
    X ≤ 1+2*(H/L+C*Real.sqrt χ/L^2+χ/(L^2*M)) := by linarith

theorem hot_bound {L X F χ B H : ℝ} (hl : 0 < L)
    (hchi : χ ≤ L^4/4) (hax : B*Real.sqrt χ ≤ L^2/8)
    (he : H/L ≤ 1/8)
    (hx : X ≤ 1+2*(H/L+B*Real.sqrt χ/L^2+χ/(L^2*(4*L^2))))
    (hf : F ≤ (194481/368000)*X) : F < 1 := by
  have h1 : B*Real.sqrt χ/L^2 ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2 : χ/(L^2*(4*L^2)) ≤ 1/16 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

theorem subcritical_scale {D C B L χ : ℝ} (hL : 0 < L) (hd : 0 < D)
    (hx : χ ≤ C/(D/L^2)^2) (hc : 4*C ≤ D^2)
    (hb : 64*B^2*C ≤ D^2) (hp : 0 ≤ χ) :
    χ ≤ L^4/4 ∧ B * Real.sqrt χ ≤ L^2/8 := by
  have hh : χ * D^2 ≤ C*L^4 := by
    field_simp at hx
    linarith
  constructor
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ L^4)]
  · have hh' : 64*B^2*χ ≤ L^4 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
      linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 64*B^2),
        mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ L^4)]
    have hsq : (B*Real.sqrt χ)^2 ≤ (L^2/8)^2 := by
      rw [mul_pow,Real.sq_sqrt hp]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)

theorem ordered_shift {x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : 1/x-1/y ≤ a) (ha : a*x ≤ 1/2) : y ≤ 2*x := by
  field_simp at h
  nlinarith [mul_le_mul_of_nonneg_right ha hy.le]

end
end CubicLimit.Hot
