import CubicLimit.Threshold
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Order.OrderClosed

/-! Selection on large scales and numerical consequences of planar crossing estimates.
Index n by the even spacings on the tail where the physical estimates hold. -/
namespace CubicLimit.Limit
open Filter Set
noncomputable section

/-- Rational targets with a prescribed (possibly unreduced) denominator. -/
theorem grid_point {a b : ℝ} {q : ℕ} (hq : 0 < q)
    (wide : 1 < (q:ℝ)*(b-a)) :
    ∃ p : ℤ, (p:ℝ) / q ∈ Ioo a b := by
  have pos : 0 < (q:ℝ) := by exact_mod_cast hq
  refine ⟨⌊a*q⌋ + 1, ?_⟩
  simp only [mem_Ioo, Int.cast_add, Int.cast_one, lt_div_iff₀ pos, div_lt_iff₀ pos]
  constructor
  · exact Int.lt_floor_add_one _
  · nlinarith [Int.floor_le (a*q)]

/-- A fixed positive separation in log response buys inverse-volume width. -/
theorem width {a b c C V : ℝ} (hc : 0 < C) (hv : 0 < V) (f : ℝ → ℝ)
    (gap : c ≤ f b - f a) (lip : f b - f a ≤ (C*V)*(b-a)) :
    c/C / V ≤ b-a := by
  rw [div_le_iff₀ hv, div_le_iff₀ hc]
  nlinarith

theorem extract {ι : Type*} (K : ℕ → ι → ℝ) (u v lo hi : ℕ → ℝ) (x : ℝ)
    (left : Tendsto lo atTop (nhds x)) (right : Tendsto hi atTop (nhds x))
    (bounds : ∀ n, lo n ≤ u n ∧ u n < v n ∧ v n ≤ hi n)
    (realize : ∀ n, Ioo (u n) (v n) ⊆ range (K n))
    (P : ℝ → Prop) (dense : ∀ a b : ℝ, a < b → ∃ z ∈ Ioo a b, P z) :
    ∃ i : ℕ → ι, (∀ n, P (K n (i n))) ∧ Tendsto (fun n => K n (i n)) atTop (nhds x) := by
  have witness : ∀ n, ∃ i, K n i ∈ Ioo (u n) (v n) ∧ P (K n i) := by
    intro n
    obtain ⟨z,h,p⟩ := dense (u n) (v n) (bounds n).2.1
    obtain ⟨i,hi'⟩ := realize n h
    exact ⟨i,by rw [hi']; exact ⟨h,p⟩⟩
  choose i h p using witness
  exact ⟨i,p,tendsto_of_tendsto_of_tendsto_of_le_of_le left right
    (fun n => (bounds n).1.trans (h n).1.le)
    (fun n => (h n).2.le.trans (bounds n).2.2)⟩

theorem rational_dense (a b : ℝ) (h : a < b) :
    ∃ z ∈ Ioo a b, ∃ r : ℚ, (r:ℝ) = z := by
  obtain ⟨r,h1,h2⟩ := exists_rat_btwn h
  exact ⟨r,⟨h1,h2⟩,r,rfl⟩

/-- FKG and the wired-circuit comparison furnish the inputs of this inequality. -/
theorem planar_pair {p q m v w h g c δ : ℝ}
    (hm : 0 ≤ m) (hm2 : c*δ ≤ m^2)
    (hp : m/2 ≤ p) (hq : m/2 ≤ q)
    (hv : 1/2 ≤ v) (hw : 1/2 ≤ w) (hh : 1/2 ≤ h)
    (fkg : p*q*v*w*h ≤ g) : c*δ/32 ≤ g := by
  have t : m/2*(m/2)*(1/2)*(1/2)*(1/2) ≤ p*q*v*w*h := by
    have p0 : 0 ≤ p := by linarith
    have q0 : 0 ≤ q := by linarith
    have v0 : 0 ≤ v := by linarith
    have w0 : 0 ≤ w := by linarith
    gcongr
  linarith

theorem planar_scale {L logL D C u n : ℝ} (hl : 0 < L) (hp : 0 < logL)
    (hc : 0 < C) (hd : 49152*C ≤ D) (hn : 0 ≤ n)
    (scale : u * (D * logL) ≤ C * L) (choice : L ≤ 4096 * (n * u)) :
    12*logL ≤ n := by
  apply le_of_mul_le_mul_left _ (mul_pos hc hl)
  have a := mul_le_mul_of_nonneg_right choice (show 0 ≤ D*logL by
    exact mul_nonneg (by linarith) hp.le)
  have b := mul_le_mul_of_nonneg_left scale hn
  have c := mul_le_mul_of_nonneg_right hd (mul_pos hl hp).le
  linarith

theorem planar_sum {ι : Type*} [Fintype ι] (g : ι → ℝ)
    {c δ D X F b : ℝ} (hd : 0 < D) (hb : 0 < b)
    (est : ∀ i, c*δ/32 ≤ D*g i) (hs : ∑ i, g i ≤ X)
    (bound : b*X ≤ F) (size : 32*D < b*(Fintype.card ι * (c*δ))) : 1 < F := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => est i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hs hd.le)
  have suffices' : 1 < b*X := by
    apply lt_of_mul_lt_mul_left _ hd.le
    nlinarith [mul_le_mul_of_nonneg_left h' hb.le]
  exact suffices'.trans_le bound

end
end CubicLimit.Limit
