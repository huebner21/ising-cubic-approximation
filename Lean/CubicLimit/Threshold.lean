import CubicLimit.Lamp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CubicLimit.Threshold
open Set
noncomputable section

theorem attachment {m c t : ℝ} (hm : 0 < m) :
    let same := m + t^2*c
    let opposite := m - t^2*c
    (same-opposite)/(same+opposite) = t^2*(c/m) := by
  dsimp
  rw [show m + t^2*c + (m-t^2*c) = 2*m by ring]
  field_simp
  ring

theorem segment_bounds {t r s : ℝ} (ht : 0 < t) (h : t^3 ≤ r) (hu : r ≤ 1)
    (hs : s = t^2*r) : t^5 ≤ s ∧ s ≤ t^2 := by
  subst s
  constructor
  · rw [show t^5 = t^2*t^3 by ring]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · exact mul_le_of_le_one_right (by positivity) hu

/-- R is the isolated susceptibility, U the sum after adjoining k free moves. -/
theorem product_law {R k s U : ℝ} (hs : 0 < s)
    (hd : 0 < 1+s-k*s*R)
    (he : U = R + s*(k*R*U-(U-R))) :
    U = R / (1 - k*s*R/(1+s)) := by
  have ha : 0 < 1+s := by linarith
  have hp : 0 < 1-k*s*R/(1+s) := sub_pos.mpr ((div_lt_iff₀ ha).mpr (by linarith))
  rw [eq_div_iff hp.ne']
  field_simp
  linarith

theorem free_response {a R S : ℝ} (h : R < S)
    (hR : 0 < 1-a*R) (hS : 0 < 1-a*S) :
    R/(1-a*R) < S/(1-a*S) := by
  rw [div_lt_div_iff₀ hR hS]
  nlinarith

theorem window {t s : ℝ} (h : 1/6 ≤ t) (hu : t ≤ 21/50)
    (hs : t^5 ≤ s) (hv : s ≤ t^2) :
    1/(6:ℝ)^5 ≤ s ∧ s ≤ 441/2500 := by
  constructor
  · apply le_trans _ hs
    convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/6) h 5 using 1
    norm_num
  · nlinarith

theorem block_bounds {t s Y X : ℝ} (hl : 1/6 ≤ t) (hu : t ≤ 21/50)
    (hs : t^5 ≤ s) (hv : s ≤ t^2) (hy : 5*s ≤ Y)
    (hy' : Y ≤ 5*s/(1-4*s)) (hx : 0 ≤ X) :
    5*(1/6:ℝ)^7 * X ≤ t^2*X*Y ∧ t^2*X*Y ≤ (194481/368000)*X := by
  have ⟨a,b⟩ := window hl hu hs hv
  have ty : 5*(1/6:ℝ)^5 ≤ Y := by linarith
  have yy : Y ≤ 2205/736 := hy'.trans ((div_le_iff₀ (by linarith : 0 < 1-4*s)).mpr (by linarith))
  have p : 0 ≤ Y := by linarith
  have q : (1/6:ℝ)^2 ≤ t^2 := by nlinarith
  have w : t^2 ≤ 441/2500 := by nlinarith
  rw [mul_right_comm (t^2) X Y]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hx
    linarith [mul_le_mul q ty (by norm_num) (sq_nonneg t)]
  · apply mul_le_mul_of_nonneg_right _ hx
    linarith [mul_le_mul w yy p (by norm_num)]

set_option maxRecDepth 8000 in
theorem first_level :
    10 ^ 11 * ((6:ℝ)^5) ^ 5 < 2 * (3 / (32 / 25 : ℝ)^4)^1000 := by
  have h : (3 : ℝ) ≤ (3 / (32 / 25 : ℝ) ^ 4) ^ 10 := by norm_num
  rw [show 1000 = 10 * 100 from rfl, pow_mul]
  exact lt_of_lt_of_le (by norm_num : 10 ^ 11 * ((6:ℝ)^5)^5 < 2 * 3 ^ 100)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 100) (by norm_num))

theorem lamp_target {s t X : ℝ} {χ : Set ℕ → ℝ} (hχ : CubicLimit.LampData 1000 s χ)
    (hs : 1/(6:ℝ)^5 ≤ s) (ht : 0 < t) (hx : 0 < X)
    (lo : t^2*X*(χ univ-1) ≤ 1) (hi : 1 ≤ t^2*X*(χ ∅-1)) :
    ∃ E, t^2*X*(χ E-1) = 1 := by
  have pos : 0 < t^2*X := by positivity
  have hb : χ univ ≤ 1+1/(t^2*X) := by
    have := (le_div_iff₀ pos).mpr (show (χ univ-1)*(t^2*X) ≤ 1 by linarith)
    linarith
  have ha : 1+1/(t^2*X) ≤ χ ∅ := by
    have := (div_le_iff₀ pos).mpr (show 1 ≤ (χ ∅-1)*(t^2*X) by linarith)
    linarith
  have ov := CubicLimit.lamp_overlap hχ (by positivity : 0 < (6:ℝ)^5) hs first_level
  obtain ⟨E,hE⟩ := CubicLimit.attain hχ.localχ ov (neg_le_neg ha) (neg_le_neg hb)
  refine ⟨E,?_⟩
  have hh : χ E = 1+1/(t^2*X) := neg_injective hE
  rw [hh]
  field_simp
  ring


/-- Between the two extreme roots a different graph may be used for each target. -/
theorem full_interval {ι : Type*} (F : ι → ℝ → ℝ) (low high : ι) {a b : ℝ}
    (hab : a ≤ b) (cont : ∀ i, ContinuousOn (F i) (Icc a b))
    (mono : ∀ i, StrictMonoOn (F i) (Icc a b))
    (left : F high a < 1) (right : 1 < F low b)
    (sep : ∀ x ∈ Icc a b, F low x < F high x)
    (ran : ∀ x ∈ Icc a b, range (fun i => F i x) = Icc (F low x) (F high x)) :
    ∃ u v, u ∈ Icc a b ∧ v ∈ Icc a b ∧ u < v ∧
      {x | x ∈ Icc a b ∧ ∃ i, F i x = 1} = Icc u v := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc hab (cont high)
    (show (1:ℝ) ∈ Icc (F high a) (F high b) from ⟨left.le,(right.trans (sep b hb)).le⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc hab (cont low)
    (show (1:ℝ) ∈ Icc (F low a) (F low b) from ⟨((sep a ha).trans left).le,right.le⟩)
  have huv : u < v := by
    by_contra! h
    linarith [(mono low).monotoneOn hv hu h,sep u hu]
  refine ⟨u,v,hu,hv,huv,?_⟩
  ext x
  constructor
  · rintro ⟨hx,i,hi⟩
    have h : (1:ℝ) ∈ range (fun j => F j x) := ⟨i,hi⟩
    rw [ran x hx] at h
    constructor
    · by_contra! hh
      linarith [(mono high) hx hu hh, h.2]
    · by_contra! hh
      linarith [(mono low) hv hx hh,h.1]
  · intro hx
    have h : x ∈ Icc a b := ⟨hu.1.trans hx.1,hx.2.trans hv.2⟩
    refine ⟨h,?_⟩
    change (1:ℝ) ∈ range (fun i => F i x)
    rw [ran x h]
    exact ⟨((mono low).monotoneOn h hv hx.2).trans_eq ev,eu.symm.trans_le
      ((mono high).monotoneOn hu h hx.1)⟩

end
end CubicLimit.Threshold
