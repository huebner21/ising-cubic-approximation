import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite rational obstructions for a shrinking family of intervals.
There is no Ising input or claim of transcendence here. All distances and
denominator bounds below are finite and all interval tests are strict.
-/

namespace CubicLimit.Farey

open Finset

/-- Elementary Dirichlet bound with a strict error, using Q equal boxes.
Compare Mathlib.NumberTheory.DiophantineApproximation.Basic, whose
stronger bound uses a separate endpoint case. -/
theorem midpoint_approx (y : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ r : ℚ, r.den ≤ Q ∧ |y - r| * r.den * Q < 1 := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  let f (i : ℤ) := ⌊Int.fract (y * i) * Q⌋
  have hm : Set.MapsTo f (↑(Icc (0 : ℤ) Q)) (↑(Ico (0 : ℤ) Q)) := by
    intro i _
    apply mem_Ico.mpr
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hQr.le), ?_⟩
    unfold f
    rw [Int.floor_lt, Int.cast_natCast]
    exact mul_lt_of_lt_one_left hQr (Int.fract_lt_one _)
  have hc : #(Ico (0 : ℤ) Q) < #(Icc (0 : ℤ) Q) := by
    rw [Int.card_Ico, Int.card_Icc]
    omega
  obtain ⟨a, ha, b, hb, hne, hab⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  obtain ⟨i, hi, j, hj, hij, he⟩ :
      ∃ i ∈ Icc (0 : ℤ) Q, ∃ j ∈ Icc (0 : ℤ) Q, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, ha, b, hb, h, hab⟩
    · exact ⟨b, hb, a, ha, h, hab.symm⟩
  let k := j - i
  let p := ⌊y * j⌋ - ⌊y * i⌋
  have hk : 0 < k := sub_pos.mpr hij
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  let r : ℚ := p / k
  have hd : (r.den : ℤ) ≤ k := by
    unfold r
    rw [Rat.intCast_div_eq_divInt]
    exact Int.le_of_dvd hk (Rat.den_dvd _ _)
  have hd' : (r.den : ℝ) ≤ k := by exact_mod_cast hd
  refine ⟨r, ?_, ?_⟩
  · have hi' := (mem_Icc.mp hi).1
    have hj' := (mem_Icc.mp hj).2
    unfold k at hd
    omega
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd' (abs_nonneg (y - (r : ℝ)))) hQr.le)
    have hprod : (y - (r : ℝ)) * k * Q =
        Int.fract (y * j) * Q - Int.fract (y * i) * Q := by
      unfold r
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, sub_mul,
        div_mul_cancel₀ _ hkr.ne']
      unfold k p Int.fract
      push_cast
      ring
    rw [← abs_of_pos hkr, ← abs_mul, ← abs_of_pos hQr, ← abs_mul, hprod]
    exact Int.abs_sub_lt_one_of_floor_eq_floor he.symm

/-- Distinct reduced rational numbers have a nonzero integer determinant. -/
theorem separation {r s : ℚ} (hrs : r ≠ s) :
    1 ≤ |(r : ℝ) - s| * r.den * s.den := by
  have hr : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hs : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  let z : ℤ := r.num * s.den - s.num * r.den
  have hz : (z : ℝ) = ((r : ℝ) - s) * r.den * s.den := by
    unfold z
    rw [Rat.cast_def, Rat.cast_def]
    push_cast
    field_simp
  have hn : z ≠ 0 := by
    intro h
    have hne : (r : ℝ) ≠ s := Rat.cast_injective.ne hrs
    have h' := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) hr.ne') hs.ne'
    apply h'
    rw [← hz, h, Int.cast_zero]
  have hbound : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rwa [hz, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hs] at hbound

/-- If every rational with denominator ≤ Q misses the open ball around y,
its midpoint approximant has small denominator. A separate displacement
bound ensures that it is strictly above x. -/
theorem midpoint_obstruction {x y w δ : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hleft : 1 ≤ (y - x) * Q) (hright : y ≤ x + δ)
    (hmiss : ∀ r : ℚ, r.den ≤ Q → w ≤ |y - r|) :
    ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < x + 2 * δ ∧ w * r.den * Q < 1 := by
  obtain ⟨r, hr, h⟩ := midpoint_approx y hQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hden : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hsmall : |y - r| < y - x := by
    apply lt_of_mul_lt_mul_right _ hQr.le
    have hmul := mul_le_mul_of_nonneg_left hden (abs_nonneg (y - (r : ℝ)))
    rw [mul_one] at hmul
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmul hQr.le) (h.trans_le hleft)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hsmall
  refine ⟨r, by linarith, by linarith, ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hmiss r hr) (by positivity)) hQr.le) h

/-- Either extreme of the denominator search produces a rational strictly
above x with denominator below P. The witness need not belong to the
interval in the large denominator case. -/
theorem two_extremes {x y w δ P : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hleft : 1 ≤ (y - x) * Q) (hright : y ≤ x + δ)
    (hw : 0 < w) (hsize : w ≤ y - x) (hprod : 1 ≤ w * P * Q)
    (hextreme : (∃ r : ℚ, (r.den : ℝ) < P ∧ |y - r| < w) ∨
      (∀ r : ℚ, r.den ≤ Q → w ≤ |y - r|)) :
    ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < x + 2 * δ ∧ (r.den : ℝ) < P := by
  rcases hextreme with ⟨r, hden, h⟩ | hmiss
  · obtain ⟨hlo, hhi⟩ := abs_lt.mp h
    exact ⟨r, by linarith, by linarith, hden⟩
  · obtain ⟨r, hlo, hhi, h⟩ := midpoint_obstruction hQ hleft hright hmiss
    refine ⟨r, hlo, hhi, ?_⟩
    exact lt_of_mul_lt_mul_left
      (lt_of_mul_lt_mul_right (h.trans_le hprod) (by positivity)) hw.le

/-- The gap to the right of a rational excludes all denominators up to Q.
This also gives the counterexamples showing sharpness for freely placed intervals. -/
theorem right_gap {r s : ℚ} {w : ℝ} {Q : ℕ} (hw : 0 < w)
    (hsize : w * r.den * Q ≤ 1) (hlo : (r : ℝ) < s) (hhi : (s : ℝ) < r + w) :
    Q < s.den := by
  have hne : r ≠ s := fun h => (ne_of_lt hlo) (by rw [h])
  have hg := separation hne
  rw [abs_of_neg (sub_neg.mpr hlo)] at hg
  have hr : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hs : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hdist : -((r : ℝ) - s) < w := by linarith
  have hbig := hg.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hdist hr) hs)
  have he : (Q : ℝ) < s.den :=
    lt_of_mul_lt_mul_left (hsize.trans_lt hbig) (mul_pos hw hr).le
  exact_mod_cast he

/-- A denominator search in the open interval succeeds up to Q, and
none of the witnesses has denominator below P. -/
def Moderate (y w P : ℝ) (Q : ℕ) : Prop :=
  (∀ r : ℚ, |y - r| < w → P ≤ r.den) ∧ (∃ r : ℚ, r.den ≤ Q ∧ |y - r| < w)

/-- The two ways for the least interior denominator to miss its target range. -/
theorem fail_moderate {y w P : ℝ} {Q : ℕ} (hbad : ¬ Moderate y w P Q) :
    (∃ r : ℚ, (r.den : ℝ) < P ∧ |y - r| < w) ∨ (∀ r : ℚ, r.den ≤ Q → w ≤ |y - r|) := by
  by_cases hmin : ∀ r : ℚ, |y - r| < w → P ≤ r.den
  · right
    intro r hr
    exact le_of_not_gt (fun hm => hbad ⟨hmin, r, hr, hm⟩)
  · obtain ⟨r, hr⟩ := not_forall.mp hmin
    obtain ⟨hin, hden⟩ := Classical.not_imp.mp hr
    exact Or.inl ⟨r, lt_of_not_ge hden, hin⟩

/-- Different denominator cutoffs can be used at neighbouring scales. -/
theorem unique_across {r s : ℚ} {x E F P R : ℝ}
    (hsize : max E F * P * R ≤ 1)
    (hr : x < (r : ℝ)) (hr' : (r : ℝ) < x + E) (hd : (r.den : ℝ) < P)
    (hs : x < (s : ℝ)) (hs' : (s : ℝ) < x + F) (hd' : (s.den : ℝ) < R) :
    r = s := by
  by_contra hne
  have h₁ : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have h₂ : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hE : E ≤ max E F := le_max_left _ _
  have hF : F ≤ max E F := le_max_right _ _
  have hM : 0 < max E F := by linarith
  have hP : 0 < P := h₁.trans hd
  have hdist : |(r : ℝ) - s| < max E F := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hbig := (separation hne).trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hdist h₁) h₂)
  exact (not_lt.mpr hsize) (hbig.trans_le (mul_le_mul
    (mul_le_mul_of_nonneg_left hd.le hM.le) hd'.le h₂.le (mul_pos hM hP).le))

/-- Arbitrarily late blocks consist entirely of moderate denominator searches.
The blocks can be singletons or moving intervals of scales. No arithmetic
condition on the limiting real x is imposed. All hypotheses need only hold
on the chosen tail of scales, which can be reindexed starting at zero. -/
theorem frequent_moderate {ι : Type*} (B : ℕ → Set ι)
    {x : ℝ} {y w δ P : ι → ℝ} {Q : ι → ℕ}
    (hQ : ∀ i, 0 < Q i)
    (hleft : ∀ i, 1 ≤ (y i - x) * Q i) (hright : ∀ i, y i ≤ x + δ i)
    (hw : ∀ i, 0 < w i) (hsize : ∀ i, w i ≤ y i - x)
    (hprod : ∀ i, 1 ≤ w i * P i * Q i)
    (hstep : ∀ n, ∀ i ∈ B n, ∀ j ∈ B (n + 1),
      max (2 * δ i) (2 * δ j) * P i * P j ≤ 1)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∀ i ∈ B n, 2 * δ i < ε)
    (N : ℕ) : ∃ n ≥ N, ∀ i ∈ B n, Moderate (y i) (w i) (P i) (Q i) := by
  classical
  by_contra hnone
  have bad (n : ℕ) (hn : N ≤ n) :
      ∃ i ∈ B n, ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < x + 2 * δ i ∧ (r.den : ℝ) < P i := by
    have h : ¬ ∀ i ∈ B n, Moderate (y i) (w i) (P i) (Q i) :=
      fun h => hnone ⟨n, hn, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨hiB, hbad⟩ := Classical.not_imp.mp hi
    refine ⟨i, hiB, two_extremes (hQ i) (hleft i) (hright i)
      (hw i) (hsize i) (hprod i) ?_⟩
    exact fail_moderate hbad
  obtain ⟨k, hk, r, hr, hu, hd⟩ := bad N le_rfl
  have persist (n : ℕ) (hn : N ≤ n) :
      ∃ i ∈ B n, (r : ℝ) < x + 2 * δ i ∧ (r.den : ℝ) < P i := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨k, hk, hu, hd⟩
    | succ n hn ih =>
      obtain ⟨i, hi, hi', hi''⟩ := ih
      obtain ⟨j, hj, s, hs, hs', hs''⟩ := bad (n + 1) (Nat.le_succ_of_le hn)
      have hrs := unique_across (hstep n i hi j hj) hr hi' hi'' hs hs' hs''
      rw [hrs]
      exact ⟨j, hj, hs', hs''⟩
  obtain ⟨n, hn, hε⟩ := hsmall ((r : ℝ) - x) (sub_pos.mpr hr) N
  obtain ⟨i, hi, hi', _⟩ := persist n hn
  linarith [hε i hi]

/-- Without a sign, the rational witness might literally equal x. -/
theorem unsigned_obstruction {x y w δ P : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hleft : 1 ≤ δ * Q) (hclose : |x - y| ≤ δ)
    (hw : 0 < w) (hsize : w ≤ δ) (hprod : 1 ≤ w * P * Q)
    (hbad : ¬ Moderate y w P Q) :
    ∃ r : ℚ, |x - r| < 2 * δ ∧ (r.den : ℝ) < P := by
  have triangle (r : ℚ) (hr : |y - r| < δ) : |x - r| < 2 * δ := by
    linarith [abs_sub_le x y (r : ℝ)]
  rcases fail_moderate hbad with ⟨r, hd, hin⟩ | hmiss
  · exact ⟨r, triangle r (hin.trans_le hsize), hd⟩
  obtain ⟨r, hr, h⟩ := midpoint_approx y hQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hden : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hsmall : |y - r| < δ := by
    apply lt_of_mul_lt_mul_right _ hQr.le
    have hmul := mul_le_mul_of_nonneg_left hden (abs_nonneg (y - (r : ℝ)))
    rw [mul_one] at hmul
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmul hQr.le) (h.trans_le hleft)
  have hbound : w * r.den * Q < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hmiss r hr) (by positivity)) hQr.le) h
  exact ⟨r, triangle r hsmall, lt_of_mul_lt_mul_left
    (lt_of_mul_lt_mul_right (hbound.trans_le hprod) hQr.le) hw.le⟩

private theorem finite_gap (x : ℝ) {S : Set ℚ} (hS : S.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ S, x < (r : ℝ) → x + ε ≤ (r : ℝ) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun r hr => (Set.notMem_empty r hr).elim⟩
  | @insert s S _ _ ih =>
    obtain ⟨ε, hε, h⟩ := ih
    by_cases hs : x < (s : ℝ)
    · refine ⟨min ε ((s : ℝ) - x), lt_min hε (sub_pos.mpr hs), ?_⟩
      intro r hr hxr
      rcases Set.mem_insert_iff.mp hr with rfl | hr
      · linarith [min_le_right ε ((r : ℝ) - x)]
      · exact le_trans (add_le_add_right (min_le_left _ _) x) (h r hr hxr)
    · refine ⟨ε, hε, ?_⟩
      intro r hr hxr
      rcases Set.mem_insert_iff.mp hr with rfl | hr
      · exact (hs hxr).elim
      · exact h r hr hxr

/-- An arithmetic reduction with no appeal to Roth in Lean. The conclusion
is its rational-approximation hypothesis for the exponent 2 + 1/n. -/
theorem infinitely_many_approximants {ι : Type*} {n : ℕ} (hn : 0 < n)
    {x : ℝ} {y w δ P : ι → ℝ} {Q : ι → ℕ}
    (hQ : ∀ i, 0 < Q i)
    (hleft : ∀ i, 1 ≤ (y i - x) * Q i) (hright : ∀ i, y i ≤ x + δ i)
    (hw : ∀ i, 0 < w i) (hsize : ∀ i, w i ≤ y i - x)
    (hprod : ∀ i, 1 ≤ w i * P i * Q i)
    (hseq : ∀ ε : ℝ, 0 < ε → ∃ i, 2 * δ i < ε ∧
      (2 * δ i) ^ n * P i ^ (2 * n + 1) ≤ 1 ∧ ¬ Moderate (y i) (w i) (P i) (Q i)) :
    Set.Infinite {r : ℚ | x < (r : ℝ) ∧ ((r : ℝ) - x) ^ n * (r.den : ℝ) ^ (2 * n + 1) < 1} := by
  intro hfin
  obtain ⟨ε, hε, hgap⟩ := finite_gap x hfin
  obtain ⟨i, hi, hqual, hbad⟩ := hseq ε hε
  obtain ⟨r, hr, hnear, hden⟩ := two_extremes (hQ i) (hleft i) (hright i)
    (hw i) (hsize i) (hprod i) (fail_moderate hbad)
  have h₀ : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have h₁ : (r : ℝ) - x < 2 * δ i := by linarith
  have h₂ := pow_lt_pow_left₀ h₁ (sub_pos.mpr hr).le hn.ne'
  have h₃ := pow_le_pow_left₀ h₀.le hden.le (2 * n + 1)
  have hδ : 0 < 2 * δ i := (sub_pos.mpr hr).trans h₁
  have hgood : ((r : ℝ) - x) ^ n * (r.den : ℝ) ^ (2 * n + 1) < 1 := by
    apply lt_of_lt_of_le _ hqual
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h₂ (by positivity))
      (mul_le_mul_of_nonneg_left h₃ (by positivity))
  linarith [hgap r ⟨hr, hgood⟩ hr]

/-- For irrationality a weaker test suffices. Here the product of the
approximation radius and the denominator bound can be arbitrarily small. -/
theorem irrational_of_extremes {ι : Type*}
    {x : ℝ} {y w δ P : ι → ℝ} {Q : ι → ℕ}
    (hQ : ∀ i, 0 < Q i)
    (hleft : ∀ i, 1 ≤ (y i - x) * Q i) (hright : ∀ i, y i ≤ x + δ i)
    (hw : ∀ i, 0 < w i) (hsize : ∀ i, w i ≤ y i - x)
    (hprod : ∀ i, 1 ≤ w i * P i * Q i)
    (hseq : ∀ ε : ℝ, 0 < ε → ∃ i, 2 * δ i * P i < ε ∧
      ¬ Moderate (y i) (w i) (P i) (Q i)) : Irrational x := by
  rintro ⟨s, rfl⟩
  have hs : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  obtain ⟨i, hi, hbad⟩ := hseq (1 / s.den) (by positivity)
  obtain ⟨r, hr, hnear, hden⟩ := two_extremes (hQ i) (hleft i) (hright i)
    (hw i) (hsize i) (hprod i) (fail_moderate hbad)
  have hne : r ≠ s := fun h => (ne_of_lt hr) (by rw [h])
  have hg := separation hne
  rw [abs_of_pos (sub_pos.mpr hr)] at hg
  have hδ : 0 < 2 * δ i := by linarith
  have hdist : (r : ℝ) - s ≤ 2 * δ i := by linarith
  have hle := mul_le_mul hdist hden.le (by positivity) hδ.le
  exact (not_lt.mpr (hg.trans (mul_le_mul_of_nonneg_right hle hs.le))) ((lt_div_iff₀ hs).mp hi)

/-- If at least one extreme occurs at every scale of a tail, even allowing
intervals that cross x, then x is rational. The tail is indexed from zero.
This also applies to a sequence of one failed search per moving block. -/
theorem rational_of_persistent_extremes
    {x : ℝ} {y w δ P : ℕ → ℝ} {Q : ℕ → ℕ}
    (hQ : ∀ i, 0 < Q i) (hleft : ∀ i, 1 ≤ δ i * Q i)
    (hclose : ∀ i, |x - y i| ≤ δ i) (hw : ∀ i, 0 < w i)
    (hsize : ∀ i, w i ≤ δ i) (hprod : ∀ i, 1 ≤ w i * P i * Q i)
    (hstep : ∀ i, 2 * max (2 * δ i) (2 * δ (i + 1)) * P i * P (i + 1) ≤ 1)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, 2 * δ n < ε)
    (hbad : ∀ i, ¬ Moderate (y i) (w i) (P i) (Q i)) :
    ∃ r : ℚ, x = (r : ℝ) := by
  classical
  have witnesses (i : ℕ) : ∃ r : ℚ, |x - r| < 2 * δ i ∧ (r.den : ℝ) < P i :=
    unsigned_obstruction (hQ i) (hleft i) (hclose i) (hw i) (hsize i) (hprod i) (hbad i)
  let r (i : ℕ) := Classical.choose (witnesses i)
  have spec (i : ℕ) : |x - (r i : ℝ)| < 2 * δ i ∧ ((r i).den : ℝ) < P i :=
    Classical.choose_spec (witnesses i)
  have step (i : ℕ) : r i = r (i + 1) := by
    let m := max (2 * δ i) (2 * δ (i + 1))
    have h : max (2 * m) (2 * m) * P i * P (i + 1) ≤ 1 := by
      rw [max_self]
      exact hstep i
    have h₁ : 2 * δ i ≤ m := le_max_left _ _
    have h₂ : 2 * δ (i + 1) ≤ m := le_max_right _ _
    obtain ⟨hl, hu⟩ := abs_lt.mp (spec i).1
    obtain ⟨hl', hu'⟩ := abs_lt.mp (spec (i + 1)).1
    exact unique_across (x := x - m) h (by linarith) (by linarith) (spec i).2
      (by linarith) (by linarith) (spec (i + 1)).2
  have same (i : ℕ) : r 0 = r i := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih.trans (step i)
  refine ⟨r 0, ?_⟩
  by_contra hn
  obtain ⟨n, hn'⟩ := hsmall _ (abs_pos.mpr (sub_ne_zero.mpr hn))
  rw [same n] at hn'
  exact (not_lt.mpr hn'.le) (spec n).1

end CubicLimit.Farey
