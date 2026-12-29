import CubicLimit.Selection

/-! Interior targets can be realized while keeping both extremal completions
strictly on opposite sides at every stage. We start with an arbitrary prefix
so that later choices may vary while preserving any fixed finite decisions. -/

namespace CubicLimit
open Set
noncomputable section

/-- Starting with the first n decisions fixed by A, make j more decisions.
The strict test leaves equality with the right child's lower endpoint in
the interior of the left child. -/
def strictPrefix (F : Set ℕ → ℝ) (x : ℝ) (n : ℕ) (A : Set ℕ) : ℕ → Set ℕ
  | 0 => A
  | j+1 => let S := strictPrefix F x n A j
           if F (insert (n+j) S) < x then insert (n+j) S else S

theorem strict_prefix_bounds {F : Set ℕ → ℝ} {x : ℝ} {n : ℕ} {A : Set ℕ}
    (ov : Overlap F) (ha : A ⊆ Iio n)
    (lo : F A < x) (hi : x < F (ceiling n A)) (j : ℕ) :
    let S := strictPrefix F x n A j
    S ⊆ Iio (n+j) ∧ F S < x ∧ x < F (ceiling (n+j) S) := by
  induction j with
  | zero => exact ⟨ha, lo, hi⟩
  | succ j ih =>
    obtain ⟨hs, hl, hr⟩ := ih
    let S := strictPrefix F x n A j
    have hsub : S ⊆ Iio (n+j+1) := fun i h => Nat.lt_succ_of_lt (hs h)
    have same : ceiling (n+j+1) (insert (n+j) S) = ceiling (n+j) S := by
      ext i
      simp only [ceiling, mem_union, mem_insert_iff, mem_Ici]
      by_cases h : i ∈ S
      · simp [h]
      · simp only [h, or_false, false_or]
        omega
    change x < F (ceiling (n+j) S) at hr
    rw [strictPrefix]
    dsimp only
    split
    · exact ⟨insert_subset (Nat.lt_succ_self _) hsub, by assumption, same.symm ▸ hr⟩
    · exact ⟨hsub, hl, lt_of_le_of_lt (le_of_not_gt (by assumption)) (ov _ S hs)⟩

theorem strict_limit_sandwich (F : Set ℕ → ℝ) (x : ℝ) (n : ℕ) (A : Set ℕ) (j : ℕ) :
    let S := ⋃ i, strictPrefix F x n A i
    strictPrefix F x n A j ⊆ S ∧ S ⊆ ceiling (n+j) (strictPrefix F x n A j) := by
  have inc : Monotone (strictPrefix F x n A) := monotone_nat_of_le_succ (by
    intro i
    rw [strictPrefix]
    split
    · exact subset_insert _ _
    · exact le_rfl)
  refine ⟨subset_iUnion _ j, iUnion_subset (fun i => ?_)⟩
  induction i with
  | zero => exact Subset.trans (inc (Nat.zero_le j)) subset_union_left
  | succ i ih =>
    by_cases h : i < j
    · exact Subset.trans (inc h) subset_union_left
    rw [strictPrefix]
    split
    · exact insert_subset (Or.inr (Nat.add_le_add_left (le_of_not_gt h) n)) ih
    · exact ih

/-- An interior target in a given prefix interval has an extension for
which every further prefix interval still contains the target strictly. -/
theorem strict_attain_from {F : Set ℕ → ℝ} (loc : Local F) (ov : Overlap F)
    {n : ℕ} {A : Set ℕ} (ha : A ⊆ Iio n) {x : ℝ}
    (lo : F A < x) (hi : x < F (ceiling n A)) :
    ∃ S, F S = x ∧ S ∩ Iio n = A ∧ ∀ j : ℕ,
      F (S ∩ Iio (n+j)) < x ∧ x < F (ceiling (n+j) (S ∩ Iio (n+j))) := by
  let S := ⋃ i, strictPrefix F x n A i
  have fixed (j : ℕ) : S ∩ Iio (n+j) = strictPrefix F x n A j := by
    obtain ⟨hls, hsr⟩ := strict_limit_sandwich F x n A j
    refine Subset.antisymm (fun i h => ?_)
      (subset_inter hls (strict_prefix_bounds ov ha lo hi j).1)
    exact (hsr h.1).resolve_right (not_le_of_gt (show i < n+j from h.2))
  refine ⟨S, ?_, fixed 0, fun j => ?_⟩
  · by_contra h
    obtain ⟨j, hclose⟩ := loc |F S - x| (abs_pos.mpr (sub_ne_zero.mpr h))
    obtain ⟨_, hl, hr⟩ := strict_prefix_bounds ov ha lo hi j
    obtain ⟨hls, hsr⟩ := strict_limit_sandwich F x n A j
    have low : ∀ i < j, i ∈ S ↔ i ∈ strictPrefix F x n A j := by
      intro i hij
      exact ⟨fun h' => (hsr h').resolve_right (not_le_of_gt (show i < n+j by omega)),
        fun h' => hls h'⟩
    have high : ∀ i < j, i ∈ S ↔ i ∈ ceiling (n+j) (strictPrefix F x n A j) := by
      intro i hij
      exact ⟨fun h' => hsr h', fun h' =>
        hls (h'.resolve_right (not_le_of_gt (show i < n+j by omega)))⟩
    rcases le_total x (F S) with hp | hp
    · have hh := hclose _ _ low
      rw [abs_of_nonneg (sub_nonneg.mpr hp)] at hh
      linarith [le_abs_self (F S - F (strictPrefix F x n A j))]
    · have hh := hclose _ _ high
      rw [abs_of_nonpos (sub_nonpos.mpr hp)] at hh
      linarith [neg_le_abs (F S - F (ceiling (n+j) (strictPrefix F x n A j)))]
  · rw [fixed]
    exact (strict_prefix_bounds ov ha lo hi j).2

/-- A single realization brackets the target strictly at every finite prefix. -/
theorem strict_attain {F : Set ℕ → ℝ} (loc : Local F) (ov : Overlap F)
    {x : ℝ} (lo : F ∅ < x) (hi : x < F univ) :
    ∃ S, F S = x ∧ ∀ n : ℕ, F (S ∩ Iio n) < x ∧ x < F (ceiling n (S ∩ Iio n)) := by
  have h : ceiling 0 ∅ = univ := by ext; simp [ceiling]
  obtain ⟨S, hs, _, bounds⟩ := strict_attain_from loc ov
    (empty_subset (Iio (0 : ℕ))) lo (by rwa [h])
  exact ⟨S, hs, by simpa only [zero_add] using bounds⟩

/-- Every target between the two extremal completions can be realized
without changing the prefix, including the two endpoints themselves. -/
theorem attain_with_prefix {F : Set ℕ → ℝ} (loc : Local F) (ov : Overlap F)
    {n : ℕ} {A : Set ℕ} (ha : A ⊆ Iio n) {x : ℝ}
    (lo : F A ≤ x) (hi : x ≤ F (ceiling n A)) :
    ∃ S, F S = x ∧ S ∩ Iio n = A := by
  rcases lo.eq_or_lt with h | hl
  · exact ⟨A, h, inter_eq_left.mpr ha⟩
  rcases hi.eq_or_lt with h | hr
  · refine ⟨ceiling n A, h.symm, Subset.antisymm (fun i hi' => ?_)
      (subset_inter subset_union_left ha)⟩
    exact hi'.1.resolve_right (not_le_of_gt (show i < n from hi'.2))
  obtain ⟨S, hs, hA, _⟩ := strict_attain_from loc ov ha hl hr
  exact ⟨S, hs, hA⟩

/-- Every finite prefix of one realization still permits a whole interval
around the target. Its endpoints may depend on the prefix length. -/
theorem interior_prefix_image {F : Set ℕ → ℝ} (loc : Local F) (ov : Overlap F)
    {x : ℝ} (lo : F ∅ < x) (hi : x < F univ) :
    ∃ S, F S = x ∧ ∀ n : ℕ, ∃ a b : ℝ, a < x ∧ x < b ∧
      ∀ y ∈ Icc a b, ∃ T, F T = y ∧ T ∩ Iio n = S ∩ Iio n := by
  obtain ⟨S, hs, bounds⟩ := strict_attain loc ov lo hi
  refine ⟨S, hs, fun n => ?_⟩
  obtain ⟨hl, hr⟩ := bounds n
  exact ⟨_, _, hl, hr, fun _ hy => attain_with_prefix loc ov inter_subset_right hy.1 hy.2⟩

end
end CubicLimit

/-- In a parent interval [a,d] with children [a,b] and [c,d], retain
any margin r allowed by both the parent and half the overlap. -/
theorem CubicLimit.child_margin {a b c d x r : ℝ}
    (l : a + r ≤ x) (h : x + r ≤ d) (gap : 2*r ≤ b-c) :
    (a + r ≤ x ∧ x + r ≤ b) ∨ (c + r ≤ x ∧ x + r ≤ d) := by
  by_cases first : x + r ≤ b
  · exact Or.inl ⟨l, first⟩
  · exact Or.inr ⟨by linarith, h⟩
