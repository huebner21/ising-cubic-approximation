import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Strict overlap and attainment by successive binary choices.
The set of selected indices is ordered by inclusion. The application takes
F = -χ. Locality is stated as a finite prefix estimate, so there is no
dependence on a choice of topology for the power set. -/
namespace CubicLimit
open Set
noncomputable section

def Local (F : Set ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ S T : Set ℕ,
    (∀ i < n, i ∈ S ↔ i ∈ T) → |F S - F T| < ε

def ceiling (n : ℕ) (S : Set ℕ) := S ∪ Ici n

/-- Each later decision in a finite family has a guaranteed effect, independent
of the other decisions. -/
theorem batch {F : Set ℕ → ℝ} {a : ℝ} (S : Set ℕ) (T : Finset ℕ)
    (disj : ∀ i ∈ T, i ∉ S)
    (gain : ∀ i ∈ T, ∀ U : Set ℕ, i ∉ U → a ≤ F (insert i U) - F U) :
    (T.card : ℝ) * a ≤ F (S ∪ (T : Set ℕ)) - F S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have h := ih (fun j hj => disj j (Finset.mem_insert_of_mem hj))
      (fun j hj => gain j (Finset.mem_insert_of_mem hj))
    have skip : i ∉ S ∪ (T : Set ℕ) := by
      exact fun he => he.elim (disj i (Finset.mem_insert_self _ _)) hi
    have h' := gain i (Finset.mem_insert_self _ _) _ skip
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, Finset.coe_insert,
        union_insert]
    linarith

/-- Strict overlap of two consecutive subintervals for each initial segment. -/
def Overlap (F : Set ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ S : Set ℕ, S ⊆ Iio n → F (insert n S) < F (ceiling (n+1) S)

theorem overlap_of_batch {F : Set ℕ → ℝ} (mono : Monotone F)
    (witness : ∀ n : ℕ, ∃ (T : Finset ℕ) (a b : ℝ),
      (∀ i ∈ T, n < i) ∧
      (∀ i ∈ T, ∀ U : Set ℕ, i ∉ U → a ≤ F (insert i U) - F U) ∧
      (∀ U : Set ℕ, n ∉ U → F (insert n U) - F U ≤ b) ∧
      b < (T.card : ℝ) * a) : Overlap F := by
  intro n S hs
  obtain ⟨T,a,b,future,hgain,hcost,hgap⟩ := witness n
  have he := batch S T (fun i hi hd => (lt_asymm (future i hi) (hs hd))) hgain
  have hc := hcost S (fun hn => lt_irrefl n (hs hn))
  have sub : S ∪ (T : Set ℕ) ⊆ ceiling (n+1) S :=
    union_subset_union (Subset.refl _) (fun i hi => Nat.succ_le_of_lt (future i hi))
  have step : F (S ∪ (T : Set ℕ)) ≤ F (ceiling (n+1) S) := mono sub
  linarith

/-- The order-theoretic construction uses a classical comparison.
The paper gives a different, effective choice using the *strict* overlap. -/
def choosePrefix (F : Set ℕ → ℝ) (x : ℝ) : ℕ → Set ℕ
  | 0 => ∅
  | n+1 => let S := choosePrefix F x n
           if F (insert n S) ≤ x then insert n S else S

theorem prefix_bounds {F : Set ℕ → ℝ} {x : ℝ} (ov : Overlap F)
    (lo : F ∅ ≤ x) (hi : x ≤ F univ) (n : ℕ) :
    let S := choosePrefix F x n
    S ⊆ Iio n ∧ F S ≤ x ∧ x ≤ F (ceiling n S) := by
  induction n with
  | zero =>
    have h : ceiling 0 ∅ = univ := by ext; simp [ceiling]
    simpa only [choosePrefix,h] using And.intro (empty_subset (Iio (0:ℕ))) ⟨lo,hi⟩
  | succ n ih =>
    obtain ⟨hs,hl,hr⟩ := ih
    let S := choosePrefix F x n
    have hsub : S ⊆ Iio (n+1) := fun i hi' => Nat.lt_succ_of_lt (hs hi')
    have same : ceiling (n+1) (insert n S) = ceiling n S := by
      ext i
      simp only [ceiling, mem_union, mem_insert_iff, mem_Ici]
      by_cases h : i ∈ S
      · simp [h]
      · simp only [h, or_false, false_or]; omega
    change x ≤ F (ceiling n S) at hr
    rw [choosePrefix]
    dsimp only
    split
    · exact ⟨insert_subset (Nat.lt_succ_self n) hsub, by assumption, same.symm ▸ hr⟩
    · exact ⟨hsub,hl,le_trans (le_of_not_ge (by assumption)) (ov n S hs).le⟩

theorem certified_step {a b c d x : ℝ} (overlap : c < b)
    (lo : a ≤ x) (hi : x ≤ d) :
    (x < b ∨ c < x) ∧ (x < b → x ∈ Icc a b) ∧ (c < x → x ∈ Icc c d) :=
  ⟨by by_cases h : x < b; exact Or.inl h; exact Or.inr (overlap.trans_le (le_of_not_gt h)), fun h => ⟨lo,h.le⟩, fun h => ⟨h.le,hi⟩⟩

theorem limit_sandwich (F : Set ℕ → ℝ) (x : ℝ) (n : ℕ) :
    let S := ⋃ i, choosePrefix F x i
    choosePrefix F x n ⊆ S ∧ S ⊆ ceiling n (choosePrefix F x n) := by
  have inc : Monotone (choosePrefix F x) := monotone_nat_of_le_succ (by
    intro i
    rw [choosePrefix]
    split
    · exact subset_insert _ _
    · exact le_rfl)
  refine ⟨subset_iUnion _ n, iUnion_subset (fun i => ?_)⟩
  induction i with
  | zero => rw [choosePrefix]; exact empty_subset _
  | succ i ih =>
    by_cases h : i < n
    · exact Subset.trans (inc h) (subset_union_left)
    rw [choosePrefix]
    split
    · exact insert_subset (Or.inr (le_of_not_gt h)) ih
    · exact ih

theorem attain {F : Set ℕ → ℝ} (loc : Local F) (ov : Overlap F)
    {x : ℝ} (lo : F ∅ ≤ x) (hi : x ≤ F univ) : ∃ S, F S = x := by
  let S := ⋃ i, choosePrefix F x i
  refine ⟨S, ?_⟩
  by_contra h
  obtain ⟨n,hclose⟩ := loc |F S - x| (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨_,hl,hr⟩ := prefix_bounds ov lo hi n
  obtain ⟨hls,hsr⟩ := limit_sandwich F x n
  have low : ∀ i < n, i ∈ S ↔ i ∈ choosePrefix F x n := by
    intro i hi'
    exact ⟨fun h' => (hsr h').resolve_right (not_le_of_gt hi'),fun h' => hls h'⟩
  have high : ∀ i < n, i ∈ S ↔ i ∈ ceiling n (choosePrefix F x n) := by
    intro i hi'
    exact ⟨fun h' => hsr h',fun h' => hls (h'.resolve_right (not_le_of_gt hi'))⟩
  rcases le_total x (F S) with hp|hp
  · have hh := hclose _ _ low
    rw [abs_of_nonneg (sub_nonneg.mpr hp)] at hh
    linarith [le_abs_self (F S - F (choosePrefix F x n))]
  · have hh := hclose _ _ high
    rw [abs_of_nonpos (sub_nonpos.mpr hp)] at hh
    linarith [neg_le_abs (F S - F (ceiling n (choosePrefix F x n)))]

theorem interval_image {F : Set ℕ → ℝ} (mono : Monotone F) (loc : Local F)
    (ov : Overlap F) : range F = Icc (F ∅) (F univ) := by
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨mono (empty_subset _),mono (subset_univ _)⟩
  · exact fun h => attain loc ov h.1 h.2

end
end CubicLimit
