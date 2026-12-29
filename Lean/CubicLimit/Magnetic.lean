import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Magnetic response on a tree of factors. The transfer law, its directional
derivatives and the ferromagnetic comparisons are inputs. -/
namespace CubicLimit.Magnetic
open Filter Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def ray (f : ι → ℝ) (s : ℝ) (i : ι) := s * f i

def row (A f : ι → ℝ) (i : ι) : ℝ := A i * ((∑ j, f j) - f i)

omit [Nonempty ι] in
theorem direction {A f : ι → ℝ}
    (hA : ∀ i, 0 < A i) (hf : ∀ i, f i = A i / (1 + A i)) (i : ι) :
    row A f i - f i = A i * ((∑ j, f j) - 1) := by
  have hn := hA i
  have hh : f i * (1 + A i) = A i := (eq_div_iff (by positivity)).mp (hf i)
  unfold row
  linarith

omit [Nonempty ι] in
theorem signs {A f : ι → ℝ} (hA : ∀ i, 0 < A i)
    (hf : ∀ i, f i = A i / (1 + A i)) :
    ((∑ j, f j) < 1 → ∀ i, row A f i < f i) ∧
    (1 < (∑ j, f j) → ∀ i, f i < row A f i) := by
  constructor
  · intro h i
    linarith [direction hA hf i, mul_neg_of_pos_of_neg (hA i) (sub_neg.mpr h)]
  · intro h i
    linarith [direction hA hf i, mul_pos (hA i) (sub_pos.mpr h)]

/-- A common factor larger than one from finitely many directional derivatives. -/
theorem expand {G : (ι → ℝ) → (ι → ℝ)} {f m : ι → ℝ}
    (hp : ∀ i, 0 < f i) (hg : ∀ i, f i < m i)
    (hz : ∀ i, G (ray f 0) i = 0)
    (der : ∀ i, HasDerivAt (fun s => G (ray f s) i) (m i) 0) :
    ∃ c ε : ℝ, 1 < c ∧ 0 < ε ∧
      ∀ s : ℝ, 0 < s → s ≤ ε → ray f (c*s) ≤ G (ray f s) := by
  let r := fun i => m i / f i
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have hr : 1 < r j := (one_lt_div (hp j)).mpr (hg j)
  let c := (1 + r j)/2
  have hc : 1 < c := by unfold c; linarith
  have hh (i : ι) : c * f i < m i := by
    apply (lt_div_iff₀ (hp i)).mp
    exact lt_of_lt_of_le (by unfold c; linarith : c < r j) (hj i (Finset.mem_univ _))
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, c * f i < G (ray f s) i / s := by
    apply eventually_all.mpr
    intro i
    have H := (hasDerivAt_iff_tendsto_slope.mp (der i)).mono_left
      (nhdsGT_le_nhdsNE (0:ℝ))
    have ht := H.eventually (lt_mem_nhds (hh i))
    filter_upwards [ht] with x hx
    simpa [slope_def_field,hz] using hx
  obtain ⟨ε,hε,hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp small
  refine ⟨c,ε,hc,hε,?_⟩
  intro s hs hs' i
  have h := (lt_div_iff₀ hs).mp (hsmall (show s ∈ Set.Ioc (0:ℝ) ε from ⟨hs,hs'⟩) i)
  unfold ray
  convert h.le using 1
  ring

/- The depth needed here may depend on the starting vector. -/
omit [Fintype ι] [Nonempty ι] in
theorem reach {F G : (ι → ℝ) → (ι → ℝ)} {f x : ι → ℝ} {c ε s : ℝ}
    (hf : ∀ i, 0 < f i) (hc : 1 < c) (hs : 0 < s)
    (hx : ray f s ≤ x) (mono : Monotone F) (major : ∀ y, G y ≤ F y)
    (step : ∀ a, 0 < a → a ≤ ε → ray f (c*a) ≤ G (ray f a)) :
    ∃ n : ℕ, ray f ε ≤ F^[n] x := by
  by_contra! h
  have hc' : 0 < c := by linarith
  have hb (n : ℕ) : ray f (c^n * s) ≤ F^[n] x := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have he : c^n*s ≤ ε := by
        by_contra! h'
        exact h n (le_trans (fun i => mul_le_mul_of_nonneg_right h'.le (hf i).le) ih)
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (step _ (by positivity) he).trans ((major _).trans (mono ih))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (ε/s) hc
  exact h n (le_trans (fun i => mul_le_mul_of_nonneg_right
      ((div_lt_iff₀ hs).mp hn).le (hf i).le) (hb n))

end
end CubicLimit.Magnetic

