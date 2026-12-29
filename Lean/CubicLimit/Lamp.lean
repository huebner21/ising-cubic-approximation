import CubicLimit.Selection
import CubicLimit.Estimates

/-! A single-temperature version of the argument. Given the signed variation
bounds and the empty relation value, we construct a solution of (4). All
assumptions on the physical susceptibility are displayed in LampData. -/
namespace CubicLimit
open Set
noncomputable section

structure LampData (N : ℕ) (t : ℝ) (χ : Set ℕ → ℝ) where
  level : ℕ → ℕ
  first : level 0 = N
  start : ∀ i, N ≤ level i
  later : ∀ i, ∃ T : Finset ℕ,
    2 * 3 ^ level i ≤ T.card ∧ ∀ j ∈ T, i < j ∧ level j = level i + 1
  tree : χ ∅ = (1 + t) / (1 - 4 * t)
  dec : Antitone χ
  localχ : Local (fun S => -χ S)
  change : ∀ i S, i ∉ S →
    t ^ (4 * level i + 4) ≤ χ S - χ (insert i S) ∧
    χ S - χ (insert i S) ≤ 10 ^ 11 * t ^ (4 * level i + 3) * (32 / 25) ^ (4 * level i)

theorem lamp_overlap {N : ℕ} {t D : ℝ} {χ : Set ℕ → ℝ} (h : LampData N t χ)
    (hD : 0 < D) (ht : 1 / D ≤ t)
    (hN : 10 ^ 11 * D ^ 5 < 2 * (3 / (32 / 25 : ℝ) ^ 4) ^ N) :
    Overlap (fun S => -χ S) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  apply overlap_of_batch (fun _ _ hab => neg_le_neg (h.dec hab))
  intro i
  obtain ⟨T,card,later⟩ := h.later i
  refine ⟨T,t^(4*h.level i + 8),10^11*t^(4*h.level i+3)*(32/25)^(4*h.level i),
    fun j hj => (later j hj).1,?_,?_,?_⟩
  · intro j hj S hs
    have low := (h.change j S hs).1
    rw [(later j hj).2, show 4 * (h.level i + 1) + 4 = 4 * h.level i + 8 by omega] at low
    linarith
  · intro S hs
    linarith [(h.change i S hs).2]
  · have card' : 2 * (3:ℝ) ^ h.level i ≤ T.card := by exact_mod_cast card
    exact (overlap_bound (h.start i) hD ht hN).trans_le
      (mul_le_mul_of_nonneg_right card' (by positivity))


end
end CubicLimit
