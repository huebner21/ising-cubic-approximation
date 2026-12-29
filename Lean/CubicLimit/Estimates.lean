import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace CubicLimit

/-- The next level has enough total variation to cover a change at the
present level. Here D denotes d−1 and N is the first allowed length. -/
theorem overlap_bound {n N : ℕ} {t D : ℝ} (hn : N ≤ n) (hD : 0 < D)
    (ht : 1 / D ≤ t) (hN : 10 ^ 11 * D ^ 5 < 2 * (3 / (32 / 25 : ℝ) ^ 4) ^ N) :
    10 ^ 11 * t ^ (4 * n + 3) * (32 / 25) ^ (4 * n) <
      2 * 3 ^ n * t ^ (4 * n + 8) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hDt : 1 ≤ D * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hD).mp ht
  have hratio : 1 ≤ 3 / (32 / 25 : ℝ) ^ 4 := by norm_num
  have hn' := hN.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio hn) (by norm_num))
  rw [div_pow, ← pow_mul, ← mul_div_assoc] at hn'
  have hc := (lt_div_iff₀ (by positivity)).mp hn'
  calc
    _ ≤ 10 ^ 11 * t ^ (4 * n + 3) * (32 / 25) ^ (4 * n) * (D * t) ^ 5 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hDt)
    _ = (10 ^ 11 * D ^ 5 * (32 / 25) ^ (4 * n)) * t ^ (4 * n + 8) := by ring
    _ < _ := mul_lt_mul_of_pos_right hc (by positivity)

/-- The integer test in Theorem 1 at d = 6 and N = 300. -/
theorem start_six : 10 ^ 11 * (5 : ℝ) ^ 5 < 2 * (3 / (32 / 25 : ℝ) ^ 4) ^ 300 := by
  have h : (3 : ℝ) ≤ (3 / (32 / 25 : ℝ) ^ 4) ^ 10 := by norm_num
  rw [show 300 = 10 * 30 from rfl, pow_mul]
  exact lt_of_lt_of_le (by norm_num : 10 ^ 11 * (5 : ℝ) ^ 5 < 2 * 3 ^ 30)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 30) (by norm_num))

/-- Equation (8) gives strict overlap at every length from 300 on. -/
theorem overlap_six {n : ℕ} {t : ℝ} (hn : 300 ≤ n) (ht : 1 / 5 ≤ t) :
    10 ^ 11 * t ^ (4 * n + 3) * (32 / 25) ^ (4 * n) <
      2 * 3 ^ n * t ^ (4 * n + 8) :=
  overlap_bound hn (by norm_num : (0 : ℝ) < 5) ht start_six

/-! Bounds for the radial series used in (7). -/

noncomputable def walkA (z : ℝ) : ℝ := 1 - z + 4 * z ^ 2

noncomputable def walkRho (z : ℝ) : ℝ :=
  2 * z / (walkA z + Real.sqrt (walkA z ^ 2 - 12 * z ^ 2))

noncomputable def walkGreen (n : ℕ) (z : ℝ) : ℝ :=
  (1 - z ^ 2) * walkRho z ^ n / (walkA z - 4 * z * walkRho z)

/-- The smaller radial root is at most (256/201)z. -/
theorem walkRho_bounds {z : ℝ} (hz : 0 < z) (hu : z ≤ 2211 / 10000) :
    0 < walkRho z ∧ walkRho z ≤ (256 / 201) * z := by
  have ha : 0 < walkA z := by unfold walkA; nlinarith
  have hden : 0 < walkA z + Real.sqrt (walkA z ^ 2 - 12 * z ^ 2) := by positivity
  have htest : 201 / 256 ≤ walkA z - 3 * (256 / 201) * z ^ 2 := by
    have hh : 0 ≤ 1 - (4 - 3 * (256 / 201)) * (2211 / 10000 + z) := by linarith
    unfold walkA
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hh]
  have hs : 201 / 128 - walkA z ≤ Real.sqrt (walkA z ^ 2 - 12 * z ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [htest]
  unfold walkRho
  refine ⟨by positivity, (div_le_iff₀ hden).mpr ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hs hz.le]

/-- At the tilted argument z = 201t/200, the series is geometrically small. -/
theorem walkGreen_bounds (n : ℕ) {t : ℝ} (ht : 0 < t) (hu : t ≤ 11 / 50) :
    0 ≤ walkGreen n (201 / 200 * t) ∧
      walkGreen n (201 / 200 * t) ≤ 2 * (32 / 25 * t) ^ n := by
  let z := 201 / 200 * t
  have hz : 0 < z := by unfold z; positivity
  have hzu : z ≤ 2211 / 10000 := by unfold z; linarith
  obtain ⟨hr, hr'⟩ := walkRho_bounds hz hzu
  have hd : 1 / 2 ≤ walkA z - 4 * z * walkRho z := by
    unfold walkA
    nlinarith [mul_le_mul_of_nonneg_left hr' hz.le,
      mul_self_le_mul_self hz.le hzu]
  have hdp : 0 < walkA z - 4 * z * walkRho z := by linarith only [hd]
  have hr'' : walkRho z ≤ 32 / 25 * t :=
    hr'.trans_eq (by unfold z; ring)
  have hc : 0 ≤ 1 - z ^ 2 := by nlinarith
  change 0 ≤ walkGreen n z ∧ walkGreen n z ≤ _
  unfold walkGreen
  refine ⟨by positivity, (div_le_iff₀ hdp).mpr ?_⟩
  calc
    _ ≤ 1 * (32 / 25 * t) ^ n :=
      mul_le_mul (by nlinarith) (pow_le_pow_left₀ hr.le hr'' n) (by positivity) (by norm_num)
    _ = 2 * (32 / 25 * t) ^ n * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- Bernoulli's inequality controls the two length factors in (6) and (7). -/
theorem tilt_length_bound (k : ℕ) :
    (k : ℝ) ^ 2 ≤ 250000 * (201 / 200 : ℝ) ^ k := by
  have hk : (k : ℝ) ≤ 500 * (1 + 1 / 500 : ℝ) ^ k := by
    linarith only [one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 500) k]
  calc
    _ ≤ (500 * (1 + 1 / 500 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
    _ = 250000 * ((1 + 1 / 500 : ℝ) ^ 2) ^ k := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm k, pow_mul]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)

/-- The factor in front of 1/t in (6) at b = 5. -/
noncomputable def prefactorFive (t K : ℝ) : ℝ :=
  2 * (1 + 5 * t / (1 - 4 * t)) * (1 + 2 * 5 * K) * 5 /
    (4 * (1 - 4 * t) ^ 2)

theorem prefactorFive_bounds {t K : ℝ} (ht : 0 < t) (hu : t ≤ 11 / 50)
    (hK : 0 ≤ K) (hKu : K ≤ t / (1 - t ^ 2)) :
    0 ≤ prefactorFive t K ∧ prefactorFive t K ≤ 7000 := by
  have hd : 3 / 25 ≤ 1 - 4 * t := by linarith
  have hd' : 0 < 1 - 4 * t := by linarith
  have hd'' : 0 < 1 - t ^ 2 := by nlinarith
  have hc : 1 + 5 * t / (1 - 4 * t) ≤ 11 := by
    have hh : 5 * t / (1 - 4 * t) ≤ 10 := (div_le_iff₀ hd').mpr (by linarith)
    linarith
  have hk : K ≤ 1 / 4 := hKu.trans ((div_le_iff₀ hd'').mpr (by nlinarith))
  unfold prefactorFive
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  calc
    _ ≤ 2 * 11 * (1 + 2 * 5 * (1 / 4 : ℝ)) * 5 := by gcongr
    _ ≤ 7000 * (4 * (3 / 25 : ℝ) ^ 2) := by norm_num
    _ ≤ _ := by gcongr

/-- Equation (7) for a nonnegative coefficient sequence p, together with
its generating series at the tilted argument, controls the series in (6). -/
theorem weighted_returns {t S : ℝ} {a p : ℕ → ℝ} (ht : 0 < t)
    (ha : ∀ k, 0 ≤ a k) (hp : ∀ k, 0 ≤ p k)
    (h7 : ∀ k, a k ≤ 2 * (k : ℝ) * p k)
    (hs : HasSum (fun k => p k * (201 / 200 * t) ^ k) S) :
    Summable (fun k : ℕ => (k : ℝ) * a k * t ^ k) ∧
      (∑' k : ℕ, (k : ℝ) * a k * t ^ k) ≤ (2 * 250000) * S := by
  have hm := hs.mul_left (2 * 250000)
  have hnon : ∀ k : ℕ, 0 ≤ (k : ℝ) * a k * t ^ k := by
    intro k
    have := ha k
    positivity
  have hpoint : ∀ k : ℕ, (k : ℝ) * a k * t ^ k ≤
      (2 * 250000) * (p k * (201 / 200 * t) ^ k) := by
    intro k
    have := hp k
    calc
      _ ≤ (k : ℝ) * (2 * k * p k) * t ^ k := by gcongr; exact h7 k
      _ = 2 * (k : ℝ) ^ 2 * p k * t ^ k := by ring
      _ ≤ 2 * (250000 * (201 / 200 : ℝ) ^ k) * p k * t ^ k := by
        gcongr
        exact tilt_length_bound k
      _ = _ := by rw [mul_pow]; ring
  have hsumm := Summable.of_nonneg_of_le hnon hpoint hm.summable
  exact ⟨hsumm, (hsumm.tsum_le_tsum hpoint hm.summable).trans_eq hm.tsum_eq⟩

/-- The upper half of (8), conditional on (6), the coefficient comparison
(7), and the walk series identity at 201t/200. The lower half uses (5). -/
theorem estimate_eight_upper {t K change : ℝ} {a p : ℕ → ℝ} {n : ℕ}
    (ht : 0 < t) (hu : t ≤ 11 / 50) (hK : 0 ≤ K) (hKu : K ≤ t / (1 - t ^ 2))
    (ha : ∀ k, 0 ≤ a k) (hp : ∀ k, 0 ≤ p k)
    (h6 : change ≤ prefactorFive t K / t * (∑' k : ℕ, (k : ℝ) * a k * t ^ k))
    (h7 : ∀ k, a k ≤ 2 * (k : ℝ) * p k)
    (hs : HasSum (fun k => p k * (201 / 200 * t) ^ k)
      ((201 / 200 * t) ^ 4 * walkGreen n (201 / 200 * t) ^ 4)) :
    change ≤ 10 ^ 11 * t ^ (4 * n + 3) * (32 / 25) ^ (4 * n) := by
  obtain ⟨_, hP⟩ := prefactorFive_bounds ht hu hK hKu
  obtain ⟨hG, hGn⟩ := walkGreen_bounds n ht hu
  obtain ⟨_, hw⟩ := weighted_returns ht ha hp h7 hs
  have hnon : 0 ≤ ∑' k : ℕ, (k : ℝ) * a k * t ^ k := by
    apply tsum_nonneg
    intro k
    have := ha k
    positivity
  calc
    _ ≤ _ := h6
    _ ≤ 7000 / t * ((2 * 250000) * ((201 / 200 * t) ^ 4 * walkGreen n (201 / 200 * t) ^ 4)) :=
        mul_le_mul (div_le_div_of_nonneg_right hP ht.le) hw hnon (by positivity)
    _ ≤ 7000 / t * ((2 * 250000) * ((201 / 200 * t) ^ 4 *
            (2 * (32 / 25 * t) ^ n) ^ 4)) := by gcongr
    _ = (7000 * 2 * 250000 * 16 * (201 / 200) ^ 4) *
          t ^ (4 * n + 3) * (32 / 25) ^ (4 * n) := by
        field_simp
        ring
    _ ≤ _ := by gcongr; norm_num

/-! Cauchy products for the four intervening strings in (7). -/

noncomputable def walkConvolution (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal k, f ij.1 * g ij.2

theorem walkConvolution_nonneg {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∀ k, 0 ≤ walkConvolution f g k := by
  intro k
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hf _) (hg _)

private theorem pairSum {f g : ℕ → ℝ} {S T : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hs : HasSum f S) (ht : HasSum g T) :
    HasSum (walkConvolution f g) (S * T) := by
  have hp := hs.summable.mul_of_nonneg ht.summable hf hg
  rw [← hs.tsum_eq, ← ht.tsum_eq,
    hs.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal ht.summable hp]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hp).hasSum

theorem walkConvolution_sum {f g : ℕ → ℝ} {z S T : ℝ} (hz : 0 ≤ z)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hs : HasSum (fun i => f i * z ^ i) S) (ht : HasSum (fun i => g i * z ^ i) T) :
    HasSum (fun k => walkConvolution f g k * z ^ k) (S * T) := by
  have H := pairSum (fun i => mul_nonneg (hf i) (pow_nonneg hz i))
    (fun i => mul_nonneg (hg i) (pow_nonneg hz i)) hs ht
  refine H.congr_fun fun k => ?_
  unfold walkConvolution
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- Coefficients of z⁴G(z)⁴, including the four marked toggles. -/
noncomputable def fourWalks (w : ℕ → ℝ) : ℕ → ℝ :=
  walkConvolution (fun k => if k = 4 then 1 else 0)
    (walkConvolution (walkConvolution w w) (walkConvolution w w))

theorem fourWalks_series {w : ℕ → ℝ} {z G : ℝ} (hz : 0 ≤ z)
    (hw : ∀ i, 0 ≤ w i) (hs : HasSum (fun i => w i * z ^ i) G) :
    (∀ i, 0 ≤ fourWalks w i) ∧
      HasSum (fun k => fourWalks w k * z ^ k) (z ^ 4 * G ^ 4) := by
  have h2 := walkConvolution_nonneg hw hw
  have h4 := walkConvolution_nonneg h2 h2
  have s2 := walkConvolution_sum hz hw hw hs hs
  have s4 := walkConvolution_sum hz h2 h2 s2 s2
  have he : ∀ k : ℕ, (0 : ℝ) ≤ if k = 4 then 1 else 0 := by
    intro k
    split <;> norm_num
  have se : HasSum (fun k : ℕ => (if k = 4 then 1 else 0) * z ^ k) (z ^ 4) := by
    refine (hasSum_ite_eq 4 (z ^ 4)).congr_fun fun k => ?_
    by_cases h : k = 4 <;> simp [h]
  refine ⟨walkConvolution_nonneg he h4, ?_⟩
  rw [show G ^ 4 = G * G * (G * G) by ring]
  exact walkConvolution_sum hz he h4 se s4

/-- The coupling bound used in (8) follows from 2K ≤ sinh(2K). -/
theorem coupling_bound {K t : ℝ} (hK : 0 ≤ K) (ht : t = Real.tanh K) :
    K ≤ t / (1 - t ^ 2) := by
  have hc : 0 < Real.cosh K := Real.cosh_pos _
  have hid : 1 - t ^ 2 = 1 / Real.cosh K ^ 2 := by
    rw [ht, Real.tanh_eq_sinh_div_cosh, div_pow]
    field_simp
    linarith only [Real.cosh_sq_sub_sinh_sq K]
  have hs : 2 * K ≤ Real.sinh (2 * K) := Real.self_le_sinh_iff.mpr (by positivity)
  rw [Real.sinh_two_mul] at hs
  calc
    K ≤ Real.sinh K * Real.cosh K := by linarith
    _ = _ := by
      rw [hid, ht, Real.tanh_eq_sinh_div_cosh]
      field_simp

/-- With (6), the four-visit counting inequality (7) and the single-string
series evaluation, the upper bound in (8) follows. Here w and a are the
nonnegative counts for one string and a distinguishing word, respectively. -/
theorem estimate_eight_from_walk_counts {t K change : ℝ} {a w : ℕ → ℝ} {n : ℕ}
    (ht : 0 < t) (hu : t ≤ 11 / 50) (hK : 0 ≤ K) (htK : t = Real.tanh K)
    (ha : ∀ k, 0 ≤ a k) (hw : ∀ k, 0 ≤ w k)
    (h6 : change ≤ prefactorFive t K / t * (∑' k : ℕ, (k : ℝ) * a k * t ^ k))
    (h7 : ∀ k, a k ≤ 2 * (k : ℝ) * fourWalks w k)
    (hs : HasSum (fun k => w k * (201 / 200 * t) ^ k) (walkGreen n (201 / 200 * t))) :
    change ≤ 10 ^ 11 * t ^ (4 * n + 3) * (32 / 25) ^ (4 * n) := by
  obtain ⟨hp, hs'⟩ := fourWalks_series (by positivity) hw hs
  exact estimate_eight_upper ht hu hK (coupling_bound hK htK) ha hp h6 h7 hs'

/-! The degree-three variable factor in (9). -/

/-- The general overlap test for the degree-three factor, with D = d−1. -/
theorem cycle_overlap_bound {r R : ℕ} {t D : ℝ} (hr : R ≤ r) (hD : 0 < D)
    (ht : 1 / D ≤ t) (hR : 10 ^ 20 * D ^ 105 < (8 / 5 : ℝ) ^ R) :
    10 ^ 20 * t ^ (8 * r + 3) * (5 / 4) ^ r < 2 ^ r * t ^ (8 * r + 108) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hDt : 1 ≤ D * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hD).mp ht
  have hr' := hR.trans_le (pow_le_pow_right₀ (by norm_num) hr)
  rw [show (8 / 5 : ℝ) = 2 / (5 / 4) by norm_num, div_pow] at hr'
  have hc := (lt_div_iff₀ (by positivity)).mp hr'
  calc
    _ ≤ 10 ^ 20 * t ^ (8 * r + 3) * (5 / 4) ^ r * (D * t) ^ 105 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hDt)
    _ = (10 ^ 20 * D ^ 105 * (5 / 4) ^ r) * t ^ (8 * r + 108) := by ring
    _ < _ := mul_lt_mul_of_pos_right hc (by positivity)

/-- The starting-level test for degree four, by an eighth-power comparison. -/
theorem start_four : 10 ^ 20 * (3 : ℝ) ^ 105 < (8 / 5 : ℝ) ^ 344 := by
  have h : (429 / 10 : ℝ) ≤ (8 / 5 : ℝ) ^ 8 := by norm_num
  rw [show 344 = 8 * 43 from rfl, pow_mul]
  exact lt_of_lt_of_le (by norm_num : 10 ^ 20 * (3 : ℝ) ^ 105 < (429 / 10) ^ 43)
    (pow_le_pow_left₀ (by norm_num) h 43)

theorem overlap_four {r : ℕ} {t : ℝ} (hr : 344 ≤ r) (ht : 1 / 3 ≤ t) :
    10 ^ 20 * t ^ (8 * r + 3) * (5 / 4) ^ r < 2 ^ r * t ^ (8 * r + 108) :=
  cycle_overlap_bound hr (by norm_num : (0 : ℝ) < 3) ht start_four

/-- The same criterion allows starting level 408 at degree five. -/
theorem start_five : 10 ^ 20 * (4 : ℝ) ^ 105 < (8 / 5 : ℝ) ^ 408 := by
  have h : (429 / 10 : ℝ) ≤ (8 / 5 : ℝ) ^ 8 := by norm_num
  rw [show 408 = 8 * 51 from rfl, pow_mul]
  exact lt_of_lt_of_le (by norm_num : 10 ^ 20 * (4 : ℝ) ^ 105 < (429 / 10) ^ 51)
    (pow_le_pow_left₀ (by norm_num) h 51)

theorem overlap_five {r : ℕ} {t : ℝ} (hr : 408 ≤ r) (ht : 1 / 4 ≤ t) :
    10 ^ 20 * t ^ (8 * r + 3) * (5 / 4) ^ r < 2 ^ r * t ^ (8 * r + 108) :=
  cycle_overlap_bound hr (by norm_num : (0 : ℝ) < 4) ht start_five

end CubicLimit

