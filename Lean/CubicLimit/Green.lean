import CubicLimit.Estimates

/-! The radial resolvent for the four-regular tree. A bounded solution of
the radial equations is unique because the neighbour term has norm at
most 4z, strictly smaller than the diagonal coefficient. -/

namespace CubicLimit

/-- Radial equations for the series counting a single intervening string. -/
structure RadialEquations (z : ℝ) (g : ℕ → ℝ) : Prop where
  root : walkA z * g 0 = 1 - z ^ 2 + 4 * z * g 1
  step : ∀ n : ℕ, walkA z * g (n + 1) = z * (g n + 3 * g (n + 2))

theorem radial_gap {z : ℝ} (hu : z ≤ 2211 / 10000) : 4 * z < walkA z := by
  unfold walkA
  nlinarith [mul_pos (by linarith : 0 < 1 - z) (by linarith : 0 < 1 - 4 * z)]

theorem walkRho_equation {z : ℝ} (hz : 0 < z) (hu : z ≤ 2211 / 10000) :
    walkA z * walkRho z = z + 3 * z * walkRho z ^ 2 := by
  have ha := radial_gap hu
  have ha0 : 0 < walkA z := by linarith
  have hd : 0 ≤ walkA z ^ 2 - 12 * z ^ 2 := by
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 4 * z) ha.le]
  have hs := Real.sq_sqrt hd
  have hp : 0 < walkA z + Real.sqrt (walkA z ^ 2 - 12 * z ^ 2) := by positivity
  unfold walkRho
  field_simp
  rw [mul_comm (z ^ 2) 12]
  nlinarith only [hs]

theorem walkGreen_equations {z : ℝ} (hz : 0 < z) (hu : z ≤ 2211 / 10000) :
    RadialEquations z (fun n => walkGreen n z) := by
  have hr := walkRho_equation hz hu
  have hru : walkRho z ≤ 1 := by linarith [(walkRho_bounds hz hu).2]
  have hd : 0 < walkA z - 4 * z * walkRho z := by
    nlinarith [radial_gap hu]
  constructor
  · simp only [walkGreen, pow_zero, pow_one]
    have hh := mul_div_cancel₀ (1 - z ^ 2) hd.ne'
    apply sub_eq_zero.mp
    calc
      _ = (walkA z - 4 * z * walkRho z) * ((1 - z ^ 2) /
          (walkA z - 4 * z * walkRho z)) - (1 - z ^ 2) := by ring
      _ = 0 := by rw [hh, sub_self]
  · intro n
    have hstep (i : ℕ) : walkGreen (i + 1) z = walkGreen i z * walkRho z := by
      unfold walkGreen
      rw [pow_succ]
      ring
    change walkA z * walkGreen (n + 1) z =
      z * (walkGreen n z + 3 * walkGreen (n + 2) z)
    rw [hstep (n + 1), hstep n]
    calc
      _ = walkGreen n z * (walkA z * walkRho z) := by ring
      _ = _ := by rw [hr]; ring

theorem walkGreen_bounded {z : ℝ} (hz : 0 < z) (hu : z ≤ 2211 / 10000) (n : ℕ) :
    |walkGreen n z| ≤ 2 := by
  let t := z * (200 / 201)
  have ht : 0 < t := by unfold t; positivity
  have htu : t ≤ 11 / 50 := by unfold t; linarith
  obtain ⟨hl, hh⟩ := walkGreen_bounds n ht htu
  have he : 201 / 200 * t = z := by unfold t; ring
  rw [he] at hl hh
  rw [abs_of_nonneg hl]
  exact hh.trans (mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by positivity) (by linarith)))

private theorem homogeneous_zero {z : ℝ} (hz : 0 < z) (hu : z ≤ 2211 / 10000)
    {h : ℕ → ℝ} {C : ℝ} (hb : ∀ i, |h i| ≤ C)
    (h0 : walkA z * h 0 = 4 * z * h 1)
    (hs : ∀ n : ℕ, walkA z * h (n + 1) = z * (h n + 3 * h (n + 2))) :
    ∀ n, h n = 0 := by
  let S := Set.range (fun i => |h i|)
  let M := sSup S
  have hbdd : BddAbove S := ⟨C, by
    rintro x ⟨i, rfl⟩
    exact hb i⟩
  have hm (i : ℕ) : |h i| ≤ M := le_csSup hbdd ⟨i, rfl⟩
  have ha := radial_gap hu
  have ha0 : 0 < walkA z := by linarith
  have hmax : M ≤ 4 * z * M / walkA z := by
    refine csSup_le ⟨|h 0|, 0, rfl⟩ ?_
    rintro x ⟨i, rfl⟩
    rw [le_div_iff₀ ha0, mul_comm, ← abs_of_pos ha0, ← abs_mul]
    cases i with
    | zero =>
      rw [h0, abs_mul, abs_of_pos (by positivity : 0 < 4 * z)]
      exact mul_le_mul_of_nonneg_left (hm 1) (by positivity)
    | succ i =>
      rw [hs i, abs_mul, abs_of_pos hz]
      have hh := abs_add_le (h i) (3 * h (i + 2))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hh
      have hh' : |h i + 3 * h (i + 2)| ≤ 4 * M := by
        linarith only [hm i, hm (i + 2), hh]
      exact (mul_le_mul_of_nonneg_left hh' hz.le).trans_eq (by ring)
  have hM : M ≤ 0 := by
    by_contra! hpos
    have := (le_div_iff₀ ha0).mp hmax
    nlinarith only [this, mul_lt_mul_of_pos_right ha hpos]
  intro i
  exact abs_nonpos_iff.mp ((hm i).trans hM)

/-- The formula preceding (7) for any uniformly bounded solution of
the radial recurrence, in the range used to derive (8). -/
theorem green_of_radial {z : ℝ} (hz : 0 < z) (hu : z ≤ 2211 / 10000)
    {g : ℕ → ℝ} (he : RadialEquations z g) {C : ℝ} (hb : ∀ i, |g i| ≤ C) :
    ∀ n : ℕ, g n = walkGreen n z := by
  have hw := walkGreen_equations hz hu
  let h := fun i => g i - walkGreen i z
  have hbound (i : ℕ) : |h i| ≤ C + 2 :=
    (abs_sub _ _).trans (add_le_add (hb i) (walkGreen_bounded hz hu i))
  have h0 : walkA z * h 0 = 4 * z * h 1 := by
    unfold h
    linarith only [he.root, hw.root]
  have hs (i : ℕ) : walkA z * h (i + 1) = z * (h i + 3 * h (i + 2)) := by
    unfold h
    linarith only [he.step i, hw.step i]
  exact fun n => sub_eq_zero.mp (homogeneous_zero hz hu hbound h0 hs n)

end CubicLimit
