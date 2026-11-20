import SPR.General.WideBoxes.Laurent

/-!
# Finite geometric bounds for values and first derivatives

A parity tail on a rescaled frequency window is a finite sum in
successive positive or negative integer powers. One geometric bound
works uniformly over every finite length.
-/
namespace SPR.General.WideBoxes

open Set

noncomputable section

/-- A one-sided power tail starting at distance `h` from its center. -/
def powerTail (c : ℕ → ℝ) (m h : ℕ) (s : ℤ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, c j * v ^ (s * ((h + j : ℕ) : ℤ))

/-- Termwise derivative of the same tail at a positive argument. -/
def powerTailDeriv (c : ℕ → ℝ) (m h : ℕ) (s : ℤ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,
    c j * ((s * ((h + j : ℕ) : ℤ) : ℤ) : ℝ) * v ^ (s * ((h + j : ℕ) : ℤ) - 1)

theorem hasDerivAt_powerTail (c : ℕ → ℝ) (m h : ℕ) (s : ℤ) {v : ℝ}
    (hv : 0 < v) : HasDerivAt (powerTail c m h s) (powerTailDeriv c m h s v) v := by
  unfold powerTail powerTailDeriv
  apply HasDerivAt.fun_sum
  intro j _
  convert (hasDerivAt_zpow (s * ((h + j : ℕ) : ℤ)) v (Or.inl hv.ne')).const_mul (c j) using 1
  ring

private theorem add_le_mul_two_pow {h : ℕ} (hh : 1 ≤ h) (j : ℕ) :
    h + j ≤ h * 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    have hp : 1 ≤ h * 2 ^ j := Nat.mul_pos (by omega) (by positivity)
    omega

private theorem abs_zpow_signed_nat_le {v : ℝ} (hv : v ∈ Icc (1/2 : ℝ) 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (d : ℕ) : |v ^ (s * (d : ℤ))| ≤ (2 : ℝ) ^ d := by
  have vp : 0 < v := (by norm_num : (0 : ℝ) < 1/2).trans_le hv.1
  rcases hs with rfl | rfl
  · rw [one_mul, zpow_natCast, abs_of_nonneg (pow_nonneg vp.le _)]
    gcongr
    exact hv.2
  · rw [neg_one_mul, zpow_neg, zpow_natCast, ← inv_pow, abs_of_nonneg (by positivity)]
    gcongr
    exact (inv_le_iff_one_le_mul₀ vp).2 (by linarith [hv.1])

/-- Bounds for a geometric power tail on the fixed scale window. -/
theorem powerTail_bounds {c : ℕ → ℝ} {A q : ℝ} {m h : ℕ} (hh : 1 ≤ h)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (hA : 0 ≤ A) (hq : 0 ≤ q) (hq4 : 4*q < 1)
    (hc : ∀ j < m, |c j| ≤ A*q^j) {v : ℝ} (hv : v ∈ Icc (1/2 : ℝ) 2) :
    |powerTail c m h s v| ≤ 2^h*A/(1-2*q) ∧
      |powerTailDeriv c m h s v| ≤ (h : ℝ)*2^(h+1)*A/(1-4*q) := by
  have vp : 0 < v := (by norm_num : (0 : ℝ) < 1/2).trans_le hv.1
  have hinv : |v ^ (-1 : ℤ)| ≤ 2 := by
    rw [zpow_neg_one, abs_of_pos (inv_pos.mpr vp)]
    exact (inv_le_iff_one_le_mul₀ vp).2 (by linarith [hv.1])
  constructor
  · unfold powerTail
    exact finite_tail_bound (s := 2^h*A) (q := 2*q) (by positivity)
      (by positivity) (by linarith) m _ fun j hj ↦ by
        rw [abs_mul]
        calc
          _ ≤ A*q^j * 2^(h+j) := mul_le_mul (hc j hj)
            (abs_zpow_signed_nat_le hv hs _) (abs_nonneg _) (by positivity)
          _ = 2^h*A*(2*q)^j := by rw [pow_add, mul_pow]; ring
  · unfold powerTailDeriv
    exact finite_tail_bound (s := (h : ℝ)*2^(h+1)*A) (q := 4*q)
      (by positivity) (by positivity) hq4 m _ fun j hj ↦ by
        rw [show s * ((h + j : ℕ) : ℤ) - 1 = s * ((h + j : ℕ) : ℤ) + (-1) by omega,
          zpow_add₀ vp.ne', abs_mul, abs_mul, abs_mul]
        have he : |((s * ((h + j : ℕ) : ℤ) : ℤ) : ℝ)| = ((h + j : ℕ) : ℝ) := by
          have hn : 0 ≤ ((h + j : ℕ) : ℝ) := Nat.cast_nonneg _
          rcases hs with rfl | rfl
          · simpa only [one_mul, Int.cast_natCast] using abs_of_nonneg hn
          · simpa only [neg_one_mul, Int.cast_neg, Int.cast_natCast, abs_neg] using abs_of_nonneg hn
        rw [he]
        have hd : ((h + j : ℕ) : ℝ) ≤ (h : ℝ)*2^j := by
          exact_mod_cast add_le_mul_two_pow hh j
        calc
          _ ≤ (A*q^j * ((h : ℝ)*2^j)) * (2^(h+j)*2) := by
            exact mul_le_mul
              (mul_le_mul (hc j hj) hd (by positivity) (by positivity))
              (mul_le_mul (abs_zpow_signed_nat_le hv hs _) hinv
                (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
          _ = (h : ℝ)*2^(h+1)*A*(4*q)^j := by
            rw [pow_add (2 : ℝ) h j, pow_succ (2 : ℝ) h, mul_pow,
              show (4 : ℝ) = 2*2 by norm_num, mul_pow]
            ring

end
end SPR.General.WideBoxes
