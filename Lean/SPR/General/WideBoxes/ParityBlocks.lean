import SPR.General.WideBoxes.Corners

/-!
# Real Laurent blocks of the rotated values

The real axis of the (i)-th rotation uses the coefficients with the
same parity as (i). The imaginary axis divided by frequency is the
real axis of the next rotation.
-/
namespace SPR.General.WideBoxes

open Complex Polynomial
noncomputable section

private theorem sum_odd_indices (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, if j % 2 = 1 then f (j / 2 + 1) else 0) =
      ∑ h ∈ Finset.range (m / 2), f (h + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : m % 2 = 1
    · rw [if_pos h, show (m + 1) / 2 = m / 2 + 1 by omega, Finset.sum_range_succ]
    · rw [if_neg h, add_zero, show (m + 1) / 2 = m / 2 by omega]

/-- The real parity block with one central term and two finite tails. -/
def parityBlock (n : ℕ) (p : ℝ[X]) (i : ℕ) (t : ℝ) : ℝ :=
  p.coeff i +
    (∑ h ∈ Finset.range (i / 2), ((-1 : ℝ) ^ (h + 1) * p.coeff (i - 2 * (h + 1))) *
      t ^ (-((h + 1 : ℕ) : ℤ))) +
    ∑ h ∈ Finset.range ((n - i) / 2), ((-1 : ℝ) ^ (h + 1) * p.coeff (i + 2 * (h + 1))) *
      t ^ (h + 1)

private theorem rotated_value_sum {n : ℕ} (p : ℝ[X]) (hn : p.natDegree ≤ n)
    (i : ℕ) (w : ℝ) :
    rotatedValue p i w =
      ∑ j ∈ Finset.range (n + 1), (p.coeff j : ℂ) * axis w ^ j / axis w ^ i := by
  have h := p.as_sum_range_C_mul_X_pow' (n := n + 1) (by omega)
  unfold rotatedValue Segment.value
  conv_lhs => rw [h]
  simp [eval₂_finsetSum, Finset.sum_div]

private theorem re_one_rotated_term {w : ℝ} (hw : w ≠ 0) (a : ℝ) (i j : ℕ) :
    ((a : ℂ) * axis w ^ j / axis w ^ i).re =
      if ((j : ℤ) - i) % 2 = 0 then a * rotatedSign i j * (w ^ 2) ^ (((j : ℤ) - i) / 2)
      else 0 := by
  have hz := pow_ne_zero i (axis_ne_zero hw)
  rw [rotated_power hw i j]
  let c : ℝ := rotatedSign i j * (w ^ 2) ^ (((j : ℤ) - i) / 2)
  let d : ℂ := if ((j : ℤ) - i) % 2 = 0 then 1 else axis w
  change ((a : ℂ) * (axis w ^ i * (c : ℂ) * d) / axis w ^ i).re = _
  have h : (a : ℂ) * (axis w ^ i * (c : ℂ) * d) / axis w ^ i = (a : ℂ) * (c : ℂ) * d := by
    field_simp
  rw [h]
  unfold d
  split
  · simp [c, ← ofReal_mul]
    ring
  · simp [axis, ← ofReal_mul, Complex.mul_re, Complex.mul_im]

/-- The exact real part of a rotated actual polynomial value. -/
theorem rotated_real_parityBlock {n : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ n)
    {i : ℕ} (hi : i ≤ n) {w : ℝ} (hw : w ≠ 0) :
    (rotatedValue p i w).re = parityBlock n p i (w ^ 2) := by
  let t := w ^ 2
  let f (j : ℕ) := if ((j : ℤ) - i) % 2 = 0 then
    p.coeff j * rotatedSign i j * t ^ (((j : ℤ) - i) / 2) else 0
  rw [rotated_value_sum p hp, re_sum]
  simp_rw [re_one_rotated_term hw]
  change ∑ j ∈ Finset.range (n + 1), f j = _
  rw [show n + 1 = (i + 1) + (n - i) by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hcenter : f i = p.coeff i := by simp [f, rotatedSign]
  rw [hcenter]
  have hL (j : ℕ) (hj : j < i) :
      f (i - 1 - j) = if j % 2 = 1 then (-1 : ℝ) ^ (j / 2 + 1) *
        p.coeff (i - 2 * (j / 2 + 1)) * t ^ (-((j / 2 + 1 : ℕ) : ℤ)) else 0 := by
    have hdiff : ((i - 1 - j : ℕ) : ℤ) - i = -((j : ℤ) + 1) := by omega
    by_cases h : j % 2 = 1
    · have hpar : (-((j : ℤ) + 1)) % 2 = 0 := by omega
      have hdiv : (-((j : ℤ) + 1)) / 2 = -((j / 2 + 1 : ℕ) : ℤ) := by omega
      have hsign : (-1 : ℝ) ^ (-((j / 2 + 1 : ℕ) : ℤ)) = (-1) ^ (j / 2 + 1) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        norm_num
      simp only [f, rotatedSign, hdiff, hpar, if_true, hdiv, h, hsign]
      rw [show i - 1 - j = i - 2 * (j / 2 + 1) by omega]
      ring
    · have hpar : (-((j : ℤ) + 1)) % 2 ≠ 0 := by omega
      simp only [f, hdiff, hpar, h, if_false]
  have hH (j : ℕ) :
      f (i + 1 + j) = if j % 2 = 1 then (-1 : ℝ) ^ (j / 2 + 1) *
        p.coeff (i + 2 * (j / 2 + 1)) * t ^ (j / 2 + 1) else 0 := by
    have hdiff : ((i + 1 + j : ℕ) : ℤ) - i = (j : ℤ) + 1 := by omega
    by_cases h : j % 2 = 1
    · have hpar : ((j : ℤ) + 1) % 2 = 0 := by omega
      have hdiv : ((j : ℤ) + 1) / 2 = ((j / 2 + 1 : ℕ) : ℤ) := by omega
      simp only [f, rotatedSign, hdiff, hpar, if_true, hdiv, h, zpow_natCast]
      rw [show i + 1 + j = i + 2 * (j / 2 + 1) by omega]
      ring
    · have hpar : ((j : ℤ) + 1) % 2 ≠ 0 := by omega
      simp only [f, hdiff, hpar, h, if_false]
  have hLow : (∑ j ∈ Finset.range i, f j) =
      ∑ h ∈ Finset.range (i / 2),
        (-1 : ℝ) ^ (h + 1) * p.coeff (i - 2 * (h + 1)) * t ^ (-((h + 1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_range_reflect f i]
    calc
      _ = ∑ j ∈ Finset.range i, if j % 2 = 1 then (-1 : ℝ) ^ (j / 2 + 1) *
        p.coeff (i - 2 * (j / 2 + 1)) * t ^ (-((j / 2 + 1 : ℕ) : ℤ)) else 0 :=
          Finset.sum_congr rfl fun j hj ↦ hL j (Finset.mem_range.mp hj)
      _ = _ := sum_odd_indices (fun h ↦ (-1 : ℝ) ^ h * p.coeff (i - 2 * h) * t ^ (-(h : ℤ))) i
  have hHigh : (∑ j ∈ Finset.range (n - i), f (i + 1 + j)) =
      ∑ h ∈ Finset.range ((n - i) / 2),
        (-1 : ℝ) ^ (h + 1) * p.coeff (i + 2 * (h + 1)) * t ^ (h + 1) := by
    calc
      _ = ∑ j ∈ Finset.range (n - i), if j % 2 = 1 then (-1 : ℝ) ^ (j / 2 + 1) *
        p.coeff (i + 2 * (j / 2 + 1)) * t ^ (j / 2 + 1) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ hH j
      _ = _ := sum_odd_indices (fun h ↦ (-1 : ℝ) ^ h * p.coeff (i + 2 * h) * t ^ h) (n - i)
  rw [hLow, hHigh, parityBlock]
  change _ + p.coeff i + _ = p.coeff i + _ + _
  rw [add_comm _ (p.coeff i)]

theorem rotated_next {w : ℝ} (hw : w ≠ 0) (p : ℝ[X]) (i : ℕ) :
    rotatedValue p i w = axis w * rotatedValue p (i + 1) w := by
  unfold rotatedValue
  rw [pow_succ]
  field_simp [axis_ne_zero hw]

/-- The exact imaginary part in terms of the next real block. -/
theorem rotated_imaginary_parityBlock {n : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ n)
    {i : ℕ} (hi : i + 1 ≤ n) {w : ℝ} (hw : w ≠ 0) :
    (rotatedValue p i w).im = w * parityBlock n p (i + 1) (w ^ 2) := by
  rw [rotated_next hw, Complex.mul_im, rotated_real_parityBlock p hp hi hw]
  simp [axis, Complex.mul_re, Complex.mul_im]

end
end SPR.General.WideBoxes
