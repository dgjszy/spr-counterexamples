import SPR.General.WideBoxes.Pairing
import SPR.General.WideBoxes.Scales

/-!
# The actual worst vertex in a rotated frequency band

For a positive frequency, rotation by the (i)-th imaginary power
makes the coefficient signs alternate separately on each axis. If
both rotated components of the numerator are nonnegative, the
independent lower and upper endpoints give an actual minimizing member.
-/
namespace SPR.General.WideBoxes

open Polynomial Complex

noncomputable section

/-- The coefficient sign on its own axis after the (i)-th rotation. -/
def rotatedSign (i j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (((j : ℤ) - i) / 2)

/-- Choose the lower endpoint for a nonnegative rotated contribution and
the upper endpoint for a negative one. -/
def RawBox.cornerCoeffs {n : ℕ} (K : RawBox n) (i : ℕ) (j : Fin (n+1)) : ℝ :=
  if 0 ≤ rotatedSign i j then K.lower j else K.upper j

def RawBox.corner {n : ℕ} (K : RawBox n) (i : ℕ) : ℝ[X] :=
  polynomial (K.cornerCoeffs i)

theorem RawBox.corner_contains {n : ℕ} (K : RawBox n) (i : ℕ) : K.Contains (K.corner i) := by
  apply K.contains_polynomial
  intro j
  unfold RawBox.cornerCoeffs
  split
  · exact ⟨le_rfl, K.ordered j⟩
  · exact ⟨K.ordered j, le_rfl⟩

private theorem RawBox.corner_coeff_of_sign {n : ℕ} (K : RawBox n) (i : ℕ)
    {j : ℕ} (hj : j ≤ n) :
    (K.corner i).coeff j = if 0 ≤ rotatedSign i j then K.lo j else K.hi j := by
  change (K.corner i).coeff (⟨j, by omega⟩ : Fin (n+1)) = _
  rw [RawBox.corner, polynomial_coeff]
  simp [RawBox.cornerCoeffs, RawBox.lo, RawBox.hi, hj]

/-- The two central entries at a parity interface are lower endpoints. -/
theorem RawBox.corner_center {n : ℕ} (K : RawBox n) {i : ℕ} (hi : i ≤ n) :
    (K.corner i).coeff i = K.lo i := by
  rw [K.corner_coeff_of_sign i hi]
  simp [rotatedSign]

theorem RawBox.corner_center_next {n : ℕ} (K : RawBox n) {i : ℕ}
    (hi : i + 1 ≤ n) : (K.corner i).coeff (i+1) = K.lo (i+1) := by
  rw [K.corner_coeff_of_sign i hi, if_pos]
  unfold rotatedSign
  rw [show ((i+1 : ℕ) : ℤ) - i = 1 by omega]
  norm_num

/-- The first opposite-sign entries of the two parities are upper endpoints. -/
theorem RawBox.corner_anchor_low {n : ℕ} (K : RawBox n) {i : ℕ}
    (hi : 1 ≤ i) (hn : i-1 ≤ n) : (K.corner i).coeff (i-1) = K.hi (i-1) := by
  rw [K.corner_coeff_of_sign i hn, if_neg]
  unfold rotatedSign
  rw [show ((i-1 : ℕ) : ℤ) - i = -1 by omega]
  norm_num

theorem RawBox.corner_anchor_high {n : ℕ} (K : RawBox n) {i : ℕ}
    (hi : i+2 ≤ n) : (K.corner i).coeff (i+2) = K.hi (i+2) := by
  rw [K.corner_coeff_of_sign i hi, if_neg]
  unfold rotatedSign
  rw [show ((i+2 : ℕ) : ℤ) - i = 2 by omega]
  norm_num

/-- The actual rotated numerator value. -/
def rotatedValue (b : ℝ[X]) (i : ℕ) (w : ℝ) : ℂ :=
  Segment.value b (axis w) / axis w ^ i

private theorem pairing_symm (a b : ℝ[X]) (w : ℝ) :
    Segment.pairing a b w = Segment.pairing b a w := by
  simp only [Segment.pairing, Complex.mul_re, star_def, conj_re, conj_im]
  ring

theorem rotated_power {w : ℝ} (hw : w ≠ 0) (i j : ℕ) :
    axis w ^ j = axis w ^ i *
      ((rotatedSign i j * (w^2) ^ (((j : ℤ) - i)/2) : ℝ) : ℂ) *
      (if ((j : ℤ)-i)%2 = 0 then 1 else axis w) := by
  let k : ℤ := (j : ℤ) - i
  let m : ℤ := k / 2
  let r : ℤ := k % 2
  have hz := axis_ne_zero hw
  have he : k = 2*m+r := by dsimp [m, r]; omega
  have hmod : r = 0 ∨ r = 1 := by dsimp [r]; omega
  have hpow : axis w ^ k = axis w ^ (2*m) * axis w ^ r := by
    rw [← zpow_add₀ hz, ← he]
  have hap : axis w ^ (2*m) = ((rotatedSign i j * (w^2)^m : ℝ) : ℂ) := by
    rw [zpow_mul, show axis w ^ (2 : ℤ) = axis w ^ (2 : ℕ) from rfl, axis_pow_two]
    rw [← ofReal_neg, ← ofReal_zpow]
    congr 1
    rw [show -(w^2) = (-1 : ℝ)*w^2 by ring, mul_zpow]
    rfl
  have hpart : axis w ^ r = if r = 0 then 1 else axis w := by
    rcases hmod with h | h <;> simp [h]
  calc
    _ = axis w ^ ((i : ℤ) + k) := by rw [show (i : ℤ) + k = (j : ℤ) by dsimp [k]; omega, zpow_natCast]
    _ = _ := by rw [zpow_add₀ hz, zpow_natCast, hpow, hap, hpart]; exact (mul_assoc _ _ _).symm

private theorem moment_rotated {w : ℝ} (hw : w ≠ 0) (b : ℝ[X]) (i j : ℕ) :
    moment b w j = normSq (axis w ^ i) * (rotatedSign i j * (w^2)^(((j : ℤ)-i)/2)) *
      (if ((j : ℤ)-i)%2 = 0 then (rotatedValue b i w).re else w * (rotatedValue b i w).im) := by
  let z := axis w ^ i
  let v := rotatedValue b i w
  let c := rotatedSign i j * (w^2)^(((j : ℤ)-i)/2)
  let d : ℂ := if ((j : ℤ)-i)%2 = 0 then 1 else axis w
  have hz : z ≠ 0 := pow_ne_zero _ (axis_ne_zero hw)
  have hv : Segment.value b (axis w) = z * v := by
    change Segment.value b (axis w) = z * (Segment.value b (axis w) / z)
    rw [mul_comm, div_mul_cancel₀ _ hz]
  have hnorm : z * star z = (normSq z : ℂ) := Complex.mul_conj z
  rw [moment, momentValue, rotated_power hw i j, hv, star_mul]
  change (((z * (c : ℂ)) * d) * (star v * star z)).re = _
  rw [show ((z * (c : ℂ)) * d) * (star v * star z) =
      (z * star z) * ((c : ℂ) * (d * star v)) by ring, hnorm]
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_assoc]
  change normSq z * c * (d * star v).re = _
  congr 1
  dsimp only [d]
  split <;> simp [v, axis, mul_re, mul_im]

/-- On any band with nonnegative rotated numerator components the displayed
actual corner minimizes the cleared pairing over the whole box. -/
theorem RawBox.corner_minimizes {n : ℕ} (K : RawBox n) {a b : ℝ[X]} (ha : K.Contains a)
    {w : ℝ} (hw : 0 < w) {i : ℕ} (hRe : 0 ≤ (rotatedValue b i w).re)
    (hIm : 0 ≤ (rotatedValue b i w).im) :
    Segment.pairing (K.corner i) b w ≤ Segment.pairing a b w := by
  rw [pairing_symm (K.corner i), pairing_symm a, pairing_eq_sum_moments _ _ (K.corner_contains i).1.le,
    pairing_eq_sum_moments _ _ ha.1.le]
  apply Finset.sum_le_sum
  intro j _
  have hj := ha.2 j
  rw [RawBox.corner, polynomial_coeff, RawBox.cornerCoeffs, moment_rotated hw.ne']
  have hV : 0 ≤ (if ((j : ℤ)-i)%2 = 0 then (rotatedValue b i w).re
    else w * (rotatedValue b i w).im) := by
    split
    · exact hRe
    · exact mul_nonneg hw.le hIm
  split
  · case isTrue hs =>
    apply mul_le_mul_of_nonneg_right hj.1
    exact mul_nonneg (mul_nonneg (normSq_nonneg _) (mul_nonneg hs (by positivity))) hV
  · case isFalse hs =>
    apply mul_le_mul_of_nonpos_right hj.2
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg _)
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (by positivity))) hV

end
end SPR.General.WideBoxes
