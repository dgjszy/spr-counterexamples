import SPR.General.WideBoxes.FrequencyScales
import SPR.General.WideBoxes.ScaledParity

/-!
# Source tail bounds in the contact scale

The nearest omitted endpoint is already small in its local units. All
following terms decay by the separation of the upper endpoint scales.
-/
namespace SPR.General.WideBoxes

open Polynomial

noncomputable section

/-- First omitted term above the linear term of the real source block. -/
theorem RawBox.contactScale_real_high {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) {i : ℕ} (hi : 1 ≤ i) (hn : i+4 ≤ n) :
    K.hi (i+4) * K.contactScale i ^ 2 ≤ epsilon^2 * K.lo i := by
  have h := K.contactScale_upper hs hw hi (by omega : i+3 ≤ n)
  have hm := K.upperScale_mono hs hw (show i+1 ≤ i+2 by omega) hn
  have ht : K.contactScale i ≤ epsilon^2 * K.upperScale (i+2) := by
    calc
      _ ≤ epsilon^3 * K.upperScale (i+1) := h
      _ ≤ epsilon^2 * K.upperScale (i+1) :=
        mul_le_mul_of_nonneg_right (by norm_num [epsilon]) (K.upperScale_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  unfold RawBox.upperScale at ht
  rw [show i+2+2=i+4 by omega, ← mul_div_assoc, le_div_iff₀ (K.hi_pos _)] at ht
  have hprod := mul_le_mul_of_nonneg_right ht (K.contactScale_pos i).le
  have he : K.hi (i+2) * K.contactScale i = K.lo i := by
    unfold RawBox.contactScale
    field_simp [(K.hi_pos (i+2)).ne']
  rw [mul_assoc (epsilon^2), he] at hprod
  nlinarith only [hprod]

/-- First omitted term above the constant term of the odd source block. -/
theorem RawBox.contactScale_odd_high {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) {i : ℕ} (hi : 1 ≤ i) (hn : i+3 ≤ n) :
    K.hi (i+3) * K.contactScale i ≤ epsilon^2 * K.lo (i+1) := by
  have h := (K.four_coefficient_nat hs (i := i+1) (by omega) (by omega)).le
  rw [show i+1-1=i by omega, show i+1+2=i+3 by omega] at h
  have h₁ := K.wide_nat hw hi (by omega)
  have h₂ := K.wide_nat hw (j := i+2) (by omega) (by omega)
  have h₃ := mul_le_mul h₁ h₂ (K.lo_pos _).le (mul_pos epsilon_pos (K.hi_pos _)).le
  have hraw : (K.hi (i+3) * K.lo i) * K.hi i ≤
      ((epsilon^2 * K.lo (i+1)) * K.hi (i+2)) * K.hi i := by
    calc
      _ ≤ K.lo (i+1) * (K.lo i * K.lo (i+2)) := by
        nlinarith only [mul_le_mul_of_nonneg_right h (K.lo_pos i).le]
      _ ≤ K.lo (i+1) * ((epsilon*K.hi i)*(epsilon*K.hi (i+2))) :=
        mul_le_mul_of_nonneg_left h₃ (K.lo_pos _).le
      _ = _ := by ring
  have hh := le_of_mul_le_mul_right hraw (K.hi_pos i)
  rw [RawBox.contactScale, ← mul_div_assoc, div_le_iff₀ (K.hi_pos _)]
  exact hh

/-- The leading inverse term in the odd block has coefficient (1/D_i). -/
theorem RawBox.contactScale_odd_anchor {n : ℕ} (K : RawBox n) (i : ℕ) :
    K.hi (i-1) / (K.lo (i+1)*K.contactScale i) = 1 / K.interfaceRatio i := by
  unfold RawBox.interfaceRatio RawBox.highBudget RawBox.lowBudget RawBox.contactScale
  field_simp [(K.lo_pos i).ne', (K.lo_pos (i+1)).ne', (K.hi_pos (i-1)).ne',
    (K.hi_pos (i+2)).ne']

/-- First omitted term below the inverse term of the odd source block. -/
theorem RawBox.contactScale_odd_low {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) {i : ℕ} (hi : 3 ≤ i) (hn : i+2 ≤ n) :
    K.hi (i-3) ≤ epsilon^2 * (K.lo (i+1)*K.contactScale i^2) := by
  have hLo := K.contactScale_lower hs hw (by omega : 2 ≤ i) hn
  have hm := K.upperScale_mono hs hw (show i-3 ≤ i-2 by omega) (by omega)
  have hT : K.upperScale (i-3) ≤ epsilon^2*K.contactScale i := by
    exact hm.trans (hLo.trans (mul_le_mul_of_nonneg_right
      (by norm_num [epsilon]) (K.contactScale_pos _).le))
  have hmain := (K.four_coefficient_nat hs (by omega : 1 ≤ i) hn).le
  have ha : K.hi (i-1) ≤ K.lo (i+1)*K.contactScale i := by
    unfold RawBox.contactScale
    rw [← mul_div_assoc, le_div_iff₀ (K.hi_pos _), mul_comm (K.lo (i+1))]
    exact hmain
  rw [RawBox.upperScale, show i-3+2=i-1 by omega, div_le_iff₀ (K.hi_pos _)] at hT
  calc
    _ ≤ epsilon^2*K.contactScale i*K.hi (i-1) := hT
    _ ≤ epsilon^2*K.contactScale i*(K.lo (i+1)*K.contactScale i) :=
      mul_le_mul_of_nonneg_left ha (mul_nonneg (sq_nonneg _) (K.contactScale_pos _).le)
    _ = _ := by ring

end
end SPR.General.WideBoxes
