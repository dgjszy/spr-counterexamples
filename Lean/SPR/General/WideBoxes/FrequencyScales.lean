import SPR.General.WideBoxes.PairingBounds

/-!
# Separation of source and numerator frequencies

Each parity ladder uses a ratio of coefficients two places apart. Source
scales use upper endpoints. Numerator scales are controlled by the
opposing local budgets even when the leading and constant intervals are
arbitrary.
-/
namespace SPR.General.WideBoxes

open Polynomial

noncomputable section

/-- Squared frequency of the two leading terms in the real source block. -/
def RawBox.contactScale {n : ℕ} (K : RawBox n) (i : ℕ) : ℝ := K.lo i / K.hi (i+2)

/-- A squared scale formed from two upper endpoints of the same parity. -/
def RawBox.upperScale {n : ℕ} (K : RawBox n) (j : ℕ) : ℝ := K.hi j / K.hi (j+2)

theorem RawBox.contactScale_pos {n : ℕ} (K : RawBox n) (i : ℕ) :
    0 < K.contactScale i :=
  div_pos (K.lo_pos _) (K.hi_pos _)

theorem RawBox.upperScale_pos {n : ℕ} (K : RawBox n) (i : ℕ) :
    0 < K.upperScale i :=
  div_pos (K.hi_pos _) (K.hi_pos _)

theorem RawBox.upperScale_step {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) {j : ℕ} (hj : j + 3 ≤ n) :
    K.upperScale j ≤ epsilon^2 * K.upperScale (j+1) := by
  have h := K.source_two_step hs hw hj
  rw [← mul_div_assoc, div_le_div_iff₀ (K.hi_pos _) (K.hi_pos _)] at h
  unfold RawBox.upperScale
  rw [← mul_div_assoc, div_le_div_iff₀ (K.hi_pos _) (K.hi_pos _)]
  convert h using 1 <;> ring

theorem RawBox.upperScale_mono {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) {j k : ℕ} (hjk : j ≤ k) (hk : k + 2 ≤ n) :
    K.upperScale j ≤ K.upperScale k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simp
  | succ d ih =>
    apply (ih (by omega) (by omega)).trans
    have hh := K.upperScale_step hs hw (j := j+d) (by omega)
    rw [show j+(d+1)=j+d+1 by omega]
    exact hh.trans (mul_le_of_le_one_left (K.upperScale_pos _).le (by norm_num [epsilon]))

/-- The neighboring upper scales are separated from the center even
after accounting for the actual lower endpoint used there. -/
theorem RawBox.contactScale_upper {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) {i : ℕ} (hi : 1 ≤ i) (hn : i + 3 ≤ n) :
    K.contactScale i ≤ epsilon^3 * K.upperScale (i+1) := by
  have h₁ := div_le_div_of_nonneg_right (K.wide_nat hw hi (by omega))
    (K.hi_pos (i+2)).le
  have h₂ := K.upperScale_step hs hw hn
  unfold RawBox.contactScale
  rw [mul_div_assoc] at h₁
  calc
    _ ≤ epsilon * K.upperScale i := h₁
    _ ≤ epsilon * (epsilon^2 * K.upperScale (i+1)) :=
      mul_le_mul_of_nonneg_left h₂ epsilon_pos.le
    _ = _ := by ring

/-- Natural-index four-coefficient inequality. -/
theorem RawBox.four_coefficient_nat {n : ℕ} (K : RawBox n) (hs : K.Stable)
    {i : ℕ} (hi : 1 ≤ i) (hn : i+2 ≤ n) :
    K.hi (i-1) * K.hi (i+2) < K.lo i * K.lo (i+1) := by
  simpa only [RawBox.lo, RawBox.hi, dif_pos (show i-1≤n by omega), dif_pos hn,
    dif_pos (show i≤n by omega), dif_pos (show i+1≤n by omega)]
    using K.four_coefficient hs i hi hn

/-- The omitted term directly below the real source block. -/
theorem RawBox.contactScale_real_low {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) {i : ℕ} (hi : 2 ≤ i) (hn : i+2 ≤ n) :
    K.hi (i-2) ≤ epsilon^2 * (K.lo i * K.contactScale i) := by
  have hl := (K.four_coefficient_nat hs (i := i-1) (by omega) (by omega)).le
  rw [show i-1-1=i-2 by omega, show i-1+2=i+1 by omega, show i-1+1=i by omega] at hl
  have hu := (K.four_coefficient_nat hs (i := i) (by omega) hn).le
  have hw₁ := K.wide_nat hw (j := i-1) (by omega) (by omega)
  have hw₂ := K.wide_nat hw (j := i+1) (by omega) (by omega)
  have hprod := mul_le_mul hl hu (mul_pos (K.hi_pos _) (K.hi_pos _)).le
    (mul_pos (K.lo_pos _) (K.lo_pos _)).le
  have hwidth := mul_le_mul hw₁ hw₂ (K.lo_pos _).le
    (mul_pos epsilon_pos (K.hi_pos _)).le
  have hsum : K.hi (i-2)*K.hi (i+2) * (K.hi (i-1)*K.hi (i+1)) ≤
      (epsilon^2*(K.lo i)^2) * (K.hi (i-1)*K.hi (i+1)) := by
    calc
      _ ≤ (K.lo (i-1)*K.lo (i+1))*(K.lo i)^2 := by nlinarith only [hprod]
      _ ≤ (epsilon*K.hi (i-1) * (epsilon*K.hi (i+1)))*(K.lo i)^2 :=
        mul_le_mul_of_nonneg_right hwidth (sq_nonneg _)
      _ = _ := by ring
  have h := le_of_mul_le_mul_right hsum (mul_pos (K.hi_pos _) (K.hi_pos _))
  rw [RawBox.contactScale, show epsilon^2*(K.lo i*(K.lo i/K.hi (i+2))) =
    (epsilon^2*(K.lo i)^2)/K.hi (i+2) by ring, le_div_iff₀ (K.hi_pos _)]
  exact h

theorem RawBox.contactScale_lower {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) {i : ℕ} (hi : 2 ≤ i) (hn : i+2 ≤ n) :
    K.upperScale (i-2) ≤ epsilon^3 * K.contactScale i := by
  have hl := K.contactScale_real_low hs hw hi hn
  have hw₀ := K.wide_nat hw (j := i) (by omega) (by omega)
  rw [RawBox.upperScale, show i-2+2=i by omega, div_le_iff₀ (K.hi_pos _)]
  calc
    _ ≤ epsilon^2 * (K.lo i*K.contactScale i) := hl
    _ ≤ epsilon^2 * ((epsilon*K.hi i)*K.contactScale i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw₀
        (K.contactScale_pos _).le) (sq_nonneg _)
    _ = _ := by ring

/-- Numerator scale associated to the central index `j`. -/
def numeratorScale (b : ℝ[X]) (j : ℕ) : ℝ := b.coeff (j-1) / b.coeff (j+1)

theorem CoefficientControl.scale_pos {n : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hb : CoefficientControl K b) {j : ℕ} (hj : j+1 ≤ n) :
    0 < numeratorScale b j :=
  div_pos (hb.positive _ (by omega)) (hb.positive _ hj)

/-- Two successive numerator scales are separated by a factor uniform in the order. -/
theorem CoefficientControl.scale_step {n : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hw : K.Wide) (hb : CoefficientControl K b) {j : ℕ}
    (hj : 1 ≤ j) (hn : j+2 ≤ n) :
    numeratorScale b j ≤ 2*epsilon^2 * numeratorScale b (j+1) := by
  have hl₀ := hb.lower (j-1) (by omega)
  rw [RawBox.lowBudget, show j-1+2=j+1 by omega, show j-1+1=j by omega] at hl₀
  have hu₀ := hb.upper (j+1) (by omega) (by omega)
  rw [RawBox.highBudget, show j+1-1=j by omega] at hu₀
  have hl : (7/8 : ℝ) * (K.hi (j+1) * b.coeff (j-1)) ≤ b.coeff j * K.lo j := by
    have h := mul_le_mul_of_nonneg_right hl₀ (K.lo_pos j).le
    convert h using 1
    field_simp [(K.lo_pos j).ne']
    <;> ring
  have hu : b.coeff (j+2) * K.hi j ≤ (9/8 : ℝ) * (K.lo (j+1) * b.coeff (j+1)) := by
    have h := mul_le_mul_of_nonneg_right hu₀ (K.hi_pos j).le
    convert h using 1
    field_simp [(K.hi_pos j).ne']
    <;> ring
  have hprod := mul_le_mul hl hu (mul_nonneg (hb.positive _ hn).le (K.hi_pos _).le)
    (mul_nonneg (hb.positive j (by omega)).le (K.lo_pos j).le)
  have hw₁ := K.wide_nat hw hj (by omega)
  have hw₂ := K.wide_nat hw (j := j+1) (by omega) (by omega)
  have hw₃ := mul_le_mul hw₁ hw₂ (K.lo_pos _).le (mul_pos epsilon_pos (K.hi_pos _)).le
  have hh : (7/8 : ℝ) * (b.coeff (j-1) * b.coeff (j+2)) *
        (K.hi j * K.hi (j+1)) ≤
      ((9/8 : ℝ)*epsilon^2) * (b.coeff j * b.coeff (j+1)) * (K.hi j * K.hi (j+1)) := by
    calc
      _ ≤ ((9/8 : ℝ) * (b.coeff j * b.coeff (j+1))) * (K.lo j * K.lo (j+1)) := by
        nlinarith only [hprod]
      _ ≤ ((9/8 : ℝ) * (b.coeff j * b.coeff (j+1))) *
          ((epsilon*K.hi j)*(epsilon*K.hi (j+1))) :=
        mul_le_mul_of_nonneg_left hw₃ (mul_nonneg (by norm_num)
          (mul_nonneg (hb.positive _ (by omega)).le (hb.positive _ (by omega)).le))
      _ = _ := by ring
  have h := le_of_mul_le_mul_right hh (mul_pos (K.hi_pos _) (K.hi_pos _))
  have hp : 0 ≤ epsilon^2 * (b.coeff j * b.coeff (j+1)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (hb.positive _ (by omega)).le
      (hb.positive _ (by omega)).le)
  unfold numeratorScale
  rw [show j+1-1=j by omega, ← mul_div_assoc,
    div_le_div_iff₀ (hb.positive _ (by omega)) (hb.positive _ hn)]
  nlinarith only [h, hp]

theorem CoefficientControl.scale_mono {n : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hw : K.Wide) (hb : CoefficientControl K b) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k+1 ≤ n) :
    numeratorScale b j ≤ numeratorScale b k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simp
  | succ d ih =>
    apply (ih (by omega) (by omega)).trans
    have hh := hb.scale_step hw (j := j+d) (by omega) (by omega)
    rw [show j+(d+1)=j+d+1 by omega]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (by norm_num [epsilon] : 2*epsilon^2 ≤ 1) (hb.scale_pos (by omega : j+d+2 ≤ n)).le
        |>.trans_eq (one_mul _))

end
end SPR.General.WideBoxes
