import SPR.General.WideBoxes.Bands

/-!
# Pairing coefficient envelopes on widened bands

After the two positive anchors, multiply each coefficient envelope
by its power of squared frequency. The resulting tails decrease
geometrically throughout the entire widened band.
-/
namespace SPR.General.WideBoxes

open Polynomial

noncomputable section

def envelope {n : ℕ} (K : RawBox n) (b : ℝ[X]) (j : ℕ) : ℝ :=
  b.coeff j * K.hi j

def bandDecay : ℝ := 8*epsilon^3

theorem bandDecay_pos : 0 < bandDecay := by norm_num [bandDecay, epsilon]

theorem pairingCoeff_at_zero (a b : ℝ[X]) :
    pairingCoeff a b 0 = b.coeff 0*a.coeff 0 := by simp [pairingCoeff_distance]

theorem pairingCoeff_at_top {n : ℕ} {a b : ℝ[X]} (ha : a.natDegree ≤ n)
    (hb : b.natDegree ≤ n) : pairingCoeff a b n = b.coeff n*a.coeff n := by
  rw [pairingCoeff_distance]
  suffices h : ∑ j ∈ Finset.range n, (-1 : ℝ)^(j+1) *
      (b.coeff (n-(j+1))*a.coeff (n+j+1) + a.coeff (n-(j+1))*b.coeff (n+j+1)) = 0 by
    rw [h, add_zero]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_eq_zero_of_natDegree_lt (p := a) (by omega : a.natDegree < n+j+1),
    coeff_eq_zero_of_natDegree_lt (p := b) (by omega : b.natDegree < n+j+1)]
  ring

theorem pairingCoeff_envelope {n : ℕ} {K : RawBox n} {a b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (ha : K.Contains a) (hb : CoefficientControl K b)
    {j : ℕ} (hj : j ≤ n) : |pairingCoeff a b j| ≤ 4*envelope K b j := by
  have hbp := hb.positive j hj
  have hap := K.coeff_pos ha ⟨j, by omega⟩
  have ha' : a.coeff j ≤ K.hi j := by simpa [RawBox.hi, hj] using (ha.2 ⟨j, by omega⟩).2
  have hprod : 0 ≤ envelope K b j := mul_nonneg hbp.le (K.hi_pos _).le
  have hle := mul_le_mul_of_nonneg_left ha' hbp.le
  by_cases h₀ : j = 0
  · subst j
    rw [pairingCoeff_at_zero, abs_of_pos (mul_pos hbp hap)]
    unfold envelope at hprod ⊢
    nlinarith only [hle, hprod]
  by_cases hn : j = n
  · subst j
    rw [pairingCoeff_at_top ha.1.le hb.degree.le, abs_of_pos (mul_pos hbp hap)]
    unfold envelope at hprod ⊢
    nlinarith only [hle, hprod]
  have hdiag := pairingCoeff_diagonal_error hs hw ha hb hj
  have hsmall := mul_le_mul_of_nonneg_left (K.wide_nat hw (by omega : 1 ≤ j)
    (by omega : j < n)) hbp.le
  calc
    _ = |(pairingCoeff a b j-b.coeff j*a.coeff j)+b.coeff j*a.coeff j| := by
      congr 1
      ring
    _ ≤ |pairingCoeff a b j-b.coeff j*a.coeff j|+|b.coeff j*a.coeff j| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_pos (mul_pos hbp hap)]
      dsimp [envelope] at hprod ⊢
      nlinarith only [hdiag, hsmall, hle, hprod, show epsilon = 1/100000 by rfl]

private theorem low_product {n : ℕ} {K : RawBox n} {b : ℝ[X]} (hb : CoefficientControl K b)
    {i : ℕ} (hn : i+3 ≤ n) :
    (49/64 : ℝ)*(K.hi (i+2)*K.hi (i+3)*b.coeff i) ≤
      b.coeff (i+2)*(K.lo (i+1)*K.lo (i+2)) := by
  have h₀ := hb.lower i (by omega)
  have h₁ := hb.lower (i+1) (by omega)
  unfold RawBox.lowBudget at h₀ h₁
  rw [show i+1+2=i+3 by omega] at h₁
  have h₀' : (7/8 : ℝ)*(K.hi (i+2)*b.coeff i) ≤ b.coeff (i+1)*K.lo (i+1) := by
    have h := mul_le_mul_of_nonneg_right h₀ (K.lo_pos (i+1)).le
    convert h using 1
    field_simp [(K.lo_pos (i+1)).ne']
    <;> ring
  have h₁' : (7/8 : ℝ)*(K.hi (i+3)*b.coeff (i+1)) ≤ b.coeff (i+2)*K.lo (i+2) := by
    have h := mul_le_mul_of_nonneg_right h₁ (K.lo_pos (i+2)).le
    convert h using 1
    field_simp [(K.lo_pos (i+2)).ne']
    <;> ring
  have hp := hb.positive (i+1) (by omega)
  have hmul := mul_le_mul h₀' h₁' (mul_nonneg (by norm_num)
    (mul_nonneg (K.hi_pos _).le hp.le)) (mul_nonneg hp.le (K.lo_pos _).le)
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hmul]

private theorem high_product {n : ℕ} {K : RawBox n} {b : ℝ[X]} (hb : CoefficientControl K b)
    {i : ℕ} (hi : 2 ≤ i) (hn : i+1 ≤ n) :
    b.coeff (i+1)*(K.hi (i-2)*K.hi (i-1)) ≤
      (81/64 : ℝ)*(K.lo (i-1)*K.lo i*b.coeff (i-1)) := by
  have h₀ := hb.upper (i-1) (by omega) (by omega)
  have h₁ := hb.upper i (by omega) hn
  unfold RawBox.highBudget at h₀ h₁
  rw [show i-1+1=i by omega, show i-1-1=i-2 by omega] at h₀
  have h₀' : b.coeff i*K.hi (i-2) ≤ (9/8 : ℝ)*(K.lo (i-1)*b.coeff (i-1)) := by
    have h := mul_le_mul_of_nonneg_right h₀ (K.hi_pos (i-2)).le
    convert h using 1
    field_simp [(K.hi_pos (i-2)).ne']
    <;> ring
  have h₁' : b.coeff (i+1)*K.hi (i-1) ≤ (9/8 : ℝ)*(K.lo i*b.coeff i) := by
    have h := mul_le_mul_of_nonneg_right h₁ (K.hi_pos (i-1)).le
    convert h using 1
    field_simp [(K.hi_pos (i-1)).ne']
    <;> ring
  have hp := hb.positive i (by omega)
  have hmul := mul_le_mul h₀' h₁' (mul_nonneg (hb.positive _ hn).le (K.hi_pos _).le)
    (mul_nonneg (by norm_num) (mul_nonneg (K.lo_pos _).le (hb.positive _ (by omega)).le))
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hmul]

private theorem width_product {n : ℕ} {K : RawBox n} (hw : K.Wide)
    {j : ℕ} (hj : 1 ≤ j) (hn : j+1 < n) :
    K.lo j*K.lo (j+1) ≤ epsilon^2*(K.hi j*K.hi (j+1)) := by
  have h := mul_le_mul (K.wide_nat hw hj (by omega))
    (K.wide_nat hw (j := j+1) (by omega) hn) (K.lo_pos _).le
    (mul_pos epsilon_pos (K.hi_pos _)).le
  nlinarith only [h]

/-- Each upper tail term costs at most one factor of `bandDecay` relative
to the preceding coefficient envelope. -/
theorem envelope_step_high {n i j : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (hb : CoefficientControl K b)
    (hij : i+2 ≤ j) (hjn : j < n) {t : ℝ} (ht : 0 < t) (hband : Band n b i t) :
    t*envelope K b (j+1) ≤ bandDecay*envelope K b j := by
  have hU := hband.2 (by omega)
  unfold numeratorScale at hU
  rw [show i+1-1=i by omega, ← mul_div_assoc,
    le_div_iff₀ (hb.positive _ (by omega : i+1+1 ≤ n))] at hU
  have hlow := low_product hb (i := i) (by omega)
  have hwid := width_product hw (j := i+1) (by omega) (by omega)
  have hp := hb.positive (i+2) (by omega)
  have hmul := mul_le_mul_of_nonneg_left hlow ht.le
  have hT : t*K.hi (i+3) ≤ 3*epsilon^2*K.hi (i+1) := by
    have h₀ := mul_le_mul_of_nonneg_right hU
      (mul_nonneg (sq_nonneg epsilon) (mul_nonneg (K.hi_pos (i+2)).le (K.hi_pos (i+1)).le))
    have h₁ := mul_le_mul_of_nonneg_left hwid (mul_pos ht hp).le
    have h₂ : (49/64 : ℝ)*(t*K.hi (i+3))*(K.hi (i+2)*b.coeff i) ≤
        (2*epsilon^2*K.hi (i+1))*(K.hi (i+2)*b.coeff i) := by
      nlinarith only [hmul, h₀, h₁]
    have h₃ := le_of_mul_le_mul_right h₂
      (mul_pos (K.hi_pos _) (hb.positive i (by omega)))
    have h₄ : 0 ≤ epsilon^2*K.hi (i+1) := mul_nonneg (sq_nonneg _) (K.hi_pos _).le
    nlinarith only [h₃, h₄]
  have hs₀ : t ≤ 3*epsilon^2*K.upperScale (i+1) := by
    unfold RawBox.upperScale
    rw [show i+1+2=i+3 by omega, ← mul_div_assoc, le_div_iff₀ (K.hi_pos _)]
    exact hT
  have hs₁ := K.upperScale_mono hs hw (show i+1 ≤ j-1 by omega)
    (by omega : j-1+2 ≤ n)
  have hs₂ := hs₀.trans (mul_le_mul_of_nonneg_left hs₁ (by positivity : 0 ≤ 3*epsilon^2))
  unfold RawBox.upperScale at hs₂
  rw [show j-1+2=j+1 by omega, ← mul_div_assoc, le_div_iff₀ (K.hi_pos _)] at hs₂
  have hB := hb.upper j (by omega) (by omega)
  unfold RawBox.highBudget at hB
  have hC : b.coeff (j+1)*K.hi (j-1) ≤ (9/8 : ℝ)*(K.lo j*b.coeff j) := by
    have h := mul_le_mul_of_nonneg_right hB (K.hi_pos (j-1)).le
    convert h using 1
    field_simp [(K.hi_pos (j-1)).ne']
    <;> ring
  have hD := mul_le_mul hs₂ hC
    (mul_nonneg (hb.positive _ (by omega)).le (K.hi_pos _).le)
    (mul_nonneg (by positivity : 0 ≤ 3*epsilon^2) (K.hi_pos _).le)
  have hE := mul_le_mul_of_nonneg_left (K.wide_nat hw (by omega : 1 ≤ j) hjn)
    (mul_nonneg (by positivity : 0 ≤ (27/8 : ℝ)*epsilon^2) (hb.positive j hjn.le).le)
  unfold envelope bandDecay
  apply le_of_mul_le_mul_right _ (K.hi_pos (j-1))
  have hF := mul_le_mul_of_nonneg_right hE (K.hi_pos (j-1)).le
  have hG := mul_nonneg (pow_nonneg epsilon_pos.le 3)
    (mul_nonneg (hb.positive j hjn.le).le (mul_nonneg (K.hi_pos j).le (K.hi_pos (j-1)).le))
  nlinarith only [hD, hF, hG]

/-- The lower tail satisfies the same coefficient envelope bound when
weighted by successive inverse powers. -/
theorem envelope_step_low {n i j : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (hb : CoefficientControl K b) (hi : i < n)
    (hj : 1 ≤ j) (hji : j ≤ i-1) {t : ℝ} (ht : 0 < t) (hband : Band n b i t) :
    envelope K b (j-1) ≤ bandDecay*t*envelope K b j := by
  have hL := hband.1 (by omega)
  unfold numeratorScale at hL
  have hL' : b.coeff (i-1) ≤ 2*t*b.coeff (i+1) := by
    rw [div_div, div_le_iff₀ (mul_pos (hb.positive _ (by omega)) (by norm_num))] at hL
    nlinarith only [hL]
  have hhigh := high_product hb (i := i) (by omega) (by omega)
  have hwid := width_product hw (j := i-1) (by omega) (by simpa [show i-1+1=i by omega])
  rw [show i-1+1=i by omega] at hwid
  have hp := hb.positive (i-1) (by omega)
  have hmul := mul_le_mul_of_nonneg_left hhigh (mul_pos (by norm_num : (0 : ℝ) < 2) ht).le
  have hT : K.hi (i-2) ≤ 3*epsilon^2*t*K.hi i := by
    have h₀ := mul_le_mul_of_nonneg_right hL'
      (mul_nonneg (K.hi_pos (i-2)).le (K.hi_pos (i-1)).le)
    have h₁ := mul_le_mul_of_nonneg_right hwid
      (mul_nonneg (by positivity : 0 ≤ (81/64 : ℝ)*(2*t)) hp.le)
    have h₂ : K.hi (i-2)*(b.coeff (i-1)*K.hi (i-1)) ≤
        ((81/32 : ℝ)*epsilon^2*t*K.hi i)*(b.coeff (i-1)*K.hi (i-1)) := by
      nlinarith only [hmul, h₀, h₁]
    have h₃ := le_of_mul_le_mul_right h₂ (mul_pos hp (K.hi_pos _))
    have h₄ : 0 ≤ epsilon^2*t*K.hi i :=
      mul_nonneg (mul_nonneg (sq_nonneg _) ht.le) (K.hi_pos _).le
    nlinarith only [h₃, h₄]
  have hs₀ : K.upperScale (i-2) ≤ 3*epsilon^2*t := by
    unfold RawBox.upperScale
    rw [show i-2+2=i by omega, div_le_iff₀ (K.hi_pos _)]
    exact hT
  have hs₁ := (K.upperScale_mono hs hw (show j-1 ≤ i-2 by omega)
    (by omega : i-2+2 ≤ n)).trans hs₀
  unfold RawBox.upperScale at hs₁
  rw [show j-1+2=j+1 by omega, div_le_iff₀ (K.hi_pos _)] at hs₁
  have hB := hb.lower (j-1) (by omega)
  unfold RawBox.lowBudget at hB
  rw [show j-1+2=j+1 by omega, show j-1+1=j by omega] at hB
  have hC : (7/8 : ℝ)*(b.coeff (j-1)*K.hi (j+1)) ≤ b.coeff j*K.lo j := by
    have h := mul_le_mul_of_nonneg_right hB (K.lo_pos j).le
    convert h using 1
    field_simp [(K.lo_pos j).ne']
    <;> ring
  have hD := mul_le_mul hC hs₁ (K.hi_pos _).le
    (mul_nonneg (hb.positive j (by omega)).le (K.lo_pos _).le)
  have hE := mul_le_mul_of_nonneg_left (K.wide_nat hw hj (by omega))
    (mul_nonneg (by positivity : 0 ≤ 3*epsilon^2*t) (hb.positive j (by omega)).le)
  unfold envelope bandDecay
  have hF := mul_le_mul_of_nonneg_right hE (K.hi_pos (j+1)).le
  have hG : 0 ≤ (epsilon^3*t)*(b.coeff j*K.hi j)*K.hi (j+1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg epsilon_pos.le 3) ht.le)
      (mul_nonneg (hb.positive j (by omega)).le (K.hi_pos j).le)) (K.hi_pos _).le
  apply le_of_mul_le_mul_right _ (K.hi_pos (j+1))
  nlinarith only [hD, hF, hG]

end
end SPR.General.WideBoxes
