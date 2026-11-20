import SPR.General.WideBoxes.NumeratorBlocks

/-!
# All positive frequencies have a compatible corner band

In the middle of a band both central parity terms dominate their
tails. Near a transition one parity remains positive. The sign of the
other parity selects one of the adjacent rotations and its actual
minimizing corner.
-/
namespace SPR.General.WideBoxes

open Polynomial Complex

noncomputable section

/-- The widened interval on which positivity for corner `i` will be proved.
The two endpoint bands have only one finite bound. -/
def Band (n : ℕ) (b : ℝ[X]) (i : ℕ) (t : ℝ) : Prop :=
  (1 ≤ i → numeratorScale b i / 2 ≤ t) ∧
    (i+1 < n → t ≤ 2*numeratorScale b (i+1))

private def Middle (n : ℕ) (b : ℝ[X]) (i : ℕ) (t : ℝ) : Prop :=
  (1 ≤ i → 2*numeratorScale b i ≤ t) ∧
    (i+1 < n → t ≤ numeratorScale b (i+1)/2)

private def Transition (b : ℝ[X]) (j : ℕ) (t : ℝ) : Prop :=
  numeratorScale b j/2 ≤ t ∧ t ≤ 2*numeratorScale b j

private theorem exists_middle_or_transition (n : ℕ) (hn : 1 ≤ n) (b : ℝ[X]) (t : ℝ) :
    (∃ i < n, Middle n b i t) ∨ (∃ j, 1 ≤ j ∧ j < n ∧ Transition b j t) := by
  classical
  by_cases h : ∃ j, 1 ≤ j ∧ j < n ∧ t ≤ 2*numeratorScale b j
  · let j := Nat.find h
    obtain ⟨hj, hjn, hT⟩ := Nat.find_spec h
    by_cases hhalf : numeratorScale b j/2 ≤ t
    · exact Or.inr ⟨j, hj, hjn, hhalf, hT⟩
    · refine Or.inl ⟨j-1, by omega, ?_, ?_⟩
      · intro hp
        by_contra! hC
        have hmin := Nat.find_min h (show j-1 < Nat.find h by omega)
        exact hmin ⟨hp, by omega, hC.le⟩
      · intro _
        rw [show j-1+1=j by omega]
        exact (lt_of_not_ge hhalf).le
  · refine Or.inl ⟨n-1, by omega, ?_, ?_⟩
    · intro hp
      exact le_of_not_ge (fun hh ↦ h ⟨n-1, hp, by omega, hh⟩)
    · intro hC
      omega

private theorem middle_components {n i : ℕ} {K : RawBox n} {b : ℝ[X]} (hwide : K.Wide)
    (hb : CoefficientControl K b) (hi : i < n) {w : ℝ} (hw : 0 < w)
    (hM : Middle n b i (w^2)) :
    Band n b i (w^2) ∧ 0 ≤ (rotatedValue b i w).re ∧ 0 ≤ (rotatedValue b i w).im := by
  let q := scaleDecay
  have hq : 0 ≤ q := scaleDecay_pos.le
  have ht : 0 < w^2 := pow_pos hw _
  have hsmall : q/2 + (1/2 : ℝ) < 1-scaleDecay := by norm_num [q, scaleDecay, epsilon]
  have hL : 0 < parityBlock n b i (w^2) := by
    apply numerator_block_pos hwide hb hi.le ht (div_nonneg hq (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 1/2) hsmall
    · intro hl
      have h := hb.scale_step hwide (j := i-1) (by omega) (by omega)
      rw [show i-1+1=i by omega] at h
      have hm := mul_le_mul_of_nonneg_left (hM.1 (by omega)) hq
      change numeratorScale b (i-1) ≤ q*numeratorScale b i at h
      nlinarith only [h, hm]
    · intro hr
      have h := hM.2 (by omega)
      linarith
  have hH : 0 < parityBlock n b (i+1) (w^2) := by
    apply numerator_block_pos hwide hb (by omega : i+1 ≤ n) ht (by norm_num : (0 : ℝ) ≤ 1/2)
      (show 0 ≤ q / 2 from div_nonneg hq (by norm_num)) (by linarith only [hsmall])
    · intro hl
      rw [show i+1-1=i by omega]
      linarith only [hM.1 (by omega : 1 ≤ i)]
    · intro hh
      have hs := hb.scale_step hwide (j := i+1) (by omega) (by omega)
      have hm := hM.2 (by omega)
      change numeratorScale b (i+1) ≤ q*numeratorScale b (i+1+1) at hs
      linarith only [hs, hm]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hl
    have h := hb.scale_pos (j := i) (by omega)
    linarith only [hM.1 hl, h]
  · intro hh
    have h := hb.scale_pos (j := i+1) (by omega)
    linarith only [hM.2 hh, h]
  · rw [rotated_real_parityBlock b (by rw [hb.degree]) hi.le hw.ne']
    exact hL.le
  · rw [rotated_imaginary_parityBlock b (by rw [hb.degree]) (by omega : i+1 ≤ n) hw.ne']
    exact (mul_pos hw hH).le

private theorem transition_components {n j : ℕ} {K : RawBox n} {b : ℝ[X]} (hwide : K.Wide)
    (hb : CoefficientControl K b) (hj : 1 ≤ j) (hjn : j < n) {w : ℝ} (hw : 0 < w)
    (hJ : Transition b j (w^2)) :
    ∃ i < n, Band n b i (w^2) ∧ 0 ≤ (rotatedValue b i w).re ∧
      0 ≤ (rotatedValue b i w).im := by
  let q := scaleDecay
  have hq : 0 ≤ q := scaleDecay_pos.le
  have ht : 0 < w^2 := pow_pos hw _
  have hsmall : 2*q + 2*q < 1-scaleDecay := by norm_num [q, scaleDecay, epsilon]
  have hB : 0 < parityBlock n b j (w^2) := by
    apply numerator_block_pos hwide hb hjn.le ht (by positivity : 0 ≤ 2*q)
      (by positivity : 0 ≤ 2*q) hsmall
    · intro hL
      have hs := hb.scale_step hwide (j := j-1) (by omega) (by omega)
      rw [show j-1+1=j by omega] at hs
      have h := mul_le_mul_of_nonneg_left hJ.1 hq
      change numeratorScale b (j-1) ≤ q*numeratorScale b j at hs
      nlinarith only [hs, h]
    · intro hH
      have hs := hb.scale_step hwide (j := j) hj hH
      change numeratorScale b j ≤ q*numeratorScale b (j+1) at hs
      have hh : (w^2 : ℝ) ≤ 2*numeratorScale b j := hJ.2
      linarith only [hs, hh]
  have hRe : 0 < (rotatedValue b j w).re := by
    rw [rotated_real_parityBlock b (by rw [hb.degree]) hjn.le hw.ne']
    exact hB
  by_cases hIm : 0 ≤ (rotatedValue b j w).im
  · refine ⟨j, hjn, ⟨fun _ ↦ hJ.1, ?_⟩, hRe.le, hIm⟩
    intro hh
    have h := hb.scale_mono hwide hj (show j ≤ j+1 by omega) (by omega)
    linarith only [h, hJ.2]
  · refine ⟨j-1, by omega, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro hl
      have h := hb.scale_mono hwide hl (show j-1 ≤ j by omega) (by omega)
      linarith only [h, hJ.1]
    · intro _
      simpa only [show j-1+1=j by omega] using hJ.2
    · rw [rotated_next hw.ne', show j-1+1=j by omega]
      simp only [axis, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
        mul_zero, sub_zero, zero_sub, zero_add]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hw.le (le_of_not_ge hIm))
    · rw [rotated_next hw.ne', show j-1+1=j by omega]
      simp only [axis, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
        mul_zero, sub_zero, zero_sub, zero_add]
      exact mul_nonneg hw.le hRe.le

/-- Every positive frequency can use a widened band whose actual
corner minimizes the pairing over the entire ordinary box. -/
theorem exists_compatible_band {n : ℕ} {K : RawBox n} {b : ℝ[X]} (hn : 1 ≤ n)
    (hwide : K.Wide) (hb : CoefficientControl K b) {w : ℝ} (hw : 0 < w) :
    ∃ i < n, Band n b i (w^2) ∧ 0 ≤ (rotatedValue b i w).re ∧
      0 ≤ (rotatedValue b i w).im := by
  rcases exists_middle_or_transition n hn b (w^2) with ⟨i, hi, hm⟩ | ⟨j, hj, hjn, ht⟩
  · exact ⟨i, hi, middle_components hwide hb hi hw hm⟩
  · exact transition_components hwide hb hj hjn hw ht

end
end SPR.General.WideBoxes
