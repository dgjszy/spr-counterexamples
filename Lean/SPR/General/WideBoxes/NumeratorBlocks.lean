import SPR.General.WideBoxes.Candidate
import SPR.General.WideBoxes.LadderBounds

/-!
# Signs and first jets of the actual numerator blocks

The numerator scales control both its local contact approximation and
the signs of its rotated components away from the contacts. Every
geometric estimate uses the same adjacent scale separation.
-/
namespace SPR.General.WideBoxes

open Set Polynomial

noncomputable section

/-- Uniform separation factor between adjacent numerator scales. -/
def scaleDecay : ℝ := 2*epsilon^2

theorem scaleDecay_pos : 0 < scaleDecay := mul_pos (by norm_num) (pow_pos epsilon_pos _)
theorem scaleDecay_lt_quarter : scaleDecay < 1/4 := by norm_num [scaleDecay, epsilon]

theorem numerator_low_ladder {n j : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hw : K.Wide) (hb : CoefficientControl K b) (hj : j ≤ n)
    {T A : ℝ} (hT : 0 < T) (hA : A ≤ 1)
    (hFirst : 2 ≤ j → numeratorScale b (j-1) ≤ A*T) :
    ∀ k < j/2, |parityLow b j 1 T (b.coeff j) k| ≤ A*scaleDecay^k := by
  apply parityLow_geometric (u := b.coeff) hT (hb.positive j hj) scaleDecay_pos.le
  · intro k hk
    exact (abs_of_pos (hb.positive _ (by omega))).le
  · intro hk
    have he := hFirst (by omega)
    unfold numeratorScale at he
    rw [show j-1-1=j-2 by omega, show j-1+1=j by omega,
      div_le_iff₀ (hb.positive _ hj)] at he
    simp only [Nat.mul_one, pow_one]
    nlinarith only [he]
  · intro k hk
    let l := j-2*(1+(k+1))
    have hl : l+3 ≤ j-1 := by dsimp [l]; omega
    have h₁ := hb.scale_step hw (j := l+1) (by omega) (by omega)
    have h₂ := hb.scale_mono hw (j := l+2) (k := j-1) (by omega) (by omega) (by omega)
    have h := h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans (hFirst (by omega)))
      scaleDecay_pos.le)
    have hs : A*T ≤ T := by simpa using mul_le_mul_of_nonneg_right hA hT.le
    have hq := h.trans (mul_le_mul_of_nonneg_left hs scaleDecay_pos.le)
    unfold numeratorScale at hq
    rw [show l+1-1=l by omega, div_le_iff₀ (hb.positive _ (by omega : l+1+1 ≤ n)),
      show l+1+1=j-2*(1+k) by dsimp [l]; omega] at hq
    exact hq

theorem numerator_high_ladder {n j : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hw : K.Wide) (hb : CoefficientControl K b) (hj : j ≤ n)
    {T A : ℝ} (hT : 0 < T) (hA : A ≤ 1)
    (hFirst : j+2 ≤ n → T ≤ A*numeratorScale b (j+1)) :
    ∀ k < (n-j)/2, |parityHigh b j 1 T (b.coeff j) k| ≤ A*scaleDecay^k := by
  apply parityHigh_geometric (u := b.coeff) hT (hb.positive j hj) scaleDecay_pos.le
  · intro k hk
    exact (abs_of_pos (hb.positive _ (by omega))).le
  · intro hk
    have he := hFirst (by omega)
    unfold numeratorScale at he
    rw [show j+1-1=j by omega, show j+1+1=j+2 by omega, ← mul_div_assoc,
      le_div_iff₀ (hb.positive _ (by omega : j+2 ≤ n))] at he
    simp only [Nat.mul_one, pow_one, mul_comm (b.coeff (j+2)) T]
    exact he
  · intro k hk
    let l := j+2*(1+k)
    have hl : l+2 ≤ n := by dsimp [l]; omega
    have h₁ := hb.scale_step hw (j := l) (by omega) (by omega)
    have h₂ := hb.scale_mono hw (j := j+1) (k := l) (by omega) (by dsimp [l]; omega)
      (by omega)
    have h₃ : T ≤ numeratorScale b (j+1) := (hFirst (by omega)).trans
      (mul_le_of_le_one_left (hb.scale_pos (by omega : j+1+1 ≤ n)).le hA)
    have h := h₃.trans (h₂.trans h₁)
    unfold numeratorScale at h
    rw [show l+1-1=l by omega, ← mul_div_assoc,
      le_div_iff₀ (hb.positive _ (by omega : l+1+1 ≤ n)),
      show l+1+1=j+2*(1+(k+1)) by dsimp [l]; omega] at h
    exact h

/-- Positive central coefficient dominates both tails at this frequency. -/
theorem numerator_block_pos {n j : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hw : K.Wide) (hb : CoefficientControl K b) (hj : j ≤ n) {T A B : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hsmall : A+B < 1-scaleDecay)
    (hL : 2 ≤ j → numeratorScale b (j-1) ≤ A*T)
    (hH : j+2 ≤ n → T ≤ B*numeratorScale b (j+1)) :
    0 < parityBlock n b j T := by
  have hq1 : scaleDecay < 1 := scaleDecay_lt_quarter.trans (by norm_num)
  have hA' : A ≤ 1 := by linarith [scaleDecay_pos]
  have hB' : B ≤ 1 := by linarith [scaleDecay_pos]
  have hL' := numerator_low_ladder hw hb hj hT hA' hL
  have hH' := numerator_high_ladder hw hb hj hT hB' hH
  have he := scaled_parityBlock n b j T (b.coeff j) 1
  have hLo := finite_tail_bound hA scaleDecay_pos.le hq1 (j/2)
    (parityLow b j 1 T (b.coeff j)) hL'
  have hHi := finite_tail_bound hB scaleDecay_pos.le hq1 ((n-j)/2)
    (parityHigh b j 1 T (b.coeff j)) hH'
  simp only [mul_one, div_self (hb.positive _ hj).ne', powerTail, one_zpow] at he
  have hsmall' : A/(1-scaleDecay) + B/(1-scaleDecay) < 1 := by
    rw [← add_div, div_lt_iff₀ (sub_pos.mpr hq1), one_mul]
    exact hsmall
  have hpos : 0 < parityBlock n b j T / b.coeff j := by
    rw [he]
    linarith [(abs_le.mp hLo).1, (abs_le.mp hHi).1]
  exact (div_pos_iff_of_pos_right (hb.positive _ hj)).mp hpos

/-- The normalized numerator block is close to its central coefficient
on a contact window, in both value and derivative. -/
theorem numerator_block_jet {n j : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hw : K.Wide) (hb : CoefficientControl K b) (hj : j ≤ n) {T : ℝ} (hT : 0 < T)
    (hL : 2 ≤ j → numeratorScale b (j-1) ≤ 2*epsilon*T)
    (hH : j+2 ≤ n → T ≤ 2*epsilon*numeratorScale b (j+1))
    {v : ℝ} (hv : v ∈ Icc (1/2 : ℝ) 2) :
    |parityBlock n b j (T*v)/b.coeff j-1| ≤ 32*epsilon ∧
      ∃ d, HasDerivAt (fun x ↦ parityBlock n b j (T*x)/b.coeff j) d v ∧
        |d| ≤ 32*epsilon := by
  let L := parityLow b j 1 T (b.coeff j)
  let H := parityHigh b j 1 T (b.coeff j)
  have vp : 0 < v := (by norm_num : (0 : ℝ) < 1/2).trans_le hv.1
  have hL' := numerator_low_ladder hw hb hj hT (by norm_num [epsilon]) hL
  have hH' := numerator_high_ladder hw hb hj hT (by norm_num [epsilon]) hH
  have hq : 4*scaleDecay < 1 := by linarith [scaleDecay_lt_quarter]
  have hA : 0 ≤ 2*epsilon := by norm_num [epsilon]
  have hLb := powerTail_bounds (c := L) le_rfl (Or.inr rfl) hA scaleDecay_pos.le hq hL' hv
  have hHb := powerTail_bounds (c := H) le_rfl (Or.inl rfl) hA scaleDecay_pos.le hq hH' hv
  have hLv := hLb.1.trans (show 2^1*(2*epsilon)/(1-2*scaleDecay) ≤ 16*epsilon by
    norm_num [scaleDecay, epsilon])
  have hHv := hHb.1.trans (show 2^1*(2*epsilon)/(1-2*scaleDecay) ≤ 16*epsilon by
    norm_num [scaleDecay, epsilon])
  have hLd := hLb.2.trans
    (show ((1 : ℕ) : ℝ)*2^(1+1)*(2*epsilon)/(1-4*scaleDecay) ≤ 16*epsilon by norm_num [scaleDecay, epsilon])
  have hHd := hHb.2.trans
    (show ((1 : ℕ) : ℝ)*2^(1+1)*(2*epsilon)/(1-4*scaleDecay) ≤ 16*epsilon by norm_num [scaleDecay, epsilon])
  have he (x : ℝ) : parityBlock n b j (T*x)/b.coeff j =
      1 + powerTail L (j/2) 1 (-1) x + powerTail H ((n-j)/2) 1 1 x := by
    rw [scaled_parityBlock, div_self (hb.positive _ hj).ne']
  refine ⟨?_, powerTailDeriv L (j/2) 1 (-1) v +
    powerTailDeriv H ((n-j)/2) 1 1 v, ?_, ?_⟩
  · rw [he, show 1 + powerTail L (j/2) 1 (-1) v + powerTail H ((n-j)/2) 1 1 v - 1 =
       powerTail L (j/2) 1 (-1) v + powerTail H ((n-j)/2) 1 1 v by ring]
    exact (abs_add_le _ _).trans ((add_le_add hLv hHv).trans_eq (by ring))
  · have hd := (((hasDerivAt_const v (1 : ℝ)).add
      (hasDerivAt_powerTail L (j/2) 1 (-1) vp)).add
      (hasDerivAt_powerTail H ((n-j)/2) 1 1 vp))
    rw [zero_add] at hd
    convert hd using 1
    ext x
    exact he x
  · exact (abs_add_le _ _).trans ((add_le_add hLd hHd).trans_eq (by ring))

end
end SPR.General.WideBoxes
