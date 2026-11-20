import SPR.General.WideBoxes.SourceTails
import SPR.General.WideBoxes.LadderBounds
import SPR.General.WideBoxes.ContactEstimate
import SPR.General.WideBoxes.ContactPhase

/-!
# Exact contacts of the stable source corners

Both normalized source blocks are controlled in value and derivative.
The even block has an exact downward crossing. Hurwitz stability of
the actual corner supplies the strict sign of the other block.
-/
namespace SPR.General.WideBoxes

open Polynomial Set

noncomputable section

/-- The normalized real source block at interface `i`. -/
def RawBox.sourceEven {n : ℕ} (K : RawBox n) (i : ℕ) (v : ℝ) : ℝ :=
  parityBlock n (K.corner i) i (K.contactScale i * v) / K.lo i

/-- The normalized imaginary source block with the frequency factored out. -/
def RawBox.sourceOdd {n : ℕ} (K : RawBox n) (i : ℕ) (v : ℝ) : ℝ :=
  parityBlock n (K.corner i) (i+1) (K.contactScale i * v) / K.lo (i+1)

theorem RawBox.corner_abs_le {n : ℕ} (K : RawBox n) (i : ℕ) {j : ℕ}
    (hj : j ≤ n) : |(K.corner i).coeff j| ≤ K.hi j := by
  have he := K.corner_contains i
  have hp := K.coeff_pos he ⟨j, by omega⟩
  rw [abs_of_pos hp, RawBox.hi, dif_pos hj]
  exact (he.2 ⟨j, by omega⟩).2

private theorem sourceLow_bound {n i j h m : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) (hi : i+2 ≤ n) (C : ℝ) (hC : 0 < C)
    (hj : j ≤ n) (hm : m ≤ j/2+1-h)
    (hFirst : 0 < m → K.hi (j-2*h) ≤ epsilon^2*(C*K.contactScale i^h))
    (hBelow : m > 1 → 2 ≤ i ∧ j-2*(h+1) ≤ i-2) :
    ∀ k < m, |parityLow (K.corner i) j h (K.contactScale i) C k| ≤
      epsilon^2*(epsilon^2)^k := by
  apply parityLow_geometric (u := K.hi) (K.contactScale_pos _) hC (sq_nonneg _)
  · intro k hk
    exact K.corner_abs_le i (by omega)
  · exact hFirst
  · intro k hk
    obtain ⟨hL, hidx⟩ := hBelow (by omega)
    have hscale := K.contactScale_lower hs hw hL hi
    have hmon := K.upperScale_mono hs hw
      (show j-2*(h+(k+1)) ≤ i-2 by omega) (by omega : i-2+2 ≤ n)
    have hsmall : K.upperScale (j-2*(h+(k+1))) ≤ epsilon^2*K.contactScale i :=
      hmon.trans (hscale.trans (mul_le_mul_of_nonneg_right
        (by norm_num [epsilon]) (K.contactScale_pos _).le))
    unfold RawBox.upperScale at hsmall
    rw [show j-2*(h+(k+1))+2=j-2*(h+k) by omega, div_le_iff₀ (K.hi_pos _)] at hsmall
    exact hsmall

private theorem sourceHigh_bound {n i j h m : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) (hi : 1 ≤ i) (C : ℝ) (hC : 0 < C)
    (hj : j ≤ n) (hm : m ≤ (n-j)/2+1-h)
    (hFirst : 0 < m → K.hi (j+2*h)*K.contactScale i^h ≤ epsilon^2*C)
    (hAbove : m > 1 → i+1 ≤ j+2*h) :
    ∀ k < m, |parityHigh (K.corner i) j h (K.contactScale i) C k| ≤
      epsilon^2*(epsilon^2)^k := by
  apply parityHigh_geometric (u := K.hi) (K.contactScale_pos _) hC (sq_nonneg _)
  · intro k hk
    exact K.corner_abs_le i (by omega)
  · exact hFirst
  · intro k hk
    have hIdx := hAbove (by omega)
    have hscale := K.contactScale_upper hs hw hi (by omega : i+3 ≤ n)
    have hmon := K.upperScale_mono hs hw (show i+1 ≤ j+2*(h+k) by omega)
      (by omega : j+2*(h+k)+2 ≤ n)
    have hsmall : K.contactScale i ≤ epsilon^2*K.upperScale (j+2*(h+k)) := by
      refine hscale.trans ?_
      exact (mul_le_mul_of_nonneg_right (by norm_num [epsilon])
        (K.upperScale_pos (i+1)).le).trans (mul_le_mul_of_nonneg_left hmon (sq_nonneg _))
    unfold RawBox.upperScale at hsmall
    rw [← mul_div_assoc, le_div_iff₀ (K.hi_pos _),
      show j+2*(h+k)+2=j+2*(h+(k+1)) by omega] at hsmall
    exact hsmall

private theorem source_tail_estimate {c : ℕ → ℝ} {m h : ℕ} (h₁ : 1 ≤ h) (h₂ : h ≤ 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (hc : ∀ k < m, |c k| ≤ epsilon^2*(epsilon^2)^k)
    {v : ℝ} (hv : v ∈ Icc (1/2 : ℝ) 2) :
    |powerTail c m h s v| ≤ 32*epsilon^2 ∧
      |powerTailDeriv c m h s v| ≤ 32*epsilon^2 := by
  have he := powerTail_bounds h₁ hs (sq_nonneg epsilon) (sq_nonneg epsilon)
    (by norm_num [epsilon]) hc hv
  interval_cases h <;> exact ⟨he.1.trans (by norm_num [epsilon]),
    he.2.trans (by norm_num [epsilon])⟩

/-- Source real block and its derivative approximate the two retained terms. -/
theorem RawBox.sourceEven_jet {n i : ℕ} (K : RawBox n) (hs : K.Stable) (hw : K.Wide)
    (hi : 1 ≤ i) (hn : i+2 ≤ n) {v : ℝ} (hv : v ∈ Icc (1/2 : ℝ) 2) :
    |K.sourceEven i v - (1-v)| ≤ 64*epsilon^2 ∧
    ∃ d, HasDerivAt (K.sourceEven i) d v ∧ |d+1| ≤ 64*epsilon^2 := by
  let T := K.contactScale i
  let C := K.lo i
  let L := parityLow (K.corner i) i 1 T C
  let H := parityHigh (K.corner i) i 2 T C
  let m := (n-i)/2-1
  have hp : 0 < v := (by norm_num : (0 : ℝ) < 1/2).trans_le hv.1
  have hEq (x : ℝ) : K.sourceEven i x =
      (1-x) + powerTail L (i/2) 1 (-1) x + powerTail H m 2 1 x := by
    unfold RawBox.sourceEven
    rw [scaled_parityBlock, show (n-i)/2 = m+1 by dsimp [m]; omega]
    change (K.corner i).coeff i / C + powerTail L (i/2) 1 (-1) x +
      powerTail (parityHigh (K.corner i) i 1 T C) (m+1) 1 1 x = _
    rw [powerTail_high_succ, K.corner_center (by omega : i ≤ n)]
    have ha : parityHigh (K.corner i) i 1 T C 0 = -1 := by
      simp only [parityHigh, add_zero, pow_one, Nat.mul_one, K.corner_anchor_high hn]
      dsimp [T, C, RawBox.contactScale]
      field_simp [(K.hi_pos (i+2)).ne', (K.lo_pos i).ne']
    rw [ha, div_self (K.lo_pos i).ne', pow_one]
    ring
  have hL := sourceLow_bound (i := i) (j := i) (h := 1) (m := i/2)
    K hs hw hn C (K.lo_pos i) (by omega) (by omega)
    (fun hh ↦ by simpa using K.contactScale_real_low hs hw (by omega) hn)
    (fun hh ↦ ⟨by omega, by omega⟩)
  have hH := sourceHigh_bound (i := i) (j := i) (h := 2) (m := m)
    K hs hw hi C (K.lo_pos i) (by omega) (by dsimp [m]; omega)
    (fun hh ↦ by
      have hn' : i+4 ≤ n := by dsimp [m] at hh; omega
      simpa using K.contactScale_real_high hs hw hi hn')
    (fun _ ↦ by omega)
  obtain ⟨hLv, hLd⟩ := source_tail_estimate (c := L) (h := 1) (by omega) (by omega) (Or.inr rfl) hL hv
  obtain ⟨hHv, hHd⟩ := source_tail_estimate (c := H) (h := 2) (by omega) (by omega) (Or.inl rfl) hH hv
  rw [hEq]
  refine ⟨?_, -1 + powerTailDeriv L (i/2) 1 (-1) v + powerTailDeriv H m 2 1 v, ?_, ?_⟩
  · rw [show (1-v) + powerTail L (i/2) 1 (-1) v + powerTail H m 2 1 v - (1-v) =
      powerTail L (i/2) 1 (-1) v + powerTail H m 2 1 v by ring]
    exact (abs_add_le _ _).trans ((add_le_add hLv hHv).trans_eq (by ring))
  · have h := (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).add
      (hasDerivAt_powerTail L (i/2) 1 (-1) hp)).add
      (hasDerivAt_powerTail H m 2 1 hp)
    convert h using 1
    · ext x
      exact hEq x
    · simp
  · rw [show -1 + powerTailDeriv L (i/2) 1 (-1) v + powerTailDeriv H m 2 1 v + 1 =
      powerTailDeriv L (i/2) 1 (-1) v + powerTailDeriv H m 2 1 v by ring]
    exact (abs_add_le _ _).trans ((add_le_add hLd hHd).trans_eq (by ring))


/-- Source imaginary block and its derivative approximate the retained
constant and inverse terms. -/
theorem RawBox.sourceOdd_jet {n i : ℕ} (K : RawBox n) (hs : K.Stable) (hw : K.Wide)
    (hi : 1 ≤ i) (hn : i+2 ≤ n) {v : ℝ} (hv : v ∈ Icc (1/2 : ℝ) 2) :
    |K.sourceOdd i v - (1-1/(K.interfaceRatio i*v))| ≤ 64*epsilon^2 ∧
      ∃ d, HasDerivAt (K.sourceOdd i) d v ∧
        |d - 1/(K.interfaceRatio i*v^2)| ≤ 64*epsilon^2 := by
  let T := K.contactScale i
  let C := K.lo (i+1)
  let D := K.interfaceRatio i
  let j := i+1
  let L := parityLow (K.corner i) j 2 T C
  let H := parityHigh (K.corner i) j 1 T C
  let m := j/2-1
  have vp : 0 < v := (by norm_num : (0 : ℝ) < 1/2).trans_le hv.1
  have hEq (x : ℝ) : K.sourceOdd i x =
      (1-1/(D*x)) + powerTail L m 2 (-1) x + powerTail H ((n-j)/2) 1 1 x := by
    unfold RawBox.sourceOdd
    rw [scaled_parityBlock, show (i+1)/2 = m+1 by dsimp [m, j]; omega]
    change (K.corner i).coeff (i+1) / C +
      powerTail (parityLow (K.corner i) j 1 T C) (m+1) 1 (-1) x +
        powerTail H ((n-j)/2) 1 1 x = _
    rw [powerTail_low_succ, K.corner_center_next (by omega : i+1 ≤ n)]
    have ha : parityLow (K.corner i) j 1 T C 0 = -(1/D) := by
      simp only [parityLow, add_zero, pow_one, Nat.mul_one,
        show j-2=i-1 by dsimp [j]; omega, K.corner_anchor_low hi (by omega),
        Nat.cast_one, zpow_neg_one, neg_one_mul, neg_mul, neg_div]
      rw [one_mul, ← div_eq_mul_inv, div_div, mul_comm T C]
      exact congrArg Neg.neg (K.contactScale_odd_anchor i)
    rw [ha, div_self (K.lo_pos (i+1)).ne']
    simp only [Nat.cast_one, zpow_neg_one, one_div, mul_inv_rev]
    ring
  have hL := sourceLow_bound (i := i) (j := j) (h := 2) (m := m)
    K hs hw hn C (K.lo_pos _) (by dsimp [j]; omega) (by dsimp [m]; omega)
    (fun hh ↦ by
      have hh' : 3 ≤ i := by dsimp [m, j] at hh; omega
      simpa only [show j-2*2=i-3 by dsimp [j]; omega] using
        K.contactScale_odd_low hs hw hh' hn)
    (fun hh ↦ by dsimp [m, j] at hh ⊢; omega)
  have hH := sourceHigh_bound (i := i) (j := j) (h := 1) (m := (n-j)/2)
    K hs hw hi C (K.lo_pos _) (by dsimp [j]; omega) (by omega)
    (fun hh ↦ by
      have hn' : i+3 ≤ n := by dsimp [j] at hh; omega
      simpa [j] using K.contactScale_odd_high hs hw hi hn')
    (fun _ ↦ by dsimp [j]; omega)
  obtain ⟨hLv, hLd⟩ := source_tail_estimate (c := L) (h := 2) (by omega) (by omega) (Or.inr rfl) hL hv
  obtain ⟨hHv, hHd⟩ := source_tail_estimate (c := H) (h := 1) (by omega) (by omega) (Or.inl rfl) hH hv
  have dM : HasDerivAt (fun x : ℝ ↦ 1-1/(D*x)) (1/(D*v^2)) v := by
    have h := (hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_inv vp.ne').const_mul (1/D))
    convert h using 1
    · ext x
      simp only [Pi.sub_apply, Pi.mul_apply, one_div, mul_inv_rev]
      ring
    · rw [one_div, mul_inv_rev]
      ring
  rw [hEq]
  refine ⟨?_, 1/(D*v^2) + powerTailDeriv L m 2 (-1) v +
    powerTailDeriv H ((n-j)/2) 1 1 v, ?_, ?_⟩
  · rw [show (1-1/(D*v)) + powerTail L m 2 (-1) v + powerTail H ((n-j)/2) 1 1 v -
      (1-1/(D*v)) = powerTail L m 2 (-1) v + powerTail H ((n-j)/2) 1 1 v by ring]
    exact (abs_add_le _ _).trans ((add_le_add hLv hHv).trans_eq (by ring))
  · have h := (dM.add (hasDerivAt_powerTail L m 2 (-1) vp)).add
      (hasDerivAt_powerTail H ((n-j)/2) 1 1 vp)
    convert h using 1
    ext x
    exact hEq x
  · rw [show 1/(D*v^2) + powerTailDeriv L m 2 (-1) v +
      powerTailDeriv H ((n-j)/2) 1 1 v - 1/(D*v^2) =
        powerTailDeriv L m 2 (-1) v + powerTailDeriv H ((n-j)/2) 1 1 v by ring]
    exact (abs_add_le _ _).trans ((add_le_add hLd hHd).trans_eq (by ring))

/-- Every interior source corner has an exact real contact in the
central scale window, with strictly positive odd block. -/
theorem RawBox.exists_source_contact {n i : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) (hi : 1 ≤ i) (hn : i+2 ≤ n) :
    ∃ v ∈ Ioo (3/4 : ℝ) (5/4), K.sourceEven i v = 0 ∧ 0 < K.sourceOdd i v := by
  have hset : Icc (3/4 : ℝ) (5/4) ⊆ Icc (1/2 : ℝ) 2 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hcont : ContinuousOn (K.sourceEven i) (Icc (3/4 : ℝ) (5/4)) := by
    intro x hx
    obtain ⟨d, hd, _⟩ := (K.sourceEven_jet hs hw hi hn (hset hx)).2
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨v, hv, hzero⟩ := exists_real_contact (K.sourceEven i) hcont
    (fun x hx ↦ (K.sourceEven_jet hs hw hi hn (hset hx)).1)
  let T := K.contactScale i
  let w := Real.sqrt (T*v)
  have vp : 0 < v := (by norm_num : (0 : ℝ) < 3/4).trans hv.1
  have hT : 0 < T := K.contactScale_pos i
  have hw' : 0 < w := Real.sqrt_pos_of_pos (mul_pos hT vp)
  have ht : w^2 = T*v := Real.sq_sqrt (mul_pos hT vp).le
  have hvw : w^2/T = v := by rw [ht, mul_comm, mul_div_cancel_right₀ _ hT.ne']
  let a := K.corner i
  have ha := K.corner_contains i
  have he (x : ℝ) (hx : x ≠ 0) :
      (rotatedValue a i x).re = K.lo i * K.sourceEven i (x^2/T) := by
    rw [rotated_real_parityBlock a ha.1.le (by omega : i ≤ n) hx]
    unfold RawBox.sourceEven
    rw [show K.contactScale i * (x^2/T) = x^2 by
      change T * (x^2/T) = x^2
      field_simp [hT.ne']]
    field_simp [(K.lo_pos i).ne']
    <;> rfl
  have hrzero : (rotatedValue a i w).re = 0 := by
    rw [he w hw'.ne', hvw, hzero, mul_zero]
  obtain ⟨d, hd, hde⟩ := (K.sourceEven_jet hs hw hi hn
    (hset (Ioo_subset_Icc_self hv))).2
  have hdn : d < 0 := by
    have h := (abs_le.mp hde).2
    norm_num [epsilon] at h
    linarith
  have hin : HasDerivAt (fun x : ℝ ↦ x^2/T) (2*w/T) w := by
    simpa using ((hasDerivAt_id w).pow 2).div_const T
  have hd' : HasDerivAt (K.sourceEven i) d (w^2/T) := hvw.symm ▸ hd
  have hscaled := (hd'.comp w hin).const_mul (K.lo i)
  have hsc' : HasDerivAt (fun x : ℝ ↦ K.lo i*K.sourceEven i (x^2/T))
      (K.lo i*(d*(2*w/T))) w := by
    simpa only [hvw, Function.comp_apply] using hscaled
  have hder : HasDerivAt (fun x ↦ (rotatedValue a i x).re)
      (K.lo i*(d*(2*w/T))) w := hsc'.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds hw'.ne'] with x hx using he x hx)
  have hni : 1 ≤ a.natDegree := ha.1 ▸ (by omega : 1 ≤ n)
  have hIm := rotated_contact_im_pos (hs a ha) hni i hw'.ne' hrzero hder
    (mul_neg_of_pos_of_neg (K.lo_pos i) (mul_neg_of_neg_of_pos hdn
      (div_pos (mul_pos (by norm_num) hw') hT)))
  rw [rotated_imaginary_parityBlock a ha.1.le (by omega : i+1 ≤ n) hw'.ne', ht] at hIm
  exact ⟨v, hv, hzero, div_pos (pos_of_mul_pos_right hIm hw'.le) (K.lo_pos _)⟩

end
end SPR.General.WideBoxes
