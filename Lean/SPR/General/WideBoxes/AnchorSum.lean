import SPR.General.WideBoxes.BandTails

/-!
# Geometric absorption by a positive anchor

The same bound pays the tails of the pairing at the two ends and the
tails of its second derivative in the interior. The derivative weights
are at most quadratic in the offset, independently of the order.
-/
namespace SPR.General.WideBoxes

open Polynomial

noncomputable section

theorem secondWeight_bound (k : ℕ) :
    |((k : ℝ)+1)*((k : ℝ)+2)| ≤ 2*4^k := by
  have h₁ : (k : ℝ)+1 ≤ 2^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith only [ih, show (0 : ℝ) ≤ k by positivity]
  have h₂ : (k : ℝ)+2 ≤ 2*2^k := by
    nlinarith only [h₁, show (0 : ℝ) ≤ k by positivity]
  rw [abs_of_nonneg (by positivity), show (4 : ℝ) = 2*2 by norm_num, mul_pow]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

/-- A positive anchor pays every subsequent term, including second
derivative weights. Half of the weighted anchor unit remains. -/
theorem sum_ge_half_anchor {m : ℕ} (hm : 0 < m) {f w : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hmain : (1-4*epsilon)*A ≤ f 0) (hw0 : 1 ≤ w 0)
    (hw : ∀ k, |w k| ≤ 2*4^k) (hf : ∀ k < m, |f k| ≤ 4*A*bandDecay^k) :
    w 0 * A / 2 ≤ ∑ k ∈ Finset.range m, w k*f k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Finset.sum_range_succ']
  have hgeo := finite_tail_bound (s := 32*A*bandDecay) (q := 4*bandDecay)
    (mul_nonneg (mul_nonneg (by norm_num) hA) bandDecay_pos.le)
    (mul_nonneg (by norm_num) bandDecay_pos.le)
    (by norm_num [bandDecay, epsilon]) d (fun j ↦ w (j+1)*f (j+1)) (by
    intro j hj
    rw [abs_mul]
    calc
      _ ≤ 2*4^(j+1)*(4*A*bandDecay^(j+1)) :=
        mul_le_mul (hw _) (hf _ (by omega)) (abs_nonneg _) (by positivity)
      _ = 32*A*bandDecay*(4*bandDecay)^j := by
        rw [pow_succ (4 : ℝ), pow_succ bandDecay, mul_pow]
        ring)
  have hsmall := show 32*A*bandDecay/(1-4*bandDecay) ≤ A/4 by
    calc
      _ = (32*bandDecay/(1-4*bandDecay))*A := by ring
      _ ≤ (1/4 : ℝ)*A :=
        mul_le_mul_of_nonneg_right (by norm_num [bandDecay, epsilon]) hA
      _ = _ := by ring
  have hTail := (abs_le.mp (hgeo.trans hsmall)).1
  have hMain := mul_le_mul_of_nonneg_left hmain (zero_le_one.trans hw0)
  have hUnit := mul_le_mul_of_nonneg_right hw0 hA
  have hcoeff : 0 ≤ (1/4 : ℝ)-4*epsilon := by norm_num [epsilon]
  nlinarith only [hTail, hMain, hUnit, mul_nonneg hcoeff
    (mul_nonneg (zero_le_one.trans hw0) hA)]

/-- Upper-side envelopes after weighting by frequency and normalizing at
the anchor. -/
theorem envelope_weight_high {n i : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (hb : CoefficientControl K b)
    {t : ℝ} (ht : 0 < t) (hband : Band n b i t) {k : ℕ} (hk : i+2+k ≤ n) :
    envelope K b (i+2+k)*t^k ≤ envelope K b (i+2)*bandDecay^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs' := envelope_step_high hs hw hb (j := i+2+k) (by omega) (by omega) ht hband
    calc
      _ = (t*envelope K b (i+2+k+1))*t^k := by rw [pow_succ]; ring
      _ ≤ (bandDecay*envelope K b (i+2+k))*t^k :=
        mul_le_mul_of_nonneg_right hs' (pow_nonneg ht.le _)
      _ = bandDecay*(envelope K b (i+2+k)*t^k) := by ring
      _ ≤ bandDecay*(envelope K b (i+2)*bandDecay^k) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) bandDecay_pos.le
      _ = _ := by rw [pow_succ]; ring

/-- Lower-side envelopes after weighting by inverse frequency and
normalizing at the anchor. -/
theorem envelope_weight_low {n i : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (hb : CoefficientControl K b) (hi : i < n)
    {t : ℝ} (ht : 0 < t) (hband : Band n b i t) {k : ℕ} (hk : k ≤ i-1) :
    envelope K b (i-1-k)*(t⁻¹)^k ≤ envelope K b (i-1)*bandDecay^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j := i-1-k
    have hs' := envelope_step_low hs hw hb hi (j := j) (by dsimp [j]; omega)
      (by dsimp [j]; omega) ht hband
    have hs'' : envelope K b (j-1)*t⁻¹ ≤ bandDecay*envelope K b j := by
      rw [← div_eq_mul_inv, div_le_iff₀ ht]
      nlinarith only [hs']
    rw [show i-1-(k+1)=j-1 by dsimp [j]; omega, pow_succ]
    calc
      _ = (envelope K b (j-1)*t⁻¹)*(t⁻¹)^k := by ring
      _ ≤ (bandDecay*envelope K b j)*(t⁻¹)^k :=
        mul_le_mul_of_nonneg_right hs'' (pow_nonneg (inv_nonneg.mpr ht.le) _)
      _ = bandDecay*(envelope K b j*(t⁻¹)^k) := by ring
      _ ≤ bandDecay*(envelope K b (i-1)*bandDecay^k) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) bandDecay_pos.le
      _ = _ := by rw [pow_succ]; ring

/-- An upper corner anchor supplies the paid lower bound, with either
constant or second derivative weights. -/
theorem paid_high {n i : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (hb : CoefficientControl K b) (hi : i+2 ≤ n)
    {t : ℝ} (ht : 0 < t) (hband : Band n b i t) {w : ℕ → ℝ} (hw₀ : 1 ≤ w 0)
    (hweight : ∀ k, |w k| ≤ 2*4^k) :
    w 0*envelope K b (i+2)/2 ≤
      ∑ k ∈ Finset.range (n-(i+2)+1), w k*(pairingCoeff (K.corner i) b (i+2+k)*t^k) := by
  have ha := K.corner_contains i
  refine sum_ge_half_anchor (by omega) (mul_nonneg (hb.positive _ hi).le (K.hi_pos _).le)
    ?_ hw₀ hweight ?_
  · simp only [Nat.add_zero, pow_zero, mul_one]
    by_cases he : i+2 = n
    · have htop := pairingCoeff_at_top ha.1.le hb.degree.le
      have hc : pairingCoeff (K.corner i) b (i+2) =
          b.coeff (i+2)*(K.corner i).coeff (i+2) := by
        simpa only [he] using htop
      rw [hc, K.corner_anchor_high hi]
      exact mul_le_of_le_one_left (mul_nonneg (hb.positive _ hi).le (K.hi_pos _).le)
        (by norm_num [epsilon])
    · exact pairingCoeff_upper_anchor hs hw ha hb (by omega) (by omega) (K.corner_anchor_high hi)
  · intro k hk
    have hk' : i+2+k ≤ n := by omega
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le _)]
    have h := mul_le_mul_of_nonneg_right (pairingCoeff_envelope hs hw ha hb hk')
      (pow_nonneg ht.le k)
    have he := mul_le_mul_of_nonneg_left (envelope_weight_high hs hw hb ht hband hk')
      (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith only [h, he]

/-- The symmetric lower corner anchor and its paid inverse-power sum. -/
theorem paid_low {n i : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (hb : CoefficientControl K b) (hi : i < n) (hi₀ : 1 ≤ i)
    {t : ℝ} (ht : 0 < t) (hband : Band n b i t) {w : ℕ → ℝ} (hw₀ : 1 ≤ w 0)
    (hweight : ∀ k, |w k| ≤ 2*4^k) :
    w 0*envelope K b (i-1)/2 ≤
      ∑ k ∈ Finset.range i, w k*(pairingCoeff (K.corner i) b (i-1-k)*(t⁻¹)^k) := by
  have ha := K.corner_contains i
  refine sum_ge_half_anchor (by omega) (mul_nonneg (hb.positive _ (by omega)).le (K.hi_pos _).le)
    ?_ hw₀ hweight ?_
  · simp only [Nat.sub_zero, pow_zero, mul_one]
    by_cases he : i-1 = 0
    · have hc : pairingCoeff (K.corner i) b (i-1) =
          b.coeff (i-1)*(K.corner i).coeff (i-1) := by
        simpa only [he] using pairingCoeff_at_zero (K.corner i) b
      rw [hc, K.corner_anchor_low hi₀ (by omega)]
      exact mul_le_of_le_one_left (mul_nonneg (hb.positive _ (by omega)).le (K.hi_pos _).le)
        (by norm_num [epsilon])
    · exact pairingCoeff_upper_anchor hs hw ha hb (by omega) (by omega)
        (K.corner_anchor_low hi₀ (by omega))
  · intro k hk
    have hk' : k ≤ i-1 := by omega
    have hp := inv_nonneg.mpr ht.le
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp _)]
    have h := mul_le_mul_of_nonneg_right
      (pairingCoeff_envelope hs hw ha hb (j := i-1-k) (by omega)) (pow_nonneg hp k)
    have he := mul_le_mul_of_nonneg_left (envelope_weight_low hs hw hb hi ht hband hk')
      (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith only [h, he]

end
end SPR.General.WideBoxes
