import SPR.General.WideBoxes.BandPositivity
import SPR.General.WideBoxes.SimultaneousContacts

/-!
# Uniform synthesis at the closed endpoint ratio one hundred thousandth

The same exact-degree numerator works at every finite real frequency
and against every member of the actual ordinary box.
-/
namespace SPR.General.WideBoxes

open Polynomial

/-- A70 at every positive order, with independent variable positive
leading and constant intervals. -/
theorem uniformSynthesis : UniformSynthesis := by
  intro n hn K hs hw
  by_cases hn' : n ≤ 2
  · exact synthesize_low_orders hn hn' K hs
  have hn₃ : 3 ≤ n := by omega
  obtain ⟨v, z, hz, hstationary⟩ := K.exists_stationary_candidate hs hw
  let b := K.candidate z
  have hb := K.candidate_control hs hn₃ hz
  refine ⟨b, hb.degree, ?_⟩
  intro a ha
  have hratio (w : ℝ) : ratioRe a b w =
      Segment.pairing a b w / Complex.normSq (Segment.value a (axis w)) :=
    Segment.real_ratio a b w
  have hden (w : ℝ) : 0 < Complex.normSq (Segment.value a (axis w)) :=
    Complex.normSq_pos.mpr (Segment.value_ne_zero (hs a ha) (by simp [axis]))
  have positive_ratio (w : ℝ) (hw' : 0 < w) : 0 < ratioRe a b w := by
    obtain ⟨i, hi, hband, hreal, himag⟩ := exists_compatible_band hn hw hb hw'
    have ht : 0 < w^2 := pow_pos hw' _
    have hcorner := K.corner_contains i
    have hpos (j : ℕ) (hj : 0 < laurent n j (pairingCoeff (K.corner i) b) (w^2)) :
        0 < Segment.pairing (K.corner i) b w := by
      rw [laurent_pairing hcorner.1.le hb.degree.le j hw'.ne'] at hj
      exact (div_pos_iff_of_pos_right (pow_pos ht _)).mp hj
    have hp : 0 < Segment.pairing (K.corner i) b w := by
      by_cases h₀ : i = 0
      · subst i
        exact hpos 0 (first_band_pos hn₃ hs hw hz ht hband)
      by_cases h₁ : i = n-1
      · subst i
        exact hpos n (last_band_pos hn₃ hs hw hz ht hband)
      let j : Fin (n-2) := ⟨i-1, by omega⟩
      have hj : (j : ℕ)+1=i := by dsimp [j]; omega
      obtain ⟨hv, hA, hB, hzero⟩ := hstationary j
      rw [hj] at hA hB hzero
      exact hpos i (interior_band_pos hs hw hz (by omega) (by omega) hv hA hB hzero hband)
    rw [hratio]
    exact div_pos (hp.trans_le (K.corner_minimizes ha hw' hreal himag)) (hden w)
  intro w
  rcases lt_trichotomy w 0 with hw' | rfl | hw'
  · rw [← ratioRe_neg]
    exact positive_ratio (-w) (neg_pos.mpr hw')
  · rw [hratio]
    apply div_pos _ (hden 0)
    rw [pairing_sum ha.1.le hb.degree.le,
      show n+1 = n+1 from rfl, Finset.sum_range_succ']
    simp only [zero_add, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
      pow_zero, mul_one, zero_add, pairingCoeff_at_zero]
    exact mul_pos (hb.positive 0 (by omega)) (K.coeff_pos ha ⟨0, by omega⟩)
  · exact positive_ratio w hw'

end SPR.General.WideBoxes
