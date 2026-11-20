import SPR.N10.Counterexample
import SPR.General.Moments

/-!
# The low-end seed for G13

The same twelve-row dependence has a strictly negative reciprocal moment.
The new third test supplies its negative margin.
-/
namespace SPR.N10
open General Polynomial Matrix Complex

noncomputable section

private def extra (i : Fin 12) : ℚ :=
  -oddAxis (source i) (test i).squaredFrequency / rowDivisor i

set_option maxRecDepth 8192 in
private theorem extra_le_one (i : Fin 12) : extra i ≤ 1 := by
  revert i
  decide +kernel

set_option maxRecDepth 8192 in
private theorem extra_third : extra 2 < -(10 ^ 11 : ℚ) := by
  decide +kernel

private theorem moment_row (i : Fin 12) (j : Fin 11) :
    moment (denominator i) (frequency i) j =
      (rowDivisor i : ℝ) * (testMatrix i j / (unit j : ℝ)) := by
  have hj : (X ^ (j : ℕ) : ℝ[X]).natDegree ≤ 10 := by
    rw [natDegree_X_pow]
    omega
  have h := pairing_eq_row (X ^ (j : ℕ)) hj i
  change moment (denominator i) (frequency i) j = _ at ⊢
  have hp : Segment.pairing (denominator i) (X ^ (j : ℕ)) (frequency i) =
      moment (denominator i) (frequency i) j := by
    simp [Segment.pairing, Segment.value, moment, axis, momentValue]
  rw [hp] at h
  have hv : (fun k : Fin 11 ↦ (X ^ (j : ℕ) : ℝ[X]).coeff k / (unit k : ℝ)) =
      Pi.single j (1 / (unit j : ℝ)) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · have hkj : (k : ℕ) ≠ j := fun h ↦ hk (Fin.ext h)
      simp [coeff_X_pow, hkj, Pi.single_eq_of_ne hk]
  rw [hv, mulVec_single] at h
  simpa [div_eq_mul_inv, mul_comm] using h

private theorem lower_row (i : Fin 12) :
    lowerMoment (denominator i) (frequency i) / (rowDivisor i : ℝ) = (extra i : ℝ) := by
  let w := frequency i
  have hw : w ≠ 0 := (frequency_pos i).ne'
  rw [lowerMoment]
  change (((I * (w : ℂ))⁻¹ * star (Segment.value (denominator i) (I * (w : ℂ)))).re /
    (rowDivisor i : ℝ)) = _
  rw [source_value]
  have h : (((I * (w : ℂ))⁻¹ *
    star ((evenAxis (source i) (test i).squaredFrequency : ℝ) +
      I * (w : ℂ) * (oddAxis (source i) (test i).squaredFrequency : ℝ))).re) =
        -(oddAxis (source i) (test i).squaredFrequency : ℝ) := by
    simp [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.normSq_apply]
    field_simp
  rw [h]
  simp [extra]

private theorem negative_extra_sum (w : Fin 12 → ℝ) (hw : ∀ i, 1 / 50 < w i ∧ w i < 40) :
    ∑ i, w i * (extra i : ℝ) < 0 := by
  have hpos (i : Fin 12) : 0 < w i := (by norm_num : (0 : ℝ) < 1 / 50).trans (hw i).1
  have hother (i : Fin 12) : w i * (extra i : ℝ) ≤ 40 := by
    have hle : (extra i : ℝ) ≤ 1 := by exact_mod_cast extra_le_one i
    calc
      _ ≤ w i * 1 := mul_le_mul_of_nonneg_left hle (hpos i).le
      _ ≤ _ := by simpa using (hw i).2.le
  have hthird : w 2 * (extra 2 : ℝ) < -(10 ^ 11 : ℝ) * (1 / 50) := by
    have hlt := Rat.cast_lt (K := ℝ).mpr extra_third
    push_cast at hlt
    calc
      _ < w 2 * -(10 ^ 11 : ℝ) := mul_lt_mul_of_pos_left hlt (hpos 2)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonpos_left (hw 2).1.le (by norm_num)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (2 : Fin 12))]
  have hs : ∑ i ∈ Finset.univ.erase (2 : Fin 12), w i * (extra i : ℝ) ≤ 440 := by
    calc
      _ ≤ ∑ _ ∈ Finset.univ.erase (2 : Fin 12), (40 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hother i
      _ = _ := by norm_num [Finset.card_erase_of_mem]
  linarith

/-- The explicit ten-order certificate starts the low-end propagation. -/
theorem lower_seed : Nonempty (LowerCertificate 10) := by
  obtain ⟨w, hw, hz⟩ := bounded_positive_dependence
  have hdiv (i : Fin 12) : (0 : ℝ) < (rowDivisor i : ℝ) := by exact_mod_cast rowDivisor_pos i
  let weight : Fin 12 → ℝ := fun i ↦ w i / (rowDivisor i : ℝ)
  refine ⟨⟨box, stable, denominator, denominator_mem, frequency, ?_, frequency_pos,
    weight, ?_, ?_, ?_⟩⟩
  · intro i j hij
    have h : (↑(test i).squaredFrequency : ℝ) = (↑(test j).squaredFrequency : ℝ) := by
      rw [← frequency_sq i, ← frequency_sq j, hij]
    exact distinct_nodes (by exact_mod_cast h)
  · intro i
    exact div_pos ((by norm_num : (0 : ℝ) < 1 / 50).trans (hw i).1) (hdiv i)
  · intro j
    have hzero : ∑ i, w i * testMatrix i j = 0 := by
      have hh := congrFun hz j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hh
    simp_rw [moment_row, weight, show ∀ i : Fin 12,
      (w i / (rowDivisor i : ℝ)) *
        ((rowDivisor i : ℝ) * (testMatrix i j / (unit j : ℝ))) =
        (w i * testMatrix i j) / (unit j : ℝ) from fun i ↦ by
          field_simp [(hdiv i).ne']]
    rw [← Finset.sum_div, hzero, zero_div]
  · have he (i : Fin 12) : weight i * lowerMoment (denominator i) (frequency i) =
        w i * (extra i : ℝ) := by
      rw [← lower_row]
      dsimp [weight]
      ring
    simp_rw [he]
    exact negative_extra_sum w hw

end
end SPR.N10
