import SPR.N10.Stability
import SPR.N10.Certificate

/-!
# From the twelve rows to the original transfer ratios

The numerator is expanded in all eleven of its coefficients. The row and
column units are positive, and the exact squared modulus of the denominator
clears the original ratio without changing its sign.
-/
namespace SPR.N10
open General Polynomial Matrix Complex

noncomputable section

/-- Actual positive frequencies are the positive square roots of the rational nodes. -/
def frequency (i : Fin 12) : ℝ := Real.sqrt (test i).squaredFrequency

theorem frequency_pos (i : Fin 12) : 0 < frequency i :=
  Real.sqrt_pos.2 (by exact_mod_cast node_pos i)

theorem frequency_sq (i : Fin 12) : frequency i ^ 2 = (test i).squaredFrequency :=
  Real.sq_sqrt (by exact_mod_cast (node_pos i).le)

private theorem source_coeff (i : Fin 12) (j : ℕ) (hj : j ≤ 10) :
    (denominator i).coeff j = (source i j : ℝ) := by
  rcases lt_or_eq_of_le hj with h | rfl
  · exact coeff_monicPoly (fun k : Fin 10 ↦ (source i k : ℝ)) ⟨j, h⟩
  · rw [show source i 10 = 1 from vertex_leading _ _ _, Rat.cast_one]
    exact (congrArg (denominator i).coeff (denominator_mem i).2.1.symm).trans
      (denominator_mem i).1

theorem source_value (i : Fin 12) :
    let t := (test i).squaredFrequency
    Segment.value (denominator i) (I * (frequency i : ℂ)) =
      (evenAxis (source i) t : ℝ) + I * (frequency i : ℂ) * (oddAxis (source i) t : ℝ) := by
  let t := (test i).squaredFrequency
  let w := frequency i
  have hsq : (I * (w : ℂ)) ^ 2 = (algebraMap ℝ ℂ) (-(t : ℝ)) := by
    simp only [mul_pow, I_sq, ← ofReal_pow, coe_algebraMap, ofReal_neg, neg_mul, one_mul]
    rw [frequency_sq]
  have hE : (evenPoly (denominator i)).eval (-(t : ℝ)) = (evenAxis (source i) t : ℝ) := by
    rw [eval_even (denominator_mem i)]
    simp only [evenAxis, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg]
    apply Finset.sum_congr rfl
    intro j _
    rw [source_coeff i _ (by omega)]
  have hO : (oddPoly (denominator i)).eval (-(t : ℝ)) = (oddAxis (source i) t : ℝ) := by
    rw [eval_odd]
    simp only [oddAxis, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg]
    apply Finset.sum_congr rfl
    intro j _
    rw [source_coeff i _ (by omega)]
  change (denominator i).eval₂ (algebraMap ℝ ℂ) (I * (w : ℂ)) =
    (evenAxis (source i) t : ℝ) + I * (w : ℂ) * (oddAxis (source i) t : ℝ)
  conv_lhs => rw [parity_assembly (denominator_mem i)]
  simp only [eval₂_add, eval₂_mul, eval₂_comp, eval₂_X, eval₂_pow, hsq,
    eval₂_at_apply, hE, hO]
  rfl

private theorem imaginary_pow (w : ℝ) (j : ℕ) :
    (I * (w : ℂ)) ^ j = ((-w ^ 2 : ℝ) : ℂ) ^ (j / 2) *
      (if j % 2 = 0 then 1 else I * (w : ℂ)) := by
  let s := I * (w : ℂ)
  have hs : s ^ 2 = ((-w ^ 2 : ℝ) : ℂ) := by
    simp [s, mul_pow, I_sq]
  calc
    s ^ j = s ^ (2 * (j / 2) + j % 2) := by
      congr 1
      omega
    _ = (s ^ 2) ^ (j / 2) * s ^ (j % 2) := by rw [pow_add, pow_mul]
    _ = _ := by
      rw [hs]
      have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hj with hj | hj <;> simp [hj, s]

/-- The cleared real part is the scaled matrix row applied to all numerator coefficients. -/
theorem pairing_eq_row (b : ℝ[X]) (hb : b.natDegree ≤ 10) (i : Fin 12) :
    Segment.pairing (denominator i) b (frequency i) =
      (rowDivisor i : ℝ) *
        (testMatrix *ᵥ (fun j : Fin 11 ↦ b.coeff j / (unit j : ℝ))) i := by
  let t := (test i).squaredFrequency
  let w := frequency i
  let s := I * (w : ℂ)
  have hsum : b = ∑ j : Fin 11, C (b.coeff j) * X ^ (j : ℕ) := by
    rw [Finset.sum_fin_eq_sum_range]
    exact b.as_sum_range_C_mul_X_pow' (n := 11) (by omega)
  unfold Segment.pairing
  rw [source_value]
  have hval : Segment.value b s = ∑ j : Fin 11, (b.coeff j : ℂ) * s ^ (j : ℕ) := by
    unfold Segment.value
    conv_lhs => rw [hsum]
    simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, coe_algebraMap]
  rw [show I * (frequency i : ℂ) = s from rfl, hval, Finset.sum_mul, Complex.re_sum]
  change _ = (rowDivisor i : ℝ) * ∑ j : Fin 11,
    (rationalMatrix i j : ℝ) * (b.coeff j / (unit j : ℝ))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hu : (unit j : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast unit_pos j)
  have hd : (rowDivisor i : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast rowDivisor_pos i)
  have hbase :
      (rowDivisor i : ℝ) * ((rationalMatrix i j : ℝ) *
        (b.coeff j / (unit j : ℝ))) =
        b.coeff j * (-(t : ℝ)) ^ ((j : ℕ) / 2) *
          (if (j : ℕ) % 2 = 0 then (evenAxis (source i) t : ℝ)
            else (t : ℝ) * (oddAxis (source i) t : ℝ)) := by
    by_cases hj : (j : ℕ) % 2 = 0 <;>
      simp [rationalMatrix, rawEntry, hj, t] <;> field_simp [hu, hd]
  rw [hbase]
  have hw : w ^ 2 = (t : ℝ) := frequency_sq i
  change ((((b.coeff j : ℝ) : ℂ) * (I * (w : ℂ)) ^ (j : ℕ)) * _).re = _
  rw [imaginary_pow, ← hw]
  dsimp [s]
  by_cases hj : (j : ℕ) % 2 = 0 <;>
    simp only [hj, if_true, if_false, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, ofReal_re, ofReal_im,
      conj_re, conj_im, I_re, I_im, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one,
      sub_zero, Complex.ratCast_re, Complex.ratCast_im] <;> ring

/-- A finite negative ratio witness from the twelve specified actual vertices. -/
theorem negative_test (b : ℝ[X]) (hb0 : b ≠ 0) (hb : b.natDegree ≤ 10) :
    ∃ i : Fin 12, ratioRe (denominator i) b (frequency i) < 0 := by
  let x : Fin 11 → ℝ := fun j ↦ b.coeff j / (unit j : ℝ)
  have hx : x ≠ 0 := by
    intro h
    apply hb0
    ext j
    by_cases hj : j < 11
    · have hz : b.coeff j / (unit j : ℝ) = 0 := congrFun h ⟨j, hj⟩
      exact (div_eq_zero_iff.mp hz).resolve_right
        (ne_of_gt (by exact_mod_cast unit_pos ⟨j, hj⟩))
    · simpa using coeff_eq_zero_of_natDegree_lt (p := b) (by omega : b.natDegree < j)
  obtain ⟨i, hi⟩ := negative_row x hx
  have hp : Segment.pairing (denominator i) b (frequency i) < 0 := by
    rw [pairing_eq_row b hb]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast rowDivisor_pos i) hi
  have hs := stable (denominator i) (denominator_mem i)
  have hnorm : 0 < Complex.normSq (Segment.value (denominator i) (I * (frequency i : ℂ))) :=
    Complex.normSq_pos.mpr (Segment.value_ne_zero hs (by simp))
  refine ⟨i, ?_⟩
  change (Segment.value b (I * (frequency i : ℂ)) /
    Segment.value (denominator i) (I * (frequency i : ℂ))).re < 0
  rw [Segment.real_ratio]
  exact div_neg_of_neg_of_pos hp hnorm

/-- The B17a box excludes every nonzero numerator of degree at most ten. -/
theorem excludesWeak : box.ExcludesWeak := by
  intro b hb0 hb
  obtain ⟨i, hi⟩ := negative_test b hb0 hb
  exact ⟨denominator i, denominator_mem i, frequency i, frequency_pos i, hi⟩

end
end SPR.N10
