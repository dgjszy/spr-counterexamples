import SPR.General.Boxes

/-!
# Finite zero moments and corrections at distinct nodes

A positive zero-moment certificate obstructs an exact-degree common strict
numerator. A negative reciprocal moment supplies the low-end continuation
in G13. Complex Vandermonde interpolation allows independent changes to
the denominator evaluation at each existing node.
-/
namespace SPR.General
open Polynomial Complex Matrix

noncomputable section

/-- The complex point tested by a real frequency. -/
def axis (w : ℝ) : ℂ := I * (w : ℂ)

theorem axis_injective : Function.Injective axis := by
  intro w v h
  simpa [axis, Complex.mul_im] using congrArg Complex.im h

theorem axis_ne_zero {w : ℝ} (hw : w ≠ 0) : axis w ≠ 0 := by
  simp [axis, hw]

/-- Evaluation-level cleared moment of the monomial of degree `j`. -/
def momentValue (z v : ℂ) (j : ℕ) : ℝ := ((z ^ j) * star v).re

/-- Cleared moments at finite imaginary-axis points. -/
def moment (a : ℝ[X]) (w : ℝ) (j : ℕ) : ℝ :=
  momentValue (axis w) (Segment.value a (axis w)) j

/-- The additional exponent `-1` moment, at a nonzero frequency. -/
def lowerMoment (a : ℝ[X]) (w : ℝ) : ℝ :=
  ((axis w)⁻¹ * star (Segment.value a (axis w))).re

theorem moment_add_value (z v v' : ℂ) (j : ℕ) :
    momentValue z (v + v') j = momentValue z v j + momentValue z v' j := by
  simp [momentValue, star_add, mul_add]

/-- The cleared pairing uses each coefficient explicitly. -/
theorem pairing_eq_sum_moments {n : ℕ} (a b : ℝ[X]) (hb : b.natDegree ≤ n) (w : ℝ) :
    Segment.pairing a b w = ∑ j : Fin (n + 1), b.coeff j * moment a w j := by
  have hsum : b = ∑ j : Fin (n + 1), C (b.coeff j) * X ^ (j : ℕ) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine (b.as_sum_range_C_mul_X_pow' (n := n + 1) (Nat.lt_succ_of_le hb)).trans ?_
    exact Finset.sum_congr rfl (fun i hi ↦ by simp [Finset.mem_range.mp hi])
  unfold Segment.pairing
  conv_lhs => rw [hsum]
  simp only [Segment.value, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    coe_algebraMap, Finset.sum_mul, re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [moment, momentValue, Segment.value, axis, mul_assoc, Complex.mul_re,
    ofReal_re, ofReal_im, zero_mul, sub_zero]

/-- G13's low-end certificate with enough distinct nodes to correct one more column. -/
structure LowerCertificate (n : ℕ) where
  box : Box n
  stable : box.Stable
  source : Fin (n + 2) → ℝ[X]
  member : ∀ i, box.Contains (source i)
  frequency : Fin (n + 2) → ℝ
  distinct : Function.Injective frequency
  frequency_pos : ∀ i, 0 < frequency i
  weight : Fin (n + 2) → ℝ
  weight_pos : ∀ i, 0 < weight i
  zero_moments : ∀ j : Fin (n + 1), ∑ i, weight i * moment (source i) (frequency i) j = 0
  lower_negative : ∑ i, weight i * lowerMoment (source i) (frequency i) < 0

/-- A positive zero-moment certificate excludes an everywhere strict numerator. -/
theorem LowerCertificate.not_P {n : ℕ} (D : LowerCertificate n) : ¬ P n := by
  intro h
  obtain ⟨b, hb, hpos⟩ := h D.box D.stable
  have hpair (i : Fin (n + 2)) : 0 < Segment.pairing (D.source i) b (D.frequency i) :=
    (Segment.frequencySPR_iff_pairing_pos (D.stable _ (D.member i))).mp
      (hpos (D.source i) (D.member i)) (D.frequency i)
  have hsum : 0 < ∑ i, D.weight i * Segment.pairing (D.source i) b (D.frequency i) :=
    Finset.sum_pos (fun i _ ↦ mul_pos (D.weight_pos i) (hpair i)) Finset.univ_nonempty
  simp_rw [pairing_eq_sum_moments _ b hb.le, Finset.mul_sum,
    show ∀ i (j : Fin (n + 1)), D.weight i * (b.coeff j * moment (D.source i) (D.frequency i) j) =
      b.coeff j * (D.weight i * moment (D.source i) (D.frequency i) j) from
      fun i j ↦ by ring] at hsum
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.mul_sum, D.zero_moments, mul_zero, Finset.sum_const_zero] at hsum
  exact (lt_irrefl _ hsum)

/-- The evaluation changes producing the prescribed real moments. -/
def correction {r : ℕ} (z : Fin r → ℂ) (weight : Fin r → ℝ)
    (goal : Fin r → ℝ) (i : Fin r) : ℂ :=
  star ((((vandermonde z)ᵀ)⁻¹ *ᵥ fun j ↦ (goal j : ℂ)) i) / (weight i : ℂ)

theorem correction_zero {r : ℕ} (z : Fin r → ℂ) (weight : Fin r → ℝ) (i : Fin r) :
    correction z weight 0 i = 0 := by simp [correction, Matrix.mulVec, dotProduct]

theorem continuous_correction {r : ℕ} (z : Fin r → ℂ) (weight : Fin r → ℝ) (i : Fin r) :
    Continuous (fun goal ↦ correction z weight goal i) := by
  simp only [correction, Matrix.mulVec, dotProduct]
  fun_prop

/-- The correction solves all the moment equations exactly at the old nodes. -/
theorem correction_moments {r : ℕ} {z : Fin r → ℂ} (hz : Function.Injective z)
    {weight : Fin r → ℝ} (hw : ∀ i, weight i ≠ 0)
    (goal : Fin r → ℝ) (j : Fin r) :
    ∑ i, weight i * momentValue (z i) (correction z weight goal i) j = goal j := by
  let A := (vandermonde z)ᵀ
  let g : Fin r → ℂ := fun j ↦ goal j
  have hA : IsUnit A.det := by
    change IsUnit ((vandermonde z)ᵀ).det
    rw [det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hz)
  have h : A *ᵥ (A⁻¹ *ᵥ g) = g := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec]
  have h' : (∑ i, z i ^ (j : ℕ) * (A⁻¹ *ᵥ g) i).re = goal j := by
    have hh := congrArg Complex.re (congrFun h j)
    simpa [A, g, Matrix.mulVec, dotProduct, Matrix.vandermonde] using hh
  rw [← h', Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold correction momentValue
  rw [star_div₀, star_star, show star (weight i : ℂ) = (weight i : ℂ) from conj_ofReal _]
  rw [← Complex.re_ofReal_mul]
  congr 1
  have hwi : (weight i : ℂ) ≠ 0 := by exact_mod_cast hw i
  change (weight i : ℂ) * (z i ^ (j : ℕ) * ((A⁻¹ *ᵥ g) i / (weight i : ℂ))) = _
  field_simp

end
end SPR.General
