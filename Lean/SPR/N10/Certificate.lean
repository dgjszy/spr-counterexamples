import SPR.N10.Data
import SPR.General.FiniteCertificate

/-!
# Positive dependence of the twelve actual rows

The reference matrix is the small B16 matrix with a final unit row.
The rational comparison uses the original B16 units, the actual B17a
denominators, and the twelfth B17a node.
-/
namespace SPR.N10
open General Matrix

/-- The cleared real part on one monomial, including the column unit. -/
def rawEntry (i : Fin 12) (j : Fin 11) : ℚ :=
  let t := (test i).squaredFrequency
  unit j * (-t) ^ ((j : ℕ) / 2) *
    if (j : ℕ) % 2 = 0 then evenAxis (source i) t else t * oddAxis (source i) t

/-- Positive row divisors from B16 and the normalization of the final entry. -/
def rowDivisor (i : Fin 12) : ℚ :=
  if (i : ℕ) < 11 then
    let h := (test i).band
    (test i).divisor * (test i).squaredFrequency ^ (2 * h - 1) *
      scale h * unit (2 * h + 1) * upper 1 (2 * h - 1)
  else rawEntry i 10

set_option maxRecDepth 8192 in
theorem rowDivisor_pos (i : Fin 12) : 0 < rowDivisor i := by
  revert i
  decide +kernel

/-- Rational matrix of the twelve cleared tests, with positive row/column scaling. -/
def rationalMatrix : Matrix (Fin 12) (Fin 11) ℚ := fun i j ↦ rawEntry i j / rowDivisor i

/-- The same cleared test matrix acting on real coefficient vectors. -/
def testMatrix : Matrix (Fin 12) (Fin 11) ℝ := fun i j ↦ rationalMatrix i j

private def reference : Fin 12 → Fin 11 → ℚ :=
  ![![1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -3/16, 1/4, 3/4, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1/4, 3/4, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 3/4, 1/4, -3/16, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def referenceWeights : Fin 11 → ℚ :=
  ![7/48, 5/48, 7/48, 83/96, 1/24, 3239/192, 395/192, 79/4, 553/192, 553/192, 553/192]

private def unscaledInverse : Fin 11 → Fin 11 → ℚ :=
  ![![1/3, 1/3, -1/3, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1/3, -1/3, -2/3, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2/3, 1/3, -1/3, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1/6, -1/6, -1/3, -3/4, 1/4, 0, 0, 0, 0, 0, 0],
    ![2/3, 2/3, 4/3, 1, 1, 0, 0, 0, 0, 0, 0],
    ![-205/12, -205/12, -205/6, -287/8, -123/8, -41/2, -43/2, -28, -14, -14, 0],
    ![-25/12, -25/12, -25/6, -35/8, -15/8, -5/2, -5/2, -4, -2, -2, 0],
    ![-20, -20, -40, -42, -18, -24, -24, -32, -16, -16, 0],
    ![-35/12, -35/12, -35/6, -49/8, -21/8, -7/2, -7/2, -5, -2, -2, 0],
    ![-35/12, -35/12, -35/6, -49/8, -21/8, -7/2, -7/2, -5, -2, -3, 0],
    ![-35/12, -35/12, -35/6, -49/8, -21/8, -7/2, -7/2, -5, -2, -3, 1]]

/-- Row four is fixed at weight one. The other rows are the unknowns. -/
private def selected (j : Fin 11) : Fin 12 := (3 : Fin 12).succAbove j

private def system (M : Matrix (Fin 12) (Fin 11) ℚ) : Matrix (Fin 11) (Fin 11) ℚ :=
  fun i j ↦ M (selected j) i * referenceWeights j

private def preconditioner : Matrix (Fin 11) (Fin 11) ℚ :=
  fun i j ↦ unscaledInverse i j / referenceWeights i

private theorem reference_left_inverse (i j : Fin 11) :
    (preconditioner * system reference) i j = (1 : Matrix (Fin 11) (Fin 11) ℚ) i j := by
  revert i j
  decide +kernel

private theorem reference_rhs (i : Fin 11) :
    (system reference *ᵥ (fun _ ↦ 1)) i = -reference 3 i := by
  revert i
  decide +kernel

private theorem referenceWeights_pos (j : Fin 11) : 0 < referenceWeights j := by
  revert j
  decide +kernel

private theorem preconditioner_bound (i : Fin 11) : ∑ j, |preconditioner i j| ≤ 113 := by
  revert i
  decide +kernel

private theorem perturbation_bound :
    (113 : ℚ) * (1 / 10^5) * (1 + ∑ j, referenceWeights j) < 1/3 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem entrywise_error (i : Fin 12) (j : Fin 11) :
    |rationalMatrix i j - reference i j| ≤ 1 / 10^5 := by
  revert i j
  decide +kernel

private noncomputable def liftMatrix {m n : Type*} (A : Matrix m n ℚ) : Matrix m n ℝ :=
  A.map (Rat.castHom ℝ)

private theorem stable_system :
    Function.Bijective (liftMatrix (system rationalMatrix)).mulVec ∧
    ∃ y : Fin 11 → ℝ, (∀ i, |y i - 1| < 1/2) ∧
      liftMatrix (system rationalMatrix) *ᵥ y = fun i ↦ -(testMatrix 3 i) := by
  apply positive_solution_of_entrywise_error
    (B := liftMatrix (system reference)) (F := liftMatrix preconditioner)
    (w := fun j ↦ (referenceWeights j : ℝ)) (ε := 1 / 10^5) (L := 113)
  · norm_num
  · norm_num
  · intro i
    exact_mod_cast (referenceWeights_pos i).le
  · ext i j
    have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (reference_left_inverse i j)
    by_cases hij : i = j <;>
      simpa [liftMatrix, Matrix.mul_apply, Matrix.one_apply, map_sum, hij] using h
  · intro i
    change ∑ j, |(preconditioner i j : ℝ)| ≤ 113
    exact_mod_cast preconditioner_bound i
  · intro i j
    change |(↑(rationalMatrix (selected j) i * referenceWeights j) : ℝ) -
        ↑(reference (selected j) i * referenceWeights j)| ≤ _
    push_cast
    have hw : (0 : ℝ) < (referenceWeights j : ℝ) := by exact_mod_cast referenceWeights_pos j
    rw [← sub_mul, abs_mul, abs_of_pos hw]
    have h := Rat.cast_le (K := ℝ).mpr (entrywise_error (selected j) i)
    push_cast at h
    exact mul_le_mul_of_nonneg_right h hw.le
  · intro i
    have hr : (liftMatrix (system reference) *ᵥ (fun _ ↦ 1)) i =
        -(reference 3 i : ℝ) := by
      have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (reference_rhs i)
      simpa [liftMatrix, mulVec, dotProduct, map_sum] using h
    rw [hr]
    change |-(rationalMatrix 3 i : ℝ) - -(reference 3 i : ℝ)| ≤ _
    rw [show -(rationalMatrix 3 i : ℝ) - -(reference 3 i : ℝ) =
      -((rationalMatrix 3 i : ℝ) - (reference 3 i : ℝ)) by ring, abs_neg]
    have h := Rat.cast_le (K := ℝ).mpr (entrywise_error 3 i)
    push_cast at h
    exact h
  · have h := Rat.cast_lt (K := ℝ).mpr perturbation_bound
    push_cast at h
    exact h

/-- The twelve rational rows, viewed over the reals, have full column rank. -/
theorem full_column_rank : Function.Injective testMatrix.mulVec := by
  let A := liftMatrix (system rationalMatrix)
  have hA : IsUnit A :=
    Matrix.mulVec_surjective_iff_isUnit.mp stable_system.1.2
  have hkernel (x : Fin 11 → ℝ) (hx : testMatrix *ᵥ x = 0) : x = 0 := by
    apply Matrix.vecMul_injective_of_isUnit hA
    change x ᵥ* A = 0 ᵥ* A
    rw [Matrix.zero_vecMul]
    funext i
    have hrow : (testMatrix *ᵥ x) (selected i) = 0 := congrFun hx (selected i)
    change (∑ j, testMatrix (selected i) j * x j) = 0 at hrow
    change (∑ j, x j * (↑(rationalMatrix (selected i) j * referenceWeights i) : ℝ)) = 0
    push_cast
    simp_rw [show ∀ j : Fin 11, x j * ((rationalMatrix (selected i) j : ℝ) *
        (referenceWeights i : ℝ)) = (testMatrix (selected i) j * x j) * referenceWeights i
        from fun j ↦ by unfold testMatrix; ring]
    rw [← Finset.sum_mul, hrow, zero_mul]
  intro x y h
  exact sub_eq_zero.mp (hkernel (x - y) (by rw [mulVec_sub, h, sub_self]))

/-- A strictly positive vector annihilates all eleven columns simultaneously. -/
theorem bounded_positive_dependence :
    ∃ w : Fin 12 → ℝ, (∀ i, 1/50 < w i ∧ w i < 40) ∧ testMatrixᵀ *ᵥ w = 0 := by
  obtain ⟨y, hpos, hy⟩ := stable_system.2
  let w : Fin 12 → ℝ := (3 : Fin 12).insertNth 1 (fun j ↦ (referenceWeights j : ℝ) * y j)
  refine ⟨w, ?_, ?_⟩
  · intro i
    induction i using Fin.succAboveCases (3 : Fin 12) with
    | x => norm_num [w]
    | p j =>
      have hBounds : (1/24 : ℚ) ≤ referenceWeights j ∧ referenceWeights j ≤ 20 := by
        revert j
        decide +kernel
      have hlo : (1/24 : ℝ) ≤ (referenceWeights j : ℝ) := by
        have h := Rat.cast_le (K := ℝ).mpr hBounds.1
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
      have hhi : (referenceWeights j : ℝ) ≤ 20 := by exact_mod_cast hBounds.2
      have hylo : 1/2 < y j := by linarith [(abs_lt.mp (hpos j)).1]
      have hyhi : y j < 3/2 := by linarith [(abs_lt.mp (hpos j)).2]
      simp only [w, Fin.insertNth_apply_succAbove]
      constructor
      · calc
          (1/50 : ℝ) < (1/24) * (1/2) := by norm_num
          _ < (referenceWeights j : ℝ) * y j :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hlo hylo (by norm_num) (by positivity)
      · calc
          _ ≤ (20 : ℝ) * (3/2) := mul_le_mul hhi hyhi.le (by positivity) (by norm_num)
          _ < _ := by norm_num
  · funext i
    change ∑ j, testMatrix j i * w j = 0
    rw [Fin.sum_univ_succAbove _ (3 : Fin 12)]
    simp only [w, Fin.insertNth_apply_same, mul_one, Fin.insertNth_apply_succAbove]
    have hh := congrFun hy i
    change (∑ j, (↑(rationalMatrix (selected j) i * referenceWeights j) : ℝ) * y j) =
      -testMatrix 3 i at hh
    push_cast at hh
    simp only [testMatrix, selected, mul_assoc] at hh ⊢
    linarith

/-- A strictly positive vector annihilates all eleven columns simultaneously. -/
theorem positive_dependence :
    ∃ w : Fin 12 → ℝ, (∀ i, 0 < w i) ∧ testMatrixᵀ *ᵥ w = 0 := by
  obtain ⟨w, hp, hz⟩ := bounded_positive_dependence
  exact ⟨w, fun i ↦ (by norm_num : (0 : ℝ) < 1/50).trans (hp i).1, hz⟩

/-- The positive dependence can itself be taken with rational weights.
Solving the rational system and casting it gives the unique scaled real solution. -/
theorem rational_positive_dependence :
    ∃ w : Fin 12 → ℚ, (∀ i, 0 < w i) ∧ rationalMatrixᵀ *ᵥ w = 0 := by
  let A := system rationalMatrix
  let b : Fin 11 → ℚ := fun j ↦ -rationalMatrix 3 j
  have hA := (Matrix.isUnit_iff_isUnit_det (liftMatrix A)).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp stable_system.1.2)
  have hDet : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hA.ne_zero
    change ((Rat.castHom ℝ).mapMatrix A).det = 0
    rw [← (Rat.castHom ℝ).map_det, hz, map_zero]
  let y := A⁻¹ *ᵥ b
  have hy : A *ᵥ y = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, one_mulVec]
  have hcast : liftMatrix A *ᵥ (fun j ↦ (y j : ℝ)) = fun j ↦ -testMatrix 3 j := by
    funext j
    have hmap := RingHom.map_mulVec (Rat.castHom ℝ) A y j
    rw [hy] at hmap
    simpa [b, liftMatrix, testMatrix, Function.comp_def] using hmap.symm
  obtain ⟨yr, hyr, hyrEq⟩ := stable_system.2
  have heq : (fun j ↦ (y j : ℝ)) = yr := stable_system.1.1 (hcast.trans hyrEq.symm)
  have hp (j : Fin 11) : 0 < y j := by
    have hj : 0 < yr j := by linarith [(abs_lt.mp (hyr j)).1]
    have hh : (0 : ℝ) < (y j : ℝ) := by rw [congrFun heq j]; exact hj
    exact_mod_cast hh
  let w : Fin 12 → ℚ := (3 : Fin 12).insertNth 1 (fun j ↦ referenceWeights j * y j)
  refine ⟨w, ?_, ?_⟩
  · intro i
    induction i using Fin.succAboveCases (3 : Fin 12) with
    | x => simp [w]
    | p j => simpa [w] using mul_pos (referenceWeights_pos j) (hp j)
  · funext i
    change ∑ j, rationalMatrix j i * w j = 0
    rw [Fin.sum_univ_succAbove _ (3 : Fin 12)]
    simp only [w, Fin.insertNth_apply_same, mul_one, Fin.insertNth_apply_succAbove]
    have hh := congrFun hy i
    change (∑ j, (rationalMatrix (selected j) i * referenceWeights j) * y j) =
      -rationalMatrix 3 i at hh
    simp only [selected, mul_assoc] at hh
    rw [hh, add_neg_cancel]

/-- Every nonzero vector of scaled coefficients makes at least one test negative. -/
theorem negative_row (x : Fin 11 → ℝ) (hx : x ≠ 0) :
    ∃ i, (testMatrix *ᵥ x) i < 0 := by
  obtain ⟨w, hp, hz⟩ := positive_dependence
  exact exists_negative_of_positive_dependence testMatrix w hp hz full_column_rank x hx

end SPR.N10
