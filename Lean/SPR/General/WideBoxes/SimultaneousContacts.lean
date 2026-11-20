import SPR.General.WideBoxes.ContactRows

/-!
# One candidate with all interior contact derivatives zero

The contact frequencies depend only on the source box. At these fixed
frequencies the rows are affine in the free multipliers. The quantitative
row estimate supplies a simultaneous solution by continuation.
-/
namespace SPR.General.WideBoxes

open Set Polynomial Matrix
open scoped BigOperators

noncomputable section

private theorem polynomial_add {n : ℕ} (c d : Fin (n+1) → ℝ) :
    polynomial (c+d) = polynomial c+polynomial d := by
  unfold polynomial
  simp only [Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]

private theorem polynomial_smul {n : ℕ} (r : ℝ) (c : Fin (n+1) → ℝ) :
    polynomial (r • c) = r • polynomial c := by
  unfold polynomial
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_eq_C_mul, smul_eq_mul, mul_assoc]

private def freeCoeff {n : ℕ} (K : RawBox n) (z : Fin (n-2) → ℝ) (j : Fin (n+1)) : ℝ :=
  if h : 3 ≤ n ∧ 2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n then
    K.referenceCoeff j * z ⟨min (j : ℕ) (n-1)-2, by omega⟩ else 0

private def freePolynomial {n : ℕ} (K : RawBox n) :
    (Fin (n-2) → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun z := polynomial (freeCoeff K z)
  map_add' z y := by
    rw [← polynomial_add]
    apply congrArg polynomial
    funext j
    unfold freeCoeff
    split <;> simp [*, mul_add]
  map_smul' r z := by
    rw [RingHom.id_apply, ← polynomial_smul]
    apply congrArg polynomial
    funext j
    unfold freeCoeff
    split <;> simp [*, mul_left_comm]

private theorem candidate_affine {n : ℕ} (K : RawBox n) (z : Fin (n-2) → ℝ) :
    K.candidate z = freePolynomial K z + K.candidate 0 := by
  unfold RawBox.candidate
  change polynomial _ = polynomial (freeCoeff K z) + polynomial _
  rw [← polynomial_add]
  apply congrArg polynomial
  funext j
  unfold freeCoeff multiplier
  split <;> simp [*]

private def rowLinear {n : ℕ} (K : RawBox n) (i : ℕ) (v : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun := K.contactRow i v
  map_add' b c := by
    unfold RawBox.contactRow laurentDeriv pairingCoeff
    simp only [add_mul, coeff_add, mul_add, Finset.sum_add_distrib]
  map_smul' r b := by
    simp only [RawBox.contactRow, laurentDeriv, pairingCoeff, RingHom.id_apply, smul_eq_mul,
      smul_mul_assoc, coeff_smul]
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

private theorem sum_free_basis {m : ℕ} (z : Fin m → ℝ) :
    (∑ j : Fin m, z j • (Pi.single j (1 : ℝ))) = z := by
  classical
  funext i
  simp [Finset.sum_apply, Pi.single_apply, mul_ite,
    eq_comm, Finset.sum_ite_eq']

private theorem row_affine {n : ℕ} (K : RawBox n) (i : ℕ) (v : ℝ) (z : Fin (n-2) → ℝ) :
    K.contactRow i v (K.candidate z) =
      (∑ j : Fin (n-2), rowLinear K i v (freePolynomial K (Pi.single j 1))*z j) +
        K.contactRow i v (K.candidate 0) := by
  change rowLinear K i v (K.candidate z) = _
  rw [candidate_affine, map_add]
  congr 1
  have hz := sum_free_basis z
  conv_lhs => rw [← hz]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- There is one feasible candidate whose Laurent derivative vanishes
at all the selected exact source contacts. -/
theorem RawBox.exists_stationary_candidate {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) :
    ∃ (v : Fin (n-2) → ℝ) (z : Fin (n-2) → ℝ), z ∈ ratioRegion (n-2) ∧
      ∀ i : Fin (n-2), let j := (i : ℕ)+1
        v i ∈ Icc (3/4 : ℝ) (5/4) ∧ K.sourceEven j (v i) = 0 ∧
          0 < K.sourceOdd j (v i) ∧ K.contactRow j (v i) (K.candidate z) = 0 := by
  classical
  have h (i : Fin (n-2)) := K.exists_source_contact hs hw (i := (i : ℕ)+1)
    (by omega) (by have := i.isLt; omega)
  choose v hv using h
  let A : Matrix (Fin (n-2)) (Fin (n-2)) ℝ :=
    fun i j ↦ rowLinear K ((i : ℕ)+1) (v i) (freePolynomial K (Pi.single j 1))
  let b : Fin (n-2) → ℝ := fun i ↦ -K.contactRow ((i : ℕ)+1) (v i) (K.candidate 0)
  have he (z : Fin (n-2) → ℝ) (i : Fin (n-2)) :
      (A *ᵥ z) i-b i = K.contactRow ((i : ℕ)+1) (v i) (K.candidate z) := by
    rw [row_affine, sub_neg_eq_add]
    rfl
  have hE (z : Fin (n-2) → ℝ) (hz : z ∈ ratioRegion (n-2)) (i : Fin (n-2)) :
      |(A *ᵥ z) i-b i-(z i-predecessor z i)| ≤ 4000*epsilon*predecessor z i := by
    rw [he]
    have hh := K.contactRow_error hs hw hz (i := (i : ℕ)+1) (by omega)
      (by have := i.isLt; omega) (Ioo_subset_Icc_self (hv i).1) (hv i).2.1
    rw [show (i : ℕ)+1+1=(i : ℕ)+2 by omega,
      (multiplier_contact z i).1, (multiplier_contact z i).2] at hh
    exact hh
  obtain ⟨z, hz, hsol⟩ := exists_ratio_solution A b (by norm_num [epsilon]) hE
  refine ⟨v, z, hz, fun i ↦ ⟨Ioo_subset_Icc_self (hv i).1, (hv i).2.1, (hv i).2.2, ?_⟩⟩
  rw [← he, hsol, sub_self]

end
end SPR.General.WideBoxes
