import Mathlib

/-!
# Finite positive certificates

Entrywise errors in a verified reference system control its preconditioned
linear map. This gives invertibility and a positive solution without
computing an inverse of the perturbed system.
-/
namespace SPR.General
open Matrix

noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
private theorem abs_mulVec_le (A : Matrix ι κ ℝ) (v : κ → ℝ) (i : ι)
    (d : κ → ℝ) (hd : ∀ j, 0 ≤ d j) (h : ∀ j, |A i j| ≤ d j) :
    |(A *ᵥ v) i| ≤ (∑ j, d j) * ‖v‖ := by
  rw [mulVec, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  apply mul_le_mul (h j) _ (abs_nonneg _) (hd j)
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm v j)

private theorem mulVec_bound (A : Matrix ι κ ℝ) (v : κ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ∑ j, |A i j| ≤ c) : ‖A *ᵥ v‖ ≤ c * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).2
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_mulVec_le A v i _ (fun _ ↦ abs_nonneg _) (fun _ ↦ le_rfl)).trans
    (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

/-- An entrywise error bound for a system whose columns are scaled by the
positive reference solution. The preconditioner is an exact left inverse for
the scaled reference matrix. -/
theorem positive_solution_of_entrywise_error
    [DecidableEq ι] (A B F : Matrix ι ι ℝ) (c : ι → ℝ) (w : ι → ℝ) (ε L : ℝ)
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (hw : ∀ i, 0 ≤ w i)
    (hFB : F * B = 1)
    (hF : ∀ i, ∑ j, |F i j| ≤ L)
    (hAB : ∀ i j, |A i j - B i j| ≤ ε * w j)
    (hc : ∀ i, |c i - (B *ᵥ (fun _ ↦ 1)) i| ≤ ε)
    (hsmall : L * ε * (1 + ∑ j, w j) < 1 / 3) :
    Function.Bijective A.mulVec ∧ ∃ y : ι → ℝ,
      (∀ i, |y i - 1| < 1 / 2) ∧ A *ᵥ y = c := by
  let e := ε * ∑ j, w j
  have he : 0 ≤ e := mul_nonneg hε (Finset.sum_nonneg fun j _ ↦ hw j)
  have hE (x : ι → ℝ) : ‖F *ᵥ ((A - B) *ᵥ x)‖ ≤ L * e * ‖x‖ := by
    have h₁ : ‖(A - B) *ᵥ x‖ ≤ e * ‖x‖ := by
      apply mulVec_bound _ _ he
      intro i
      exact (Finset.sum_le_sum fun j _ ↦ hAB i j).trans_eq
        (Finset.mul_sum Finset.univ w ε).symm
    calc
      _ ≤ L * ‖(A - B) *ᵥ x‖ := mulVec_bound _ _ hL hF
      _ ≤ L * (e * ‖x‖) := mul_le_mul_of_nonneg_left h₁ hL
      _ = _ := by ring
  have hbase (x : ι → ℝ) : F *ᵥ (A *ᵥ x) = x + F *ᵥ ((A - B) *ᵥ x) := by
    calc
      _ = (F * (B + (A - B))) *ᵥ x := by
        rw [mulVec_mulVec, show B + (A - B) = A by abel]
      _ = _ := by rw [Matrix.mul_add, add_mulVec, hFB, one_mulVec, ← mulVec_mulVec]
  have hkernel (x : ι → ℝ) (hx : A *ᵥ x = 0) : x = 0 := by
    have h := hbase x
    rw [hx, mulVec_zero, eq_comm, add_eq_zero_iff_eq_neg] at h
    have hnorm : ‖x‖ ≤ L * e * ‖x‖ := by
      calc
        ‖x‖ = ‖F *ᵥ ((A - B) *ᵥ x)‖ := by
          simpa only [norm_neg] using congrArg (fun v : ι → ℝ ↦ ‖v‖) h
        _ ≤ _ := hE x
    have hLe : L * e < 1 := by
      dsimp [e]
      nlinarith [mul_nonneg hL hε]
    exact norm_eq_zero.mp (by nlinarith [mul_nonneg (sub_nonneg.mpr hLe.le) (norm_nonneg x)])
  have hInjective : Function.Injective A.mulVec := by
    intro x y h
    exact sub_eq_zero.mp (hkernel (x - y) (by rw [mulVec_sub, h, sub_self]))
  have hSurjective : Function.Surjective A.mulVec :=
    (LinearMap.injective_iff_surjective (f := A.mulVecLin)).mp hInjective
  let one : ι → ℝ := fun _ ↦ 1
  obtain ⟨x, hx⟩ := hSurjective (c - A *ᵥ one)
  have hrhs : F *ᵥ (A *ᵥ x) = F *ᵥ (c - B *ᵥ one) - F *ᵥ ((A - B) *ᵥ one) := by
    rw [hx, mulVec_sub, mulVec_sub, sub_mulVec, mulVec_sub]
    abel
  have hOne : ‖one‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp [one])
  have hDiff : ‖c - B *ᵥ one‖ ≤ ε :=
    (pi_norm_le_iff_of_nonneg hε).2 fun i ↦ by simpa only [Real.norm_eq_abs] using hc i
  have hr : ‖F *ᵥ (A *ᵥ x)‖ ≤ L * ε + L * e := by
    rw [hrhs]
    exact (norm_sub_le _ _).trans (add_le_add
      ((mulVec_bound _ _ hL hF).trans (mul_le_mul_of_nonneg_left hDiff hL))
      ((hE one).trans (by simpa using mul_le_mul_of_nonneg_left hOne (mul_nonneg hL he))))
  have hnorm : ‖x‖ ≤ L * ε + L * e + L * e * ‖x‖ := by
    have hh : x = F *ᵥ (A *ᵥ x) - F *ᵥ ((A - B) *ᵥ x) := by rw [hbase]; abel
    calc
      ‖x‖ = ‖F *ᵥ (A *ᵥ x) - F *ᵥ ((A - B) *ᵥ x)‖ := congrArg norm hh
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hr (hE x))
  have hlt : ‖x‖ < 1 / 2 := by
    by_contra! hg
    have hs : L * ε + L * e < 1 / 3 := by dsimp [e]; linarith [hsmall]
    have hs' : L * e < 1 / 3 := by nlinarith [mul_nonneg hL hε]
    have hm := mul_le_mul_of_nonneg_right hs'.le (norm_nonneg x)
    linarith
  refine ⟨⟨hInjective, hSurjective⟩, one + x, ?_, ?_⟩
  · intro i
    have hxi := (norm_le_pi_norm x i).trans_lt hlt
    rw [Real.norm_eq_abs] at hxi
    change |1 + x i - 1| < 1 / 2
    simpa using hxi
  · rw [mulVec_add, hx]
    abel

/-- A strictly positive dependence and injectivity make every nonzero vector
strictly negative on at least one row. -/
theorem exists_negative_of_positive_dependence
    (A : Matrix κ ι ℝ) (weights : κ → ℝ) (hwpos : ∀ i, 0 < weights i)
    (hz : Aᵀ *ᵥ weights = 0) (hi : Function.Injective A.mulVec)
    (x : ι → ℝ) (hx : x ≠ 0) : ∃ i, (A *ᵥ x) i < 0 := by
  by_contra! h
  have hsum : ∑ i, weights i * (A *ᵥ x) i = 0 := by
    change weights ⬝ᵥ (A *ᵥ x) = 0
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hz, zero_dotProduct]
  have hzero : A *ᵥ x = 0 := by
    funext i
    have hi' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_nonneg (hwpos k).le (h k))).mp hsum i (Finset.mem_univ _)
    exact (mul_eq_zero.mp hi').resolve_left (hwpos i).ne'
  exact hx (hi (by simpa using hzero))

end
end SPR.General
