import SPR.General.WideBoxes.Scales

/-!
# Uniform local contact estimates at the numerical threshold

A real block close to (1-v) has an exact zero in the inner part of the
scale window. At this zero the derivative of the normalized pairing uses
only three terms, and its error relative to the consecutive multiplier
difference is small enough for affine continuation.
-/
namespace SPR.General.WideBoxes

open Set

noncomputable section

/-- The real component has an actual zero in the prescribed scale window. -/
theorem exists_real_contact (A : ℝ → ℝ) (hA : ContinuousOn A (Icc (3/4) (5/4)))
    (herr : ∀ v ∈ Icc (3/4 : ℝ) (5/4), |A v - (1-v)| ≤ 64 * epsilon ^ 2) :
    ∃ v ∈ Ioo (3/4 : ℝ) (5/4), A v = 0 := by
  have hL := (abs_le.mp (herr (3/4) (by constructor <;> norm_num))).1
  have hR := (abs_le.mp (herr (5/4) (by constructor <;> norm_num))).2
  have hLp : 0 < A (3/4) := by norm_num [epsilon] at hL; linarith
  have hRp : A (5/4) < 0 := by norm_num [epsilon] at hR; linarith
  have hneg : ContinuousOn (fun v ↦ -A v) (Icc (3/4) (5/4)) := hA.neg
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc (by norm_num : (3/4 : ℝ) ≤ 5/4)
    hneg (show -A (3/4) ≤ 0 ∧ 0 ≤ -A (5/4) by constructor <;> linarith)
  have hzero : A v = 0 := by linarith
  refine ⟨v, ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩, hzero⟩
  · intro h
    rw [← h] at hzero
    linarith
  · intro h
    rw [h] at hzero
    linarith

/-- The normalized numerator's odd block is strictly positive at any
point where its approximation is within the A70 first-jet bound. -/
theorem positive_odd_block {x V : ℝ} (hx : 7/8 ≤ x)
    (hV : |V - x| ≤ 64 * epsilon) : 0 < V := by
  have hv := (abs_le.mp hV).1
  norm_num [epsilon] at hv
  linarith

/-- Derivative error at the exact zero of the source's real block.
Here (U,V) are the rotated numerator blocks and (B) is the source
odd block. (A'), (B'), (V') refer to derivatives in the local variable. -/
theorem contact_derivative_error {v D x Ap B Bp U V Vp : ℝ}
    (hv : v ∈ Icc (3/4 : ℝ) (5/4)) (hD : 1 ≤ D)
    (hx : x ∈ Icc (7/8 : ℝ) (9/8))
    (hA : |Ap + 1| ≤ 64 * epsilon ^ 2)
    (hB : |B - (1 - 1/(D*v))| ≤ 64 * epsilon ^ 2)
    (hBp : |Bp - 1/(D*v^2)| ≤ 64 * epsilon ^ 2)
    (hU : |U - 1| ≤ 64 * epsilon) (hV : |V - x| ≤ 64 * epsilon)
    (hVp : |Vp| ≤ 64 * epsilon) :
    |Ap * U + (B+v*Bp) * V + v*B*Vp - (x-1)| ≤ 4000 * epsilon := by
  have hvp : 0 < v := (by norm_num : (0 : ℝ) < 3/4).trans_le hv.1
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 7/8).trans hx.1
  have hvabs : |v| ≤ 2 := by rw [abs_of_pos hvp]; linarith [hv.2]
  have hUabs : |U| ≤ 2 := by
    have h := abs_le.mp hU
    norm_num [epsilon] at h
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hVabs : |V| ≤ 2 := by
    have h := abs_le.mp hV
    norm_num [epsilon] at h
    exact abs_le.mpr ⟨by linarith [h.1, hx.1], by linarith [h.2, hx.2]⟩
  have hB0 : |1 - 1/(D*v)| ≤ 1 := by
    have hl : 0 ≤ 1/(D*v) := by positivity
    have hh : 1/(D*v) ≤ 2 := (div_le_iff₀ (mul_pos hDp hvp)).2 (by
      have := mul_le_mul hD hv.1 (by norm_num) hDp.le
      linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hBabs : |B| ≤ 2 := by
    calc
      _ = |(B - (1-1/(D*v))) + (1-1/(D*v))| := by
        congr 1
        ring
      _ ≤ |B - (1-1/(D*v))| + |1-1/(D*v)| := abs_add_le _ _
      _ ≤ _ := (add_le_add hB hB0).trans (by norm_num [epsilon])
  have hid : B+v*Bp - 1 = (B-(1-1/(D*v))) + v*(Bp-1/(D*v^2)) := by
    field_simp [hDp.ne', hvp.ne']
    <;> ring
  have hDodd : |B+v*Bp-1| ≤ 192*epsilon^2 := by
    rw [hid]
    have hh : |v * (Bp - 1/(D*v^2))| ≤ 128 * epsilon^2 := by
      rw [abs_mul]
      have hh := mul_le_mul hvabs hBp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [hh]
    exact (abs_add_le _ _).trans ((add_le_add hB hh).trans_eq (by ring))
  have h₁ : |(Ap+1)*U| ≤ 128*epsilon^2 := by
    rw [abs_mul]
    have hh := mul_le_mul hA hUabs (abs_nonneg _) (by positivity : 0 ≤ 64*epsilon^2)
    nlinarith only [hh]
  have h₂ : |(B+v*Bp-1)*V| ≤ 384*epsilon^2 := by
    rw [abs_mul]
    have hh := mul_le_mul hDodd hVabs (abs_nonneg _) (by positivity : 0 ≤ 192*epsilon^2)
    nlinarith only [hh]
  have h₃ : |v*B*Vp| ≤ 256*epsilon := by
    rw [abs_mul, abs_mul]
    have hVB : |v| * |B| ≤ 4 := by
      have hh := mul_le_mul hvabs hBabs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [hh]
    have hh := mul_le_mul hVB hVp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith only [hh]
  have hrewrite : Ap*U+(B+v*Bp)*V+v*B*Vp-(x-1) =
      ((Ap+1)*U - (U-1)) + (((B+v*Bp-1)*V)+(V-x)) + v*B*Vp := by ring
  have hsub : |(Ap+1)*U - (U-1)| ≤ |(Ap+1)*U| + |U-1| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((Ap+1)*U) (-(U-1))
  have heven := hsub.trans (add_le_add h₁ hU)
  have hodd : |((B+v*Bp-1)*V)+(V-x)| ≤ 384*epsilon^2 + 64*epsilon :=
    (abs_add_le _ _).trans (add_le_add h₂ hV)
  rw [hrewrite]
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add heven hodd)) h₃)).trans (by norm_num [epsilon])

end
end SPR.General.WideBoxes
