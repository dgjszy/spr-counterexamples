import SPR.General.Moments
import SPR.General.StableBoxes

/-!
# Finite-node algebra for the slow extension

The old axes are shifted by multiplication by `X`. Independent constant
and linear coefficients in the old source let us prescribe any small
change to the new complex evaluation at a nonzero frequency.
-/
namespace SPR.General
open Polynomial Complex Set Filter
open scoped Topology

noncomputable section

theorem axis_pow_two (w : ℝ) : axis w ^ 2 = -((w ^ 2 : ℝ) : ℂ) := by
  simp [axis, mul_pow, I_sq]

theorem star_axis (w : ℝ) : star (axis w) = -axis w := by
  simp [axis]

theorem axis_mul_star (w : ℝ) : axis w * star (axis w) = ((w ^ 2 : ℝ) : ℂ) := by
  rw [star_axis, mul_neg, ← pow_two, axis_pow_two, neg_neg]

theorem moment_shift_succ (w : ℝ) (v : ℂ) (j : ℕ) :
    momentValue (axis w) (axis w * v) (j + 1) = w ^ 2 * momentValue (axis w) v j := by
  unfold momentValue
  rw [star_mul, pow_succ, show axis w ^ j * axis w * (star v * star (axis w)) =
    (axis w * star (axis w)) * (axis w ^ j * star v) by ring, axis_mul_star]
  exact Complex.re_ofReal_mul _ _

theorem moment_shift_zero {w : ℝ} (hw : w ≠ 0) (v : ℂ) :
    momentValue (axis w) (axis w * v) 0 = w ^ 2 * ((axis w)⁻¹ * star v).re := by
  unfold momentValue
  have hz := axis_ne_zero hw
  have heq : star (axis w) = ((w ^ 2 : ℝ) : ℂ) * (axis w)⁻¹ := by
    rw [← axis_mul_star]
    field_simp
  rw [pow_zero, one_mul, star_mul, heq]
  rw [← Complex.re_ofReal_mul]
  congr 1
  ring

theorem lower_shift {w : ℝ} (hw : w ≠ 0) (v : ℂ) :
    ((axis w)⁻¹ * star (axis w * v)).re = -v.re := by
  rw [star_mul, star_axis]
  have h : (axis w)⁻¹ * (star v * -axis w) = -star v := by
    field_simp [axis_ne_zero hw]
  rw [h]
  simp

theorem lower_slow {w : ℝ} (hw : w ≠ 0) (a : ℝ[X]) (δ : ℝ) :
    lowerMoment (X * a + C δ) w = -(Segment.value a (axis w)).re := by
  have hv : Segment.value (X * a + C δ) (axis w) =
      axis w * Segment.value a (axis w) + (δ : ℂ) := by simp [Segment.value]
  rw [lowerMoment, hv, star_add, mul_add, Complex.add_re, lower_shift hw]
  have h : ((axis w)⁻¹ * star (δ : ℂ)).re = 0 := by
    simp [axis, Complex.mul_re, Complex.inv_re]
  rw [h, add_zero]

/-- Add changes to the independent constant and linear coordinates. -/
def adjust {n : ℕ} (h : 2 ≤ n) (a : Fin n → ℝ) (u v : ℝ) : Fin n → ℝ :=
  a + Pi.single ⟨0, by omega⟩ u + Pi.single ⟨1, by omega⟩ v

@[simp] theorem adjust_zero {n : ℕ} (h : 2 ≤ n) (a : Fin n → ℝ) : adjust h a 0 0 = a := by
  simp [adjust]

theorem value_adjust {n : ℕ} (h : 2 ≤ n) (a : Fin n → ℝ) (u v : ℝ) (s : ℂ) :
    Segment.value (monicPoly (adjust h a u v)) s =
      Segment.value (monicPoly a) s + (u : ℂ) + (v : ℂ) * s := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  simp only [value_monicPoly, adjust, Pi.add_apply, ofReal_add, add_mul, Finset.sum_add_distrib]
  have hs (i : Fin n) (x : ℝ) : ∑ j : Fin n, ((Pi.single i x : Fin n → ℝ) j : ℂ) * s ^ (j : ℕ) =
      (x : ℂ) * s ^ (i : ℕ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [hs i₀, hs i₁]
  simp [i₀, i₁]
  ring

/-- The coefficient interior of the box, used for independently moving tested sources. -/
def Box.coefficientInterior {n : ℕ} (K : Box n) : Set (Fin n → ℝ) :=
  {a | ∀ j, K.lower j < a j ∧ a j < K.upper j}

theorem Box.open_coefficientInterior {n : ℕ} (K : Box n) : IsOpen K.coefficientInterior := by
  rw [show K.coefficientInterior =
      ⋂ j : Fin n, {a : Fin n → ℝ | K.lower j < a j ∧ a j < K.upper j} by
    ext a
    simp [Box.coefficientInterior]]
  apply isOpen_iInter_of_finite
  intro j
  exact (isOpen_lt continuous_const (continuous_apply j)).inter
    (isOpen_lt (continuous_apply j) continuous_const)

theorem Box.interior_subset {n : ℕ} (K : Box n) : K.coefficientInterior ⊆ K.coefficients :=
  fun _ h ↦ ⟨fun j ↦ (h j).1.le, fun j ↦ (h j).2.le⟩

theorem continuous_adjust {n : ℕ} {α : Type*} [TopologicalSpace α]
    (h : 2 ≤ n) (a : Fin n → ℝ) {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ adjust h a (u x) (v x)) := by
  apply continuous_pi
  intro i
  simp only [adjust, Pi.add_apply, Pi.single_apply]
  split <;> split <;> fun_prop

theorem continuousAt_adjust {n : ℕ} {α : Type*} [TopologicalSpace α]
    (h : 2 ≤ n) (a : Fin n → ℝ) {u v : α → ℝ} {x₀ : α}
    (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀) :
    ContinuousAt (fun x ↦ adjust h a (u x) (v x)) x₀ := by
  have hs := (continuous_adjust h a (u := Prod.fst) (v := Prod.snd)
    continuous_fst continuous_snd).continuousAt (x := (u x₀, v x₀))
  exact ContinuousAt.comp (f := fun x ↦ (u x, v x)) hs (hu.prodMk hv)

/-- Correct the extra constant at an old node by changing the old linear coefficient. -/
theorem value_cancel_constant {n : ℕ} (h : 2 ≤ n) (a : Fin n → ℝ) (δ : ℝ)
    {w : ℝ} (hw : w ≠ 0) :
    Segment.value (X * monicPoly (adjust h a 0 (δ / w^2)) + C δ) (axis w) =
      axis w * Segment.value (monicPoly a) (axis w) := by
  simp only [Segment.value, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coe_algebraMap]
  change axis w * Segment.value (monicPoly (adjust h a 0 (δ / w^2))) (axis w) + (δ : ℂ) = _
  rw [value_adjust, ofReal_zero, add_zero, mul_add]
  have he : axis w * ((δ / w^2 : ℝ) * axis w) = -(δ : ℂ) := by
    rw [mul_left_comm, ← pow_two, axis_pow_two, ← ofReal_neg, ← ofReal_mul, ← ofReal_neg]
    congr 1
    field_simp
  rw [he]
  change axis w * Segment.value (monicPoly a) (axis w) - (δ : ℂ) + (δ : ℂ) =
    axis w * Segment.value (monicPoly a) (axis w)
  exact sub_add_cancel _ _

/-- Real independent adjustments of the old source produce the desired
complex evaluation change in the new denominator. -/
theorem value_change_after_shift {n : ℕ} (h : 2 ≤ n) (a : Fin n → ℝ) (δ : ℝ)
    {w : ℝ} (hw : w ≠ 0) (dv : ℂ) :
    Segment.value (X * monicPoly (adjust h a (dv.im / w) (-dv.re / w ^ 2)) + C δ) (axis w) =
      Segment.value (X * monicPoly a + C δ) (axis w) + dv := by
  simp only [Segment.value, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coe_algebraMap]
  change axis w * Segment.value (monicPoly (adjust h a (dv.im / w) (-dv.re / w ^ 2)))
    (axis w) + (δ : ℂ) = axis w * Segment.value (monicPoly a) (axis w) + δ + dv
  rw [value_adjust, mul_add, mul_add]
  have h₁ : axis w * (dv.im / w : ℝ) = (dv.im : ℂ) * I := by
    rw [axis, mul_assoc, ← ofReal_mul, mul_div_cancel₀ _ hw, mul_comm]
  have h₂ : axis w * ((-dv.re / w ^ 2 : ℝ) * axis w) = (dv.re : ℂ) := by
    rw [mul_left_comm, ← pow_two, axis_pow_two, ← ofReal_neg, ← ofReal_mul]
    congr 1
    field_simp
  have he : axis w * (dv.im / w : ℝ) + axis w * ((-dv.re / w ^ 2 : ℝ) * axis w) = dv := by
    rw [h₁, h₂, add_comm, re_add_im]
  linear_combination he

end
end SPR.General
