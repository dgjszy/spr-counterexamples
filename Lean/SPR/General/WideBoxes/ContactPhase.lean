import SPR.General.WideBoxes.ParityBlocks
import SPR.Polytope.DegreeLift.Derivative
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The sign of the odd block at a real contact

Rotation by an imaginary power preserves the real part of the
logarithmic derivative on the axis. At a real zero of the rotated
value, a negative real derivative in frequency forces a positive
imaginary component.
-/
namespace SPR.General.WideBoxes

open Complex Polynomial

noncomputable section

/-- At a downward real crossing of a rotated Hurwitz polynomial the
imaginary component points strictly upwards. -/
theorem rotated_contact_im_pos {a : ℝ[X]} (ha : IsHurwitz a) (hn : 1 ≤ a.natDegree)
    (i : ℕ) {w d : ℝ} (hw : w ≠ 0)
    (hzero : (rotatedValue a i w).re = 0)
    (hd : HasDerivAt (fun x : ℝ ↦ (rotatedValue a i x).re) d w) (hdneg : d < 0) :
    0 < (rotatedValue a i w).im := by
  let P := a.map (algebraMap ℝ ℂ)
  let z := axis w
  let F (x : ℂ) := P.eval x * x ^ (-(i : ℤ))
  let L := P.derivative.eval z / P.eval z - (i : ℂ) / z
  have hz : z ≠ 0 := axis_ne_zero hw
  have hPz : P.eval z ≠ 0 := by
    simpa [P, z, Segment.value, eval_map, axis] using
      (Segment.value_ne_zero ha (z := Complex.I * (w : ℂ)) (by simp))
  have hFeq (x : ℝ) : F (axis x) = rotatedValue a i x := by
    simp [F, P, rotatedValue, Segment.value, eval_map, zpow_neg, div_eq_mul_inv]
  have hL : 0 < L.re := by
    have hfirst := SPR.Polytope.DegreeLift.derivative_spr ha hn w
    have hsecond : ((i : ℂ) / z).re = 0 := by
      simp [z, axis, Complex.div_re, Complex.mul_re]
    unfold L
    rw [Complex.sub_re, hsecond, sub_zero]
    simpa [P, z, axis, Segment.FrequencySPR, Segment.value, eval_map, derivative_map] using hfirst
  have hF : HasDerivAt F (F z * L) z := by
    have h := (P.hasDerivAt z).mul (hasDerivAt_zpow (-(i : ℤ)) z (Or.inl hz))
    convert h using 1
    dsimp [F, L]
    rw [zpow_sub₀ hz]
    push_cast
    rw [zpow_one]
    field_simp
    <;> ring
  have hAxis : HasDerivAt (fun x : ℂ ↦ Complex.I * x) Complex.I (w : ℂ) := by
    simpa using (hasDerivAt_id (w : ℂ)).const_mul Complex.I
  have hComp : HasDerivAt (fun x : ℝ ↦ F (axis x)) (F z * L * Complex.I) w := by
    simpa only [axis, Function.comp_apply] using (hF.comp (w : ℂ) hAxis).comp_ofReal
  have hReal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt w hComp
  have hReal' : HasDerivAt (fun x : ℝ ↦ (rotatedValue a i x).re)
      ((F z * L * Complex.I).re) w := by
    simpa only [Function.comp_apply, Complex.reCLM_apply, hFeq] using hReal
  have hD := hd.unique hReal'
  have hcalc : (F z * L * Complex.I).re = -((rotatedValue a i w).im * L.re) := by
    change (F (axis w) * L * Complex.I).re = _
    rw [hFeq]
    simp [Complex.mul_re, Complex.mul_im, hzero]
  rw [hcalc] at hD
  exact pos_of_mul_pos_left (by linarith : 0 < (rotatedValue a i w).im * L.re) hL.le

end
end SPR.General.WideBoxes
