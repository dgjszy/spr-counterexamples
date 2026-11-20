import SPR.General.Moments

/-!
# Weak boundary ratios and interior positivity

A proper rational function with a Hurwitz denominator tends to its
top-coefficient ratio at infinity. Phragmén–Lindelöf applied to the
exponential of its negative real part gives the needed half-plane bound.
A nonzero real numerator makes that bound strict in the open half-plane.
-/
namespace SPR.General
open Polynomial Complex Set Filter Bornology
open scoped Topology Asymptotics

noncomputable section

/-- A real-coefficient polynomial commutes with conjugation on evaluation. -/
theorem value_conj (a : ℝ[X]) (s : ℂ) :
    Segment.value a (star s) = star (Segment.value a s) := by
  have hh : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext x
    simp [Complex.coe_algebraMap]
  unfold Segment.value
  change a.eval₂ (algebraMap ℝ ℂ) ((starRingEnd ℂ) s) =
    (starRingEnd ℂ) (a.eval₂ (algebraMap ℝ ℂ) s)
  rw [hom_eval₂, hh]

theorem ratioRe_neg (a b : ℝ[X]) (w : ℝ) : ratioRe a b (-w) = ratioRe a b w := by
  change (Segment.value b (axis (-w)) / Segment.value a (axis (-w))).re =
    (Segment.value b (axis w) / Segment.value a (axis w)).re
  rw [show axis (-w) = star (axis w) by simp [axis], value_conj, value_conj, ← star_div₀]
  exact conj_re _

/-- Weak inequalities at positive frequencies give the whole finite axis. -/
theorem weak_ratio_all_frequencies {a b : ℝ[X]} (hs : IsHurwitz a)
    (hw : ∀ w : ℝ, 0 < w → 0 ≤ ratioRe a b w) :
    ∀ w : ℝ, 0 ≤ ratioRe a b w := by
  have haxis : Continuous axis := by unfold axis; fun_prop
  have hcont : Continuous (ratioRe a b) := by
    change Continuous (fun w ↦ (Segment.value b (axis w) / Segment.value a (axis w)).re)
    exact Complex.continuous_re.comp (((b.continuous_eval₂ _).comp haxis).div
      ((a.continuous_eval₂ _).comp haxis) (fun w ↦ Segment.value_ne_zero hs (by simp [axis])))
  intro w
  rcases lt_trichotomy w 0 with h | rfl | h
  · rw [← ratioRe_neg]
    exact hw _ (neg_pos.mpr h)
  · refine ge_of_tendsto (hcont.continuousAt.continuousWithinAt (s := Ioi 0)) ?_
    exact Filter.Eventually.mono self_mem_nhdsWithin (fun x hx ↦ hw x hx)
  · exact hw w h

/-- Proper ratios have a finite, direction-independent limit at infinity. -/
theorem ratio_tendsto_cobounded {n : ℕ} {a b : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hb : b.natDegree ≤ n) :
    Tendsto (fun s : ℂ ↦ Segment.value b s / Segment.value a s) (cobounded ℂ)
      (𝓝 (b.coeff n : ℂ)) := by
  have hv (p : ℝ[X]) : Segment.value (p.reflect n) 0 = (p.coeff n : ℂ) := by
    simp [Segment.value, eval₂_at_zero, coeff_reflect]
  have ha1 : a.coeff n = 1 := (congrArg a.coeff hd.symm).trans ha
  have hc : ContinuousAt (fun w : ℂ ↦ Segment.value (b.reflect n) w /
      Segment.value (a.reflect n) w) 0 :=
    ((b.reflect n).continuous_eval₂ _).continuousAt.div
      ((a.reflect n).continuous_eval₂ _).continuousAt (by simp [hv, ha1])
  have hT := hc.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ))
  rw [hv b, hv a, ha1, ofReal_one, div_one] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with s hs
  have hsz : s ≠ 0 := by rintro rfl; norm_num at hs
  letI := invertibleOfNonzero hsz
  have hrev (p : ℝ[X]) (hp : p.natDegree ≤ n) :
      Segment.value (p.reflect n) s⁻¹ * s ^ n = Segment.value p s := by
    simpa [Segment.value, invOf_eq_inv] using
      eval₂_reflect_mul_pow (algebraMap ℝ ℂ) s n p hp
  change Segment.value (b.reflect n) s⁻¹ / Segment.value (a.reflect n) s⁻¹ =
    Segment.value b s / Segment.value a s
  rw [← hrev b hb, ← hrev a hd.le, mul_div_mul_right _ _ (pow_ne_zero _ hsz)]

/-- For a proper weak ratio, the admissible top coefficient is nonnegative. -/
theorem weak_top_nonneg {n : ℕ} {a b : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hb : b.natDegree ≤ n)
    (hw : ∀ w : ℝ, 0 < w → 0 ≤ ratioRe a b w) : 0 ≤ b.coeff n := by
  have haxis : Tendsto axis atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa [axis, norm_mul] using tendsto_abs_atTop_atTop
  have hT := Complex.continuous_re.continuousAt.tendsto.comp
    ((ratio_tendsto_cobounded ha hd hb).comp haxis)
  change Tendsto (ratioRe a b) atTop (𝓝 ((b.coeff n : ℂ).re)) at hT
  exact ge_of_tendsto hT ((eventually_gt_atTop (0 : ℝ)).mono (fun w hw' ↦ hw w hw'))

set_option maxHeartbeats 1100000 in
-- Two applications of the maximum-modulus principle use the proper-ratio limit.
/-- Boundary weak positivity for a nonzero proper real ratio yields strict
positivity at every point in the open right half-plane. -/
theorem weak_ratio_interior {n : ℕ} {a b : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hs : IsHurwitz a) (hb : b.natDegree ≤ n) (hb0 : b ≠ 0)
    (hw : ∀ w : ℝ, 0 ≤ ratioRe a b w) {s : ℂ} (hsRe : 0 < s.re) :
    0 < (Segment.value b s / Segment.value a s).re := by
  let U := {z : ℂ | 0 < z.re}
  let F (z : ℂ) := Segment.value b z / Segment.value a z
  let g (z : ℂ) := Complex.exp (-F z)
  have hval (p : ℝ[X]) : Differentiable ℂ (Segment.value p) := by
    simpa [Segment.value, eval_map] using (p.map (algebraMap ℝ ℂ)).differentiable
  have hDiff : DiffContOnCl ℂ g U := by
    apply DifferentiableOn.diffContOnCl
    rw [show closure U = {z : ℂ | 0 ≤ z.re} from closure_setOf_lt_re 0]
    have hF : DifferentiableOn ℂ F {z : ℂ | 0 ≤ z.re} :=
      (hval b).differentiableOn.div (hval a).differentiableOn
        (fun _ hz ↦ Segment.value_ne_zero hs hz)
    exact hF.neg.cexp
  have hNorm (z : ℂ) : ‖g z‖ = Real.exp (-(F z).re) := by
    change ‖Complex.exp (-F z)‖ = _
    rw [norm_exp, neg_re]
  have hT : Tendsto (fun z : ℂ ↦ ‖g z‖) (cobounded ℂ)
      (𝓝 (Real.exp (-(b.coeff n)))) := by
    have hC : Continuous (fun z : ℂ ↦ ‖Complex.exp (-z)‖) := by fun_prop
    have h := hC.continuousAt.tendsto.comp (ratio_tendsto_cobounded ha hd hb)
    simpa [Function.comp_def, Complex.norm_exp, F, g] using h
  have hGrowth : ∃ c < (2 : ℝ), ∃ B,
      g =O[cobounded ℂ ⊓ 𝓟 U] fun z ↦ Real.exp (B * ‖z‖ ^ c) := by
    refine ⟨1, by norm_num, 0, Asymptotics.IsBigO.of_bound (Real.exp (-(b.coeff n)) + 1) ?_⟩
    have hh := hT.eventually (gt_mem_nhds (lt_add_one (Real.exp (-(b.coeff n)))))
    filter_upwards [hh.filter_mono (inf_le_left : cobounded ℂ ⊓ 𝓟 U ≤ cobounded ℂ)] with z hz
    simpa using hz.le
  have hReal : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ ↦ ‖g (x : ℂ)‖ :=
    (hT.comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)).isBoundedUnder_le
  have hAxis (w : ℝ) : ‖g ((w : ℂ) * I)‖ ≤ 1 := by
    rw [hNorm, Real.exp_le_one_iff, neg_nonpos, mul_comm]
    exact hw w
  have hBound (z : ℂ) (hz : 0 ≤ z.re) : ‖g z‖ ≤ 1 :=
    PhragmenLindelof.right_half_plane_of_bounded_on_real hDiff hGrowth hReal hAxis hz
  have hNonneg (z : ℂ) (hz : 0 ≤ z.re) : 0 ≤ (F z).re := by
    have hh := hBound z hz
    rw [hNorm, Real.exp_le_one_iff, neg_nonpos] at hh
    exact hh
  change 0 < (F s).re
  by_contra! hzero
  have hs0 : (F s).re = 0 := le_antisymm hzero (hNonneg s hsRe.le)
  have hNs : ‖g s‖ = 1 := by simp [hNorm, hs0]
  have hMax : IsMaxOn (norm ∘ g) U s := by
    intro z hz
    change ‖g z‖ ≤ ‖g s‖
    rw [hNs]
    exact hBound z (le_of_lt hz)
  have hEq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_halfSpace_re_gt 0).isPreconnected (isOpen_lt continuous_const Complex.continuous_re)
    hDiff.differentiableOn hsRe hMax
  apply hb0
  apply b.eq_zero_of_infinite_isRoot
  refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
  intro x hx
  have hX := hEq (show (x : ℂ) ∈ U by simpa using hx)
  change ‖g (x : ℂ)‖ = ‖g s‖ at hX
  rw [hNs, hNorm, ← Real.exp_zero] at hX
  have hX0 := neg_eq_zero.mp (Real.exp_injective hX)
  have hvalue (p : ℝ[X]) : Segment.value p (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
    change p.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) x) = _
    rw [eval₂_at_apply]
    rfl
  have hx' : F (x : ℂ) = ((b.eval x / a.eval x : ℝ) : ℂ) := by
    simp [F, hvalue]
  rw [hx', ofReal_re] at hX0
  exact (div_eq_zero_iff.mp hX0).resolve_right (Hurwitz.eval_pos hs
    (by simp [ha.leadingCoeff]) (le_of_lt hx)).ne'

end
end SPR.General
