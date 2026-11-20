import SPR.General.LowEndAlgebra

/-!
# Low-end propagation of a finite failure certificate

We implement G13's slow extension. An extra positive-frequency row near
zero cancels the shifted constant moment. A Vandermonde correction at the
old nodes repairs the other moments exactly while preserving the strictly
negative reciprocal moment.
-/
namespace SPR.General
open Polynomial Complex Matrix Set Filter
open scoped Topology

noncomputable section

private theorem exists_pos_of_eventually {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, p x) :
    ∃ x > 0, p x := by
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε / 2, by positivity, hsub ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

private theorem continuous_moment (a : ℝ[X]) (j : ℕ) :
    Continuous (fun x : ℝ ↦ moment a x j) := by
  have ha : Continuous (Segment.value a) := a.continuous_eval₂ _
  have hz : Continuous axis := by unfold axis; fun_prop
  unfold moment momentValue
  fun_prop

set_option maxHeartbeats 2000000 in
-- The certificate checks feasibility and cancellation at every old and new node.
/-- A slow extension of a stable box carrying a lower certificate carries
a new lower certificate at the next order. The box may depend on the certificate. -/
theorem LowerCertificate.next {d : ℕ} (hd : 2 ≤ d) (D : LowerCertificate d) :
    Nonempty (LowerCertificate (d + 1)) := by
  obtain ⟨J, hJstable, _, hJ⟩ := D.box.exists_rational_outer D.stable
  obtain ⟨ε, hε, hStable⟩ := J.stable_slow hJstable
  let a (i : Fin (d + 2)) : Fin d → ℝ := fun j ↦ (D.source i).coeff j
  have ha (i : Fin (d + 2)) : monicPoly (a i) = D.source i :=
    (eq_monicPoly_of_monic (D.member i).1 (D.member i).2.1).symm
  have hi (i : Fin (d + 2)) : a i ∈ J.coefficientInterior :=
    fun j ↦ ⟨(hJ j).1.trans_le ((D.member i).2.2 j).1,
      ((D.member i).2.2 j).2.trans_lt (hJ j).2⟩
  let w := D.frequency
  let z (i : Fin (d + 2)) := axis (w i)
  let v (i : Fin (d + 2)) := Segment.value (D.source i) (z i)
  let β (i : Fin (d + 2)) := D.weight i / (w i) ^ 2
  have hw (i : Fin (d + 2)) : 0 < w i := D.frequency_pos i
  have hβ (i : Fin (d + 2)) : 0 < β i := div_pos (D.weight_pos i) (pow_pos (hw i) 2)
  have hβeq (i : Fin (d + 2)) : β i * (w i) ^ 2 = D.weight i :=
    div_mul_cancel₀ _ (pow_ne_zero _ (hw i).ne')
  let c := -(∑ i, D.weight i * lowerMoment (D.source i) (w i))
  have hc : 0 < c := neg_pos.mpr D.lower_negative
  let a₀ := D.source 0
  let v₀ := a₀.eval 0
  have hv₀ : 0 < v₀ :=
    Hurwitz.eval_pos (D.stable _ (D.member 0))
      (by simp [(D.member 0).1.leadingCoeff]) le_rfl
  let L := ∑ i, β i * (-(v i).re)
  let aδ (δ : ℝ) (i : Fin (d + 2)) := adjust hd (a i) 0 (δ / (w i) ^ 2)
  have hδinterior : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i, aδ δ i ∈ J.coefficientInterior := by
    apply eventually_all.mpr
    intro i
    have ht : Continuous (fun δ ↦ aδ δ i) :=
      continuous_adjust hd (a i) continuous_const (by fun_prop)
    apply ht.continuousAt.eventually_mem
    apply J.open_coefficientInterior.mem_nhds
    simpa [aδ] using hi i
  have hδupper : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < ε ∧ δ * (|L| + 1) < c * v₀ :=
    (continuous_id.continuousAt.eventually_lt continuous_const.continuousAt hε).and
      ((show Continuous (fun δ : ℝ ↦ δ * (|L| + 1)) by fun_prop).continuousAt.eventually_lt
        continuous_const.continuousAt (by simp [hc, hv₀]))
  obtain ⟨δ, hδ, hδa, hδε, hδL⟩ := exists_pos_of_eventually (hδinterior.and hδupper)
  have hstart : L + (c / δ) * (-v₀) < 0 := by
    have h : |L| + 1 < (c * v₀) / δ := (lt_div_iff₀ hδ).2 (by simpa [mul_comm] using hδL)
    rw [show c * v₀ / δ = (c / δ) * v₀ by ring] at h
    linarith [le_abs_self L, h]
  let A₀ := X * a₀ + C δ
  have hA₀ : (J.slow δ).Contains A₀ :=
    J.contains_slow ⟨(D.member 0).1, (D.member 0).2.1,
      fun j ↦ ⟨(hi 0 j).1.le, (hi 0 j).2.le⟩⟩ δ
  let φ (x : ℝ) (j : Fin (d + 2)) := moment A₀ x j
  have hφ (j : Fin (d + 2)) : Continuous (fun x ↦ φ x j) := continuous_moment _ _
  have hφzero (j : Fin (d + 2)) : φ 0 j = if j = 0 then δ else 0 := by
    have hvzero : Segment.value A₀ (axis 0) = (δ : ℂ) := by simp [A₀, Segment.value, axis]
    by_cases hj : j = 0
    · subst j
      simp [φ, moment, momentValue, hvzero]
    · have hj' : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [φ, moment, momentValue, axis, hj, zero_pow hj']
  let μ (x : ℝ) := c / φ x 0
  have hφ0 : φ 0 0 = δ := by simp [hφzero]
  have hμ : ContinuousAt μ 0 :=
    continuous_const.continuousAt.div (hφ 0).continuousAt (hφ0 ▸ hδ.ne')
  let target (x : ℝ) (j : Fin (d + 2)) := if j = 0 then 0 else -μ x * φ x j
  have hTarget0 : target 0 = 0 := by
    funext j
    by_cases hj : j = 0 <;> simp [target, hj, hφzero]
  have hTarget : ContinuousAt target 0 := by
    apply continuousAt_pi.mpr
    intro j
    by_cases hj : j = 0
    · simpa [target, hj] using (continuousAt_const (y := (0 : ℝ)) (x := (0 : ℝ)))
    · simpa [target, hj] using (hμ.mul (hφ j).continuousAt).neg
  let dv (x : ℝ) (i : Fin (d + 2)) := correction z β (target x) i
  have hdv0 (i : Fin (d + 2)) : dv 0 i = 0 := by
    simp [dv, hTarget0, correction_zero]
  have hdv (i : Fin (d + 2)) : ContinuousAt (fun x ↦ dv x i) 0 :=
    (continuous_correction z β i).continuousAt.comp hTarget
  let trial (x : ℝ) (i : Fin (d + 2)) :=
    adjust hd (aδ δ i) ((dv x i).im / w i) (-(dv x i).re / (w i) ^ 2)
  have hInside : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i, trial x i ∈ J.coefficientInterior := by
    apply eventually_all.mpr
    intro i
    have ht : ContinuousAt (fun x ↦ trial x i) 0 := continuousAt_adjust hd (aδ δ i)
      ((Complex.continuous_im.continuousAt.comp (hdv i)).div_const _)
      ((Complex.continuous_re.continuousAt.comp (hdv i)).neg.div_const _)
    apply ht.eventually_mem
    apply J.open_coefficientInterior.mem_nhds
    simpa [trial, hdv0] using hδa i
  let A (x : ℝ) (i : Fin (d + 2)) : ℝ[X] := X * monicPoly (trial x i) + C δ
  have hAvalue (x : ℝ) (i : Fin (d + 2)) :
      Segment.value (A x i) (z i) = z i * v i + dv x i := by
    simp only [A, trial, aδ, z]
    rw [value_change_after_shift hd _ _ (hw i).ne',
      value_cancel_constant hd _ _ (hw i).ne', ha]
  let score (x : ℝ) : ℝ :=
    (∑ i, β i * ((z i)⁻¹ * star (z i * v i + dv x i)).re) +
      μ x * (-(Segment.value a₀ (axis x)).re)
  have hScore : ContinuousAt score 0 := by
    have ha : Continuous (Segment.value a₀) := a₀.continuous_eval₂ _
    have hz : Continuous axis := by unfold axis; fun_prop
    have hd' : ∀ i, ContinuousAt (fun x ↦ dv x i) 0 := hdv
    dsimp [score]
    fun_prop
  have hScore0 : score 0 < 0 := by
    have hv0 : (Segment.value a₀ (axis 0)).re = v₀ := by
      simp [axis, Segment.value, eval₂_at_zero, v₀, coeff_zero_eq_eval_zero]
    simpa only [score, hdv0, add_zero, z, lower_shift (hw _).ne', μ, hφ0, hv0, L] using hstart
  have hSmall : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i, x < w i :=
    eventually_all.mpr fun i ↦
      continuous_id.continuousAt.eventually_lt continuous_const.continuousAt (hw i)
  have hφpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < φ x 0 :=
    continuous_const.continuousAt.eventually_lt (hφ 0).continuousAt (hφ0 ▸ hδ)
  obtain ⟨x, hx, hxInside, hxsmall, hxφ, hxScore⟩ := exists_pos_of_eventually
    (hInside.and (hSmall.and (hφpos.and (hScore.eventually_lt continuous_const.continuousAt
      hScore0))))
  have hμpos : 0 < μ x := div_pos hc hxφ
  refine ⟨⟨J.slow δ, hStable δ ⟨hδ, hδε⟩, Fin.cons A₀ (A x), ?_,
    Fin.cons x w, ?_, Fin.cases hx hw, Fin.cons (μ x) β, Fin.cases hμpos hβ, ?_, ?_⟩⟩
  · intro i
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hA₀
    | succ k =>
      simp only [Fin.cons_succ]
      change (J.slow δ).Contains (X * monicPoly (trial x k) + C δ)
      apply J.contains_slow
      exact J.contains_monicPoly (trial x k)
        (fun j ↦ ⟨(hxInside k j).1.le, (hxInside k j).2.le⟩)
  · intro i j hij
    induction i using Fin.cases <;> induction j using Fin.cases
    · rfl
    · exact False.elim ((hxsmall _).ne hij)
    · exact False.elim ((hxsmall _).ne hij.symm)
    · exact congrArg Fin.succ (D.distinct hij)
  · intro j
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hCorr := correction_moments (axis_injective.comp D.distinct)
      (fun i ↦ (hβ i).ne') (target x) j
    change μ x * φ x j + ∑ i, β i * moment (A x i) (w i) j = 0
    change μ x * φ x j + (∑ i, β i * momentValue (z i)
      (Segment.value (A x i) (z i)) j) = 0
    simp only [hAvalue, moment_add_value, mul_add, Finset.sum_add_distrib]
    change μ x * φ x j + ((∑ i, β i * momentValue (z i) (z i * v i) j) +
      ∑ i, β i * momentValue (z i) (dv x i) j) = 0
    rw [show (∑ i, β i * momentValue (z i) (dv x i) j) = target x j from hCorr]
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, z, moment_shift_zero (hw _).ne', ← mul_assoc, hβeq]
      change μ x * φ x 0 + ((∑ i, D.weight i *
        lowerMoment (D.source i) (w i)) + target x 0) = 0
      have hc' : ∑ i, D.weight i * lowerMoment (D.source i) (w i) = -c := by
        simp [c]
      rw [hc']
      simp [target, μ, div_mul_cancel₀ _ hxφ.ne']
    | succ j =>
      simp only [Fin.val_succ, z, moment_shift_succ, ← mul_assoc, hβeq]
      change μ x * φ x j.succ + ((∑ i, D.weight i * moment (D.source i) (w i) j) +
        target x j.succ) = 0
      rw [D.zero_moments]
      simp [target]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change μ x * lowerMoment (X * a₀ + C δ) x + (∑ i, β i *
      ((z i)⁻¹ * star (Segment.value (A x i) (z i))).re) < 0
    rw [lower_slow hx.ne' a₀ δ, add_comm]
    simpa only [score, hAvalue] using hxScore

/-- Every finite order above a lower seed has a failed original box. -/
theorem lower_failure_tail {d n : ℕ} (hd : 2 ≤ d) (hn : d ≤ n)
    (hseed : Nonempty (LowerCertificate d)) : ¬ P n := by
  have h : Nonempty (LowerCertificate n) := by
    induction n, hn using Nat.le_induction with
    | base => exact hseed
    | succ k hdk hk =>
      obtain ⟨D⟩ := hk
      exact D.next (hd.trans hdk)
  exact h.elim LowerCertificate.not_P

end
end SPR.General
