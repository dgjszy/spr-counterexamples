import SPR.General.WeakRatio
import SPR.General.LowEndAlgebra
import SPR.Common.CompactPerturbation

/-!
# Strictification inside a stable outer box

This is the interior step used in B18. A small common negative horizontal
translation of each inner denominator lies in the outer box.
Strict right-half-plane positivity then gives a common strict numerator
on the entire finite axis. One uniform perturbation by the top monomial
fixes the degree.
-/
namespace SPR.General
open Polynomial Complex Set Filter
open scoped Topology

noncomputable section

private theorem continuous_taylor_coeff {n : ℕ} (j : Fin n) :
    Continuous (fun x : ℝ × (Fin n → ℝ) ↦ (taylor x.1 (monicPoly x.2)).coeff j) := by
  simp only [monicPoly, map_add, map_sum, finsetSum_coeff, coeff_add, taylor_mul, taylor_C,
    coeff_C_mul]
  simp only [taylor_coeff]
  fun_prop

private theorem value_taylor (a : ℝ[X]) (δ : ℝ) (z : ℂ) :
    Segment.value (taylor δ a) z = Segment.value a (z + (δ : ℂ)) := by
  simp [Segment.value, taylor_apply, eval₂_comp]

private theorem exists_shift_into_outer {n : ℕ} (K J : Box n)
    (h : ∀ j, J.lower j < K.lower j ∧ K.upper j < J.upper j) :
    ∃ δ > (0 : ℝ), ∀ a, K.Contains a → J.Contains (taylor (-δ) a) := by
  let f (x : ℝ × (Fin n → ℝ)) (j : Fin n) := (taylor x.1 (monicPoly x.2)).coeff j
  have hf : Continuous f := continuous_pi fun j ↦ continuous_taylor_coeff j
  have ho : IsOpen {δ : ℝ | ∀ a ∈ K.coefficients, f (δ, a) ∈ J.coefficientInterior} :=
    isOpen_universal_compact K.isCompact_coefficients (J.open_coefficientInterior.preimage hf)
  have h0 : (0 : ℝ) ∈ {δ : ℝ | ∀ a ∈ K.coefficients, f (δ, a) ∈ J.coefficientInterior} := by
    intro a ha j
    change J.lower j < (taylor 0 (monicPoly a)).coeff j ∧
      (taylor 0 (monicPoly a)).coeff j < J.upper j
    rw [taylor_zero, coeff_monicPoly]
    exact ⟨(h j).1.trans_le (ha.1 j), (ha.2 j).trans_lt (h j).2⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  have hr2 : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
    linarith
  refine ⟨r / 2, by positivity, fun a ha ↦ ?_⟩
  refine ⟨by simpa [Monic, leadingCoeff_taylor] using ha.1, by simpa using ha.2.1, ?_⟩
  let c : Fin n → ℝ := fun j ↦ a.coeff j
  have hc : c ∈ K.coefficients := ⟨fun j ↦ (ha.2.2 j).1, fun j ↦ (ha.2.2 j).2⟩
  have hI := hball hr2 c hc
  intro j
  have hj := hI j
  change J.lower j < (taylor (-(r / 2)) (monicPoly c)).coeff j ∧
    (taylor (-(r / 2)) (monicPoly c)).coeff j < J.upper j at hj
  rw [← eq_monicPoly_of_monic ha.1 ha.2.1] at hj
  exact ⟨hj.1.le, hj.2.le⟩

private theorem reverseValue_zero {n : ℕ} (a : Fin n → ℝ) : reverseValue a 0 = 1 := by
  simp only [reverseValue, zero_pow (Nat.sub_ne_zero_of_lt (Fin.isLt _)), mul_zero,
    Finset.sum_const_zero, add_zero]

/-- The monomial of top degree has a uniformly positive ratio at large
absolute frequencies over an ordinary bounded box. -/
private theorem exists_monomial_tail {n : ℕ} (K : Box n) :
    ∃ R > (0 : ℝ), ∀ a, K.Contains a → ∀ w, R ≤ |w| → 0 < ratioRe a (X ^ n) w := by
  have ho : IsOpen {z : ℂ | ∀ a ∈ K.coefficients, 0 < (reverseValue a z).re} :=
    isOpen_universal_compact K.isCompact_coefficients
      (isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_reverseValue.comp continuous_swap)))
  have h0 : (0 : ℂ) ∈ {z : ℂ | ∀ a ∈ K.coefficients, 0 < (reverseValue a z).re} := by
    intro a _
    simp [reverseValue_zero]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨1 + 1 / r, by positivity, fun a ha w hw ↦ ?_⟩
  have hwabs : 0 < |w| := (by positivity : 0 < 1 + 1 / r).trans_le hw
  let s := axis w
  have hs : s ≠ 0 := axis_ne_zero (abs_pos.mp hwabs)
  have hnorm : ‖s‖ = |w| := by simp [s, axis]
  have hlarge : 1 < r * |w| := by
    have hmul := mul_le_mul_of_nonneg_left hw hr.le
    rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne'] at hmul
    linarith
  have hsball : s⁻¹ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv, hnorm, ← one_div, div_lt_iff₀ hwabs]
    exact hlarge
  let c : Fin n → ℝ := fun j ↦ a.coeff j
  have hc : c ∈ K.coefficients := ⟨fun j ↦ (ha.2.2 j).1, fun j ↦ (ha.2.2 j).2⟩
  have hv : 0 < (reverseValue c s⁻¹).re := hball hsball c hc
  have hval : Segment.value a s = s ^ n * reverseValue c s⁻¹ := by
    rw [eq_monicPoly_of_monic ha.1 ha.2.1, value_eq_reverseValue _ hs]
  have hvne : reverseValue c s⁻¹ ≠ 0 := by
    intro h
    simp [h] at hv
  change 0 < (Segment.value (X ^ n) s / Segment.value a s).re
  have hx : Segment.value (X ^ n : ℝ[X]) s = s ^ n := by simp [Segment.value]
  rw [hx, hval, div_mul_eq_div_div, div_self (pow_ne_zero _ hs), one_div, Complex.inv_re]
  exact div_pos hv (normSq_pos.mpr hvne)

private theorem continuous_pairing_coefficients {n : ℕ} (b : ℝ[X]) :
    Continuous (fun x : (Fin n → ℝ) × ℝ ↦ Segment.pairing (monicPoly x.1) b x.2) := by
  have hb : Continuous (Segment.value b) := b.continuous_eval₂ _
  have haxis : Continuous axis := by unfold axis; fun_prop
  change Continuous (fun x : (Fin n → ℝ) × ℝ ↦
    (Segment.value b (axis x.2) * star (Segment.value (monicPoly x.1) (axis x.2))).re)
  exact Complex.continuous_re.comp ((hb.comp (haxis.comp continuous_snd)).mul
    (continuous_monic_value.comp (continuous_fst.prodMk (haxis.comp continuous_snd))).star)

private theorem pairing_add_monomial {n : ℕ} (a b : ℝ[X]) (δ w : ℝ) :
    Segment.pairing a (b + C δ * X ^ n) w =
      Segment.pairing a b w + δ * Segment.pairing a (X ^ n) w := by
  simp only [Segment.pairing, Segment.value, eval₂_add, eval₂_mul, eval₂_C, coe_algebraMap,
    mul_assoc, add_mul, Complex.add_re, Complex.re_ofReal_mul]

/-- A nonzero common weak numerator on a stable outer box gives an exact-degree
strict numerator for any stable box strictly inside its coefficient intervals. -/
theorem strictify_inside_outer {n : ℕ} (K J : Box n) (hK : K.Stable) (hJ : J.Stable)
    (h : ∀ j, J.lower j < K.lower j ∧ K.upper j < J.upper j)
    (b : ℝ[X]) (hb0 : b ≠ 0) (hb : b.natDegree ≤ n)
    (hw : ∀ a, J.Contains a → ∀ w, 0 < w → 0 ≤ ratioRe a b w) :
    ∃ B : ℝ[X], B.natDegree = n ∧
      ∀ a, K.Contains a → ∀ w, 0 < ratioRe a B w := by
  have htop : 0 ≤ b.coeff n := by
    let a := monicPoly J.lower
    have ha := J.contains_monicPoly J.lower (fun j ↦ ⟨le_rfl, J.ordered j⟩)
    exact weak_top_nonneg ha.1 ha.2.1 hb (hw a ha)
  obtain ⟨δ, hδ, htranslate⟩ := exists_shift_into_outer K J h
  let b' := taylor δ b
  have hfinite (a : ℝ[X]) (ha : K.Contains a) (w : ℝ) : 0 < ratioRe a b' w := by
    have ha' := htranslate a ha
    have hstable := hJ _ ha'
    have hp := weak_ratio_interior ha'.1 ha'.2.1 hstable hb hb0
      (weak_ratio_all_frequencies hstable (hw _ ha')) (s := axis w + (δ : ℂ))
      (by simp [axis, hδ])
    change 0 < (Segment.value b' (axis w) / Segment.value a (axis w)).re
    simpa [b', value_taylor] using hp
  have hdeg' : b'.natDegree = b.natDegree := natDegree_taylor b δ
  have hcoeff' : 0 ≤ b'.coeff n := by
    rcases lt_or_eq_of_le hb with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg'.trans_lt h)]
    · rw [← h] at htop ⊢
      rwa [coeff_taylor_natDegree, ← coeff_natDegree]
  obtain ⟨R, hR, hTail⟩ := exists_monomial_tail K
  let S := K.coefficients ×ˢ Icc (-R) R
  have hS : IsCompact S := K.isCompact_coefficients.prod isCompact_Icc
  let F (x : (Fin n → ℝ) × ℝ) := Segment.pairing (monicPoly x.1) b' x.2
  have hFp : ∀ x ∈ S, 0 < F x := by
    intro x hx
    have ha := K.contains_monicPoly x.1 (fun j ↦ ⟨hx.1.1 j, hx.1.2 j⟩)
    apply (Segment.frequencySPR_iff_pairing_pos (hK _ ha)).mp (hfinite _ ha) x.2
  obtain ⟨η, hη, hPos⟩ := compact_positive_perturbation hS
    (continuous_pairing_coefficients b') (continuous_pairing_coefficients (X ^ n))
    (fun x hx ↦ (hFp x hx).le) (fun x hx h0 ↦ ((hFp x hx).ne' h0).elim)
  let B := b' + C η * X ^ n
  have hD : B.natDegree ≤ n := (natDegree_add_le _ _).trans
    (max_le (hdeg'.trans_le hb) (natDegree_C_mul_X_pow_le _ _))
  have hB : B.natDegree = n := hD.antisymm (le_natDegree_of_ne_zero (by
    have hc : B.coeff n = b'.coeff n + η := by simp [B]
    rw [hc]
    exact (add_pos_of_nonneg_of_pos hcoeff' hη).ne'))
  refine ⟨B, hB, fun a ha ↦ ?_⟩
  have hstable := hK a ha
  change Segment.FrequencySPR a B
  apply (Segment.frequencySPR_iff_pairing_pos hstable).2
  intro x
  rw [show B = b' + C η * X ^ n from rfl, pairing_add_monomial]
  by_cases hx : |x| ≤ R
  · let c : Fin n → ℝ := fun j ↦ a.coeff j
    have hc : c ∈ K.coefficients := ⟨fun j ↦ (ha.2.2 j).1, fun j ↦ (ha.2.2 j).2⟩
    have hh := hPos (c, x) ⟨hc, abs_le.mp hx⟩
    have heq : monicPoly c = a := (eq_monicPoly_of_monic ha.1 ha.2.1).symm
    simpa only [heq] using hh
  · have hp := (Segment.frequencySPR_iff_pairing_pos hstable).mp (hfinite a ha) x
    have hTailPos := hTail a ha x (le_of_not_ge hx)
    have hnorm : 0 < normSq (Segment.value a (I * (x : ℂ))) :=
      normSq_pos.mpr (Segment.value_ne_zero hstable (by simp))
    change 0 < (Segment.value (X ^ n : ℝ[X]) (axis x) / Segment.value a (axis x)).re at hTailPos
    change 0 < (Segment.value (X ^ n : ℝ[X]) (I * (x : ℂ)) /
      Segment.value a (I * (x : ℂ))).re at hTailPos
    rw [Segment.real_ratio, div_pos_iff_of_pos_right hnorm] at hTailPos
    exact add_pos hp (mul_pos hη hTailPos)

/-- B18's rational full-width strengthening of original box failure.
The output excludes every nonzero weak numerator, of any allowable degree. -/
theorem rational_counterexample_of_failure {n : ℕ} (hn : ¬ P n) :
    ∃ J : Box n, J.FullWidthRational ∧ J.Stable ∧ J.ExcludesWeak := by
  classical
  unfold P at hn
  obtain ⟨K, hK⟩ := not_forall.mp hn
  obtain ⟨hKt, hKno⟩ := Classical.not_imp.mp hK
  obtain ⟨J, hJ, hwJ, hsub⟩ := K.exists_rational_outer hKt
  refine ⟨J, hwJ, hJ, ?_⟩
  intro b hb0 hb
  by_contra! hn
  exact hKno (strictify_inside_outer K J hKt hJ hsub b hb0 hb hn)

end
end SPR.General
