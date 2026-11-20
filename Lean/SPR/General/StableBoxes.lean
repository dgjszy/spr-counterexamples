import SPR.General.Boxes

/-!
# Stable neighborhoods of ordinary boxes

The right half-plane is covered by a closed unit half-disk and its image
under inversion. Ordinary and reversed monic evaluation are continuous
on the compact half-disk. This yields open stability and stable rational
outer boxes, even for boxes with fixed coefficients.
-/
namespace SPR.General
open Polynomial Complex Set

noncomputable section

/-- The coefficient-space realization of the ordinary independent box. -/
def Box.coefficients {n : ℕ} (K : Box n) : Set (Fin n → ℝ) := Icc K.lower K.upper

theorem Box.isCompact_coefficients {n : ℕ} (K : Box n) : IsCompact K.coefficients :=
  isCompact_Icc

theorem isOpen_universal_compact {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {K : Set β} (hK : IsCompact K) {p : α × β → Prop}
    (h : IsOpen {x | p x}) : IsOpen {x | ∀ y ∈ K, p (x, y)} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : α × K → α × β := fun x ↦ (x.1, x.2.val)
  have hf : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hclosed : IsClosed (Prod.fst '' (f ⁻¹' {x | p x}ᶜ)) :=
    isClosedMap_fst_of_compactSpace _ (h.isClosed_compl.preimage hf)
  convert hclosed.isOpen_compl using 1
  ext x
  simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_preimage, Prod.exists, f]
  constructor
  · intro hx
    rintro ⟨_, ⟨y, hy⟩, hn, rfl⟩
    exact hn (hx y hy)
  · intro hx y hy
    by_contra hn
    exact hx ⟨x, ⟨y, hy⟩, hn, rfl⟩

private def halfDisk : Set ℂ := {z | 0 ≤ z.re} ∩ Metric.closedBall 0 1

private theorem isCompact_halfDisk : IsCompact halfDisk :=
  (isCompact_closedBall 0 1).inter_left (isClosed_le continuous_const Complex.continuous_re)

/-- Ordinary evaluation in coefficient coordinates. -/
theorem value_monicPoly {n : ℕ} (a : Fin n → ℝ) (s : ℂ) :
    Segment.value (monicPoly a) s = s ^ n + ∑ j : Fin n, (a j : ℂ) * s ^ (j : ℕ) := by
  simp [Segment.value, monicPoly, eval₂_finsetSum]

/-- Monic evaluation is jointly continuous in coefficients and evaluation point. -/
theorem continuous_monic_value {n : ℕ} :
    Continuous (fun x : (Fin n → ℝ) × ℂ ↦ Segment.value (monicPoly x.1) x.2) := by
  simp only [value_monicPoly]
  fun_prop

/-- Reversed monic evaluation has value one at the origin. -/
def reverseValue {n : ℕ} (a : Fin n → ℝ) (s : ℂ) : ℂ :=
  1 + ∑ j : Fin n, (a j : ℂ) * s ^ (n - (j : ℕ))

theorem continuous_reverseValue {n : ℕ} :
    Continuous (fun x : (Fin n → ℝ) × ℂ ↦ reverseValue x.1 x.2) := by
  unfold reverseValue
  fun_prop

theorem value_eq_reverseValue {n : ℕ} (a : Fin n → ℝ) {s : ℂ} (hs : s ≠ 0) :
    Segment.value (monicPoly a) s = s ^ n * reverseValue a s⁻¹ := by
  rw [value_monicPoly, reverseValue, mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [inv_pow, ← mul_assoc, mul_comm (s ^ n), mul_assoc]
  congr 1
  have hp : s ^ n = s ^ (j : ℕ) * s ^ (n - (j : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
  rw [hp, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]

private theorem inv_mem_halfDisk {s : ℂ} (hre : 0 ≤ s.re) (hs : 1 ≤ ‖s‖) :
    s⁻¹ ∈ halfDisk := by
  constructor
  · change 0 ≤ s⁻¹.re
    rw [Complex.inv_re]
    exact div_nonneg hre (Complex.normSq_nonneg _)
  · rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ hs

private theorem reverseValue_ne_zero {n : ℕ} {a : Fin n → ℝ}
    (hs : IsHurwitz (monicPoly a)) {s : ℂ} (hre : 0 ≤ s.re) :
    reverseValue a s ≠ 0 := by
  by_cases h : s = 0
  · rw [h, reverseValue]
    simp only [zero_pow (Nat.sub_ne_zero_of_lt (Fin.isLt _)), mul_zero, Finset.sum_const_zero,
      add_zero]
    exact one_ne_zero
  · have hh := Segment.value_ne_zero hs
        (z := s⁻¹) (by rw [Complex.inv_re]; exact div_nonneg hre (Complex.normSq_nonneg _))
    rw [value_eq_reverseValue a (inv_ne_zero h), inv_inv] at hh
    exact fun he ↦ hh (by simp [he])

private theorem hurwitz_iff_disk {n : ℕ} (a : Fin n → ℝ) :
    IsHurwitz (monicPoly a) ↔
      (∀ s ∈ halfDisk, Segment.value (monicPoly a) s ≠ 0) ∧
      (∀ s ∈ halfDisk, reverseValue a s ≠ 0) := by
  constructor
  · intro h
    exact ⟨fun _ hs ↦ Segment.value_ne_zero h hs.1,
      fun _ hs ↦ reverseValue_ne_zero h hs.1⟩
  · rintro ⟨h1, h2⟩ s hs
    by_contra! hre
    have hz : Segment.value (monicPoly a) s = 0 := by
      simpa only [Segment.value, IsRoot, eval_map] using hs
    by_cases hl : ‖s‖ ≤ 1
    · exact h1 s ⟨hre, by simpa [Metric.mem_closedBall, dist_zero_right] using hl⟩ hz
    · have hs0 : s ≠ 0 := by rintro rfl; simp at hl
      rw [value_eq_reverseValue a hs0] at hz
      exact h2 s⁻¹ (inv_mem_halfDisk hre (le_of_not_ge hl))
        ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs0))

/-- Strict Hurwitz stability is open in ordinary monic coefficients. -/
theorem isOpen_hurwitz_coefficients (n : ℕ) :
    IsOpen {a : Fin n → ℝ | IsHurwitz (monicPoly a)} := by
  have h1 := isOpen_universal_compact isCompact_halfDisk
    (isOpen_ne_fun (f := fun x : (Fin n → ℝ) × ℂ ↦ Segment.value (monicPoly x.1) x.2)
      continuous_monic_value (continuous_const (y := (0 : ℂ))))
  have h2 := isOpen_universal_compact isCompact_halfDisk
    (isOpen_ne_fun (f := fun x : (Fin n → ℝ) × ℂ ↦ reverseValue x.1 x.2)
      continuous_reverseValue (continuous_const (y := (0 : ℂ))))
  convert h1.inter h2 using 1
  ext a
  exact hurwitz_iff_disk a

/-- A stable box has a stable rational full-width outer box containing
every one of its lower coefficient vectors strictly in each coordinate. -/
theorem Box.exists_rational_outer {n : ℕ} (K : Box n) (hs : K.Stable) :
    ∃ J : Box n, J.Stable ∧ J.FullWidthRational ∧
      ∀ j, J.lower j < K.lower j ∧ K.upper j < J.upper j := by
  have hsub : K.coefficients ⊆ {a | IsHurwitz (monicPoly a)} := by
    intro a ha
    exact hs _ (K.contains_monicPoly a (fun j ↦ ⟨ha.1 j, ha.2 j⟩))
  obtain ⟨ε, hε, hεsub⟩ := K.isCompact_coefficients.exists_thickening_subset_open
    (isOpen_hurwitz_coefficients n) hsub
  have hl (j : Fin n) : ∃ y : ℚ, K.lower j - ε / 2 < y ∧ (y : ℝ) < K.lower j :=
    exists_rat_btwn (by linarith)
  have hu (j : Fin n) : ∃ y : ℚ, K.upper j < y ∧ (y : ℝ) < K.upper j + ε / 2 :=
    exists_rat_btwn (by linarith)
  choose l hl using hl
  choose u hu using hu
  let J : Box n := ⟨fun j ↦ l j, fun j ↦ u j, fun j ↦
    ((hl j).2.trans_le (K.ordered j)).le.trans (hu j).1.le⟩
  refine ⟨J, ?_, fun j ↦ ⟨((hl j).2.trans_le (K.ordered j)).trans (hu j).1,
    l j, u j, rfl, rfl⟩, fun j ↦ ⟨(hl j).2, (hu j).1⟩⟩
  intro p hp
  rw [eq_monicPoly_of_monic hp.1 hp.2.1]
  have hJ (j : Fin n) := hp.2.2 j
  apply hεsub
  apply Metric.mem_thickening_iff.mpr
  let a : Fin n → ℝ := fun j ↦ max (K.lower j) (min (p.coeff j) (K.upper j))
  have ha : a ∈ K.coefficients := by
    exact ⟨fun j ↦ le_max_left _ _, fun j ↦ max_le (K.ordered j) (min_le_right _ _)⟩
  refine ⟨a, ha, ?_⟩
  apply lt_of_le_of_lt ((dist_pi_le_iff (by positivity : 0 ≤ ε / 2)).2 ?_) (by linarith)
  intro j
  have hh := hJ j
  change (l j : ℝ) ≤ p.coeff j ∧ p.coeff j ≤ (u j : ℝ) at hh
  rw [Real.dist_eq, abs_le]
  dsimp [a]
  rcases le_total (p.coeff j) (K.upper j) with h | h
  · rw [min_eq_left h]
    rcases le_total (K.lower j) (p.coeff j) with h' | h'
    · rw [max_eq_right h']; constructor <;> linarith
    · rw [max_eq_left h']; constructor <;> linarith [(hl j).1, hh.1]
  · rw [min_eq_right h, max_eq_right (K.ordered j)]
    constructor <;> linarith [(hu j).2, hh.2]

/-- Append a new constant at the low end of the coefficient vector. -/
def slowCoeffs {n : ℕ} (a : Fin n → ℝ) (δ : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons δ a

theorem slowPoly {n : ℕ} (a : Fin n → ℝ) (δ : ℝ) :
    monicPoly (slowCoeffs a δ) = X * monicPoly a + C δ := by
  simp only [monicPoly, slowCoeffs, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_add, Finset.mul_sum]
  have hsum : (∑ i : Fin n, C (a i) * (X ^ (i : ℕ) * X)) =
      ∑ i : Fin n, X * (C (a i) * X ^ (i : ℕ)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

private theorem reverse_slow {n : ℕ} (a : Fin n → ℝ) (δ : ℝ) (s : ℂ) :
    reverseValue (slowCoeffs a δ) s = reverseValue a s + (δ : ℂ) * s ^ (n + 1) := by
  simp [reverseValue, slowCoeffs, Fin.sum_univ_succ, add_comm, add_left_comm]

private theorem value_slow {n : ℕ} (a : Fin n → ℝ) (δ : ℝ) (s : ℂ) :
    Segment.value (monicPoly (slowCoeffs a δ)) s = s * Segment.value (monicPoly a) s + δ := by
  simp [slowPoly, Segment.value]

/-- A small positive constant after multiplication by `X` gives strict
Hurwitz stability uniformly over a compact monic coefficient family. -/
theorem stable_slow_extension {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hs : ∀ a ∈ K, IsHurwitz (monicPoly a)) :
    ∃ ε > (0 : ℝ), ∀ δ ∈ Ioo 0 ε, ∀ a ∈ K, IsHurwitz (monicPoly (slowCoeffs a δ)) := by
  let v (a : Fin n → ℝ) (s : ℂ) := Segment.value (monicPoly a) s
  have hcont : Continuous (fun x : (Fin n → ℝ) × ℂ ↦ v x.1 x.2) :=
    continuous_monic_value
  obtain ⟨m, hm, hmle⟩ := (hK.prod isCompact_halfDisk).exists_forall_le' hcont.norm.continuousOn
    (fun x hx ↦ norm_pos_iff.mpr (Segment.value_ne_zero (hs x.1 hx.1) hx.2.1))
  have hnear : IsOpen {s : ℂ | ∀ a ∈ K, 0 < (v a s).re} :=
    isOpen_universal_compact hK (isOpen_lt continuous_const
      (Complex.continuous_re.comp (hcont.comp continuous_swap)))
  have hnear0 : (0 : ℂ) ∈ {s : ℂ | ∀ a ∈ K, 0 < (v a s).re} := by
    intro a ha
    have hp := Hurwitz.eval_pos (hs a ha)
      (by simp [(monicPoly_degree a).1.leadingCoeff]) (x := 0) le_rfl
    change 0 < (Segment.value (monicPoly a) (0 : ℂ)).re
    simpa [Segment.value, eval₂_at_zero, coeff_zero_eq_eval_zero] using hp
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hnear 0 hnear0
  let G (x : ℝ × ((Fin n → ℝ) × ℂ)) : ℂ :=
    reverseValue x.2.1 x.2.2 + (x.1 : ℂ) * x.2.2 ^ (n + 1)
  have hG : Continuous G := by
    unfold G
    exact (continuous_reverseValue.comp continuous_snd).add (by fun_prop)
  have hfar : IsOpen {δ : ℝ | ∀ x ∈ K ×ˢ halfDisk, G (δ, x) ≠ 0} :=
    isOpen_universal_compact (hK.prod isCompact_halfDisk)
      (isOpen_ne_fun hG (continuous_const (y := (0 : ℂ))))
  have hfar0 : (0 : ℝ) ∈ {δ : ℝ | ∀ x ∈ K ×ˢ halfDisk, G (δ, x) ≠ 0} := by
    intro x hx
    simpa [G] using reverseValue_ne_zero (hs x.1 hx.1) hx.2.1
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hfar 0 hfar0
  refine ⟨min R (r * m), lt_min hR (mul_pos hr hm), ?_⟩
  intro δ hδ a ha z hz
  by_contra! hzre
  have hδR : δ < R := hδ.2.trans_le (min_le_left _ _)
  have hδrm : δ < r * m := hδ.2.trans_le (min_le_right _ _)
  have hzero : Segment.value (monicPoly (slowCoeffs a δ)) z = 0 := by
    simpa only [Segment.value, IsRoot, eval_map] using hz
  by_cases hbig : 1 ≤ ‖z‖
  · have hδball : δ ∈ Metric.ball (0 : ℝ) R := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
      exact hδR
    have h := hRsub hδball (a, z⁻¹) ⟨ha, inv_mem_halfDisk hzre hbig⟩
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hbig
    rw [value_eq_reverseValue _ hz0, reverse_slow] at hzero
    exact h ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hz0))
  · have hzball : z ∈ halfDisk := ⟨hzre,
      by simpa [Metric.mem_closedBall, dist_zero_right] using (le_of_lt (lt_of_not_ge hbig))⟩
    have hvnorm : m ≤ ‖v a z‖ := hmle (a, z) ⟨ha, hzball⟩
    have hp : z * v a z = -(δ : ℂ) := by
      rw [value_slow] at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    have hn : ‖z‖ * ‖v a z‖ = δ := by
      simpa [norm_mul, abs_of_pos hδ.1] using congrArg norm hp
    have hzlt : ‖z‖ < r := by
      by_contra! hh
      have := mul_le_mul hh hvnorm hm.le (norm_nonneg _)
      linarith
    have hre : 0 < (v a z).re :=
      hrsub (by simpa [Metric.mem_ball, dist_zero_right] using hzlt) a ha
    have hvne : v a z ≠ 0 := by
      intro hv
      simp [hv] at hre
    have hzeq : z = -(δ : ℂ) / v a z := (eq_div_iff hvne).mpr hp
    have hneg : (-(δ : ℂ) / v a z).re < 0 := by
      rw [Complex.div_re]
      simp only [neg_re, neg_im, ofReal_re, ofReal_im, neg_zero, zero_mul, zero_div, add_zero]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ.1) hre)
        (Complex.normSq_pos.mpr hvne)
    rw [← hzeq] at hneg
    exact hneg.not_ge hzre

/-- The slow extension with a fixed new constant is still an independent box. -/
def Box.slow {n : ℕ} (K : Box n) (δ : ℝ) : Box (n + 1) where
  lower := slowCoeffs K.lower δ
  upper := slowCoeffs K.upper δ
  ordered := Fin.cases le_rfl K.ordered

theorem Box.contains_slow {n : ℕ} (K : Box n) {a : ℝ[X]} (ha : K.Contains a) (δ : ℝ) :
    (K.slow δ).Contains (X * a + C δ) := by
  rw [eq_monicPoly_of_monic ha.1 ha.2.1, ← slowPoly]
  apply Box.contains_monicPoly
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact ⟨le_rfl, le_rfl⟩
  · exact ha.2.2 j

/-- All small positive slow extensions are stable ordinary boxes. -/
theorem Box.stable_slow {n : ℕ} (K : Box n) (h : K.Stable) :
    ∃ ε > (0 : ℝ), ∀ δ ∈ Ioo 0 ε, (K.slow δ).Stable := by
  obtain ⟨ε, hε, hs⟩ := stable_slow_extension K.isCompact_coefficients
    (fun a ha ↦ h _ (K.contains_monicPoly a (fun j ↦ ⟨ha.1 j, ha.2 j⟩)))
  refine ⟨ε, hε, fun δ hδ p hp ↦ ?_⟩
  let a : Fin n → ℝ := fun j ↦ p.coeff j.succ
  have ha : a ∈ K.coefficients :=
    ⟨fun j ↦ (hp.2.2 j.succ).1, fun j ↦ (hp.2.2 j.succ).2⟩
  have hp0 : p.coeff 0 = δ := le_antisymm (hp.2.2 0).2 (hp.2.2 0).1
  have hcoef : (fun j : Fin (n + 1) ↦ p.coeff j) = slowCoeffs a δ := by
    funext j
    exact Fin.cases hp0 (fun _ ↦ rfl) j
  rw [eq_monicPoly_of_monic hp.1 hp.2.1, hcoef]
  exact hs δ hδ a ha

end
end SPR.General
