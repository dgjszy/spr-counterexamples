import SPR.General.WideBoxes.Pairing
import SPR.General.WideBoxes.Scales

/-!
# Laurent pairing on one positive-frequency band

The normalized pairing is differentiated at positive squared frequencies.
Its convexity reduces positivity on a band to a single stationary value.
The endpoint quadratic estimate uses the fixed weight of one sixteenth.
-/
namespace SPR.General.WideBoxes

open Set Polynomial

noncomputable section

/-- The cleared pairing divided by a power of squared frequency. -/
def laurent (n i : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), c k * t ^ ((k : ℤ) - i)

/-- First derivative of the Laurent pairing on the positive half-axis. -/
def laurentDeriv (n i : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (c k * ((k : ℝ) - i)) * t ^ ((k : ℤ) - i - 1)

/-- Second derivative of the Laurent pairing on the positive half-axis. -/
def laurentSecond (n i : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (c k * ((k : ℝ) - i) * ((k : ℝ) - i - 1)) * t ^ ((k : ℤ) - i - 2)

theorem hasDerivAt_laurent (n i : ℕ) (c : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (laurent n i c) (laurentDeriv n i c t) t := by
  unfold laurent laurentDeriv
  apply HasDerivAt.fun_sum
  intro k _
  convert (hasDerivAt_zpow ((k : ℤ) - i) t (Or.inl ht.ne')).const_mul (c k) using 1
  push_cast
  ring

theorem hasDerivAt_laurentDeriv (n i : ℕ) (c : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (laurentDeriv n i c) (laurentSecond n i c t) t := by
  unfold laurentDeriv laurentSecond
  apply HasDerivAt.fun_sum
  intro k _
  convert (hasDerivAt_zpow ((k : ℤ) - i - 1) t (Or.inl ht.ne')).const_mul
    (c k * ((k : ℝ) - i)) using 1
  rw [show (k : ℤ) - i - 1 - 1 = (k : ℤ) - i - 2 by omega]
  push_cast
  ring

/-- Positivity of the normalized pairing is equivalent to positivity of
the original cleared pairing at nonzero frequency. -/
theorem laurent_pairing {n : ℕ} {a b : ℝ[X]} (ha : a.natDegree ≤ n)
    (hb : b.natDegree ≤ n) (i : ℕ) {w : ℝ} (hw : w ≠ 0) :
    laurent n i (pairingCoeff a b) (w ^ 2) = Segment.pairing a b w / (w ^ 2) ^ i := by
  rw [pairing_sum ha hb, Finset.sum_div, laurent]
  apply Finset.sum_congr rfl
  intro k _
  rw [zpow_sub₀ (pow_ne_zero _ hw), zpow_natCast, zpow_natCast, mul_div_assoc]

/-- After exact tangency, a single positive value suffices on an entire
band with nonnegative second derivative. -/
theorem laurent_positive_of_stationary {n i : ℕ} (c : ℕ → ℝ)
    {L R t₀ t : ℝ} (hL : 0 < L) (ht₀ : t₀ ∈ Icc L R) (ht : t ∈ Icc L R)
    (hconv : ∀ x ∈ Icc L R, 0 ≤ laurentSecond n i c x)
    (hstat : laurentDeriv n i c t₀ = 0) (hpos : 0 < laurent n i c t₀) :
    0 < laurent n i c t := by
  let D := Icc L R
  have hp (x : ℝ) (hx : x ∈ D) : 0 < x := hL.trans_le hx.1
  have h1 (x : ℝ) (hx : x ∈ D) :=
    hasDerivAt_laurent n i c (hp x hx)
  have h2 (x : ℝ) (hx : x ∈ D) :=
    hasDerivAt_laurentDeriv n i c (hp x hx)
  have hcv : ConvexOn ℝ D (laurent n i c) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc L R)
    · exact fun x hx ↦ (h1 x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (h1 x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx ↦ (h2 x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx ↦ hconv x (interior_subset hx)
  have hderiv : HasDerivAt (laurent n i c) 0 t₀ := hstat ▸ h1 t₀ ht₀
  apply hpos.trans_le
  rcases lt_trichotomy t t₀ with h | rfl | h
  · have h' := hcv.slope_le_of_hasDerivAt ht ht₀ h hderiv
    rw [slope_def_field] at h'
    have hh := mul_nonpos_of_nonpos_of_nonneg h' (sub_pos.mpr h).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr h).ne'] at hh
    exact sub_nonpos.mp hh
  · rfl
  · have h' := hcv.le_slope_of_hasDerivAt ht₀ ht h hderiv
    rw [slope_def_field] at h'
    have hh := mul_nonneg h' (sub_pos.mpr h).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr h).ne'] at hh
    exact sub_nonneg.mp hh

/-- A finite geometric tail bound applies with no dependence on its length. -/
theorem finite_tail_bound {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hq' : q < 1) (r : ℕ)
    (f : ℕ → ℝ) (h : ∀ k < r, |f k| ≤ s * q ^ k) :
    |∑ k ∈ Finset.range r, f k| ≤ s / (1 - q) := by
  have hg : ∑ k ∈ Finset.range r, q ^ k ≤ 1 / (1 - q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq')).2
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hq _)
  calc
    _ ≤ ∑ k ∈ Finset.range r, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range r, s * q ^ k :=
      Finset.sum_le_sum fun _ hk ↦ h _ (Finset.mem_range.mp hk)
    _ = s * ∑ k ∈ Finset.range r, q ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hg hs).trans_eq (mul_one_div _ _)

private theorem square_completion {a c d : ℝ} (hc : 0 < c)
    (h : d ^ 2 < 4 * a * c) (t : ℝ) : 0 < a + d * t + c * t ^ 2 := by
  have hs : 0 ≤ (2 * c * t + d)^2 := sq_nonneg _
  have hmul : 0 < (4*c) * (a + d*t + c*t^2) := by nlinarith only [h, hs]
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < 4*c)).mp hmul

/-- The A70 endpoint quadratic remains positive after using half of its
quadratic term to pay the off-diagonal tail. -/
theorem endpoint_quadratic {A C S M : ℝ} (hA : 0 < A) (hC : 0 < C) (hS : 0 < S)
    (hprod : A*C = edgeWeight*S*M) (hM : M ≤ (8/7 : ℝ)*S)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < A + (S - edgeWeight*S - M)*t + (C/2)*t^2 := by
  let d := S - edgeWeight*S - M
  have hc : 0 < C/2 := by positivity
  change 0 < A + d*t + (C/2)*t^2
  by_cases h : 0 ≤ d
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hA (mul_nonneg h ht))
      (mul_nonneg hc.le (sq_nonneg _))
  have hd : d < 0 := lt_of_not_ge h
  have hdL : -(23/112 : ℝ) * S ≤ d := by dsimp [d, edgeWeight]; linarith
  have hMlow : (15/16 : ℝ) * S < M := by dsimp [d, edgeWeight] at hd; linarith
  have hds : d^2 ≤ ((23/112 : ℝ) * S)^2 := by
    have H := mul_self_le_mul_self (neg_nonneg.mpr hd.le) (show -d ≤ (23/112 : ℝ)*S by linarith)
    nlinarith only [H]
  have hstrict : ((23/112 : ℝ)*S)^2 < (4*A)*(C/2) := by
    dsimp [edgeWeight] at hprod
    nlinarith only [hprod, mul_lt_mul_of_pos_left hMlow hS, sq_pos_of_pos hS]
  exact square_completion hc (by nlinarith only [hds, hstrict]) t

end
end SPR.General.WideBoxes
