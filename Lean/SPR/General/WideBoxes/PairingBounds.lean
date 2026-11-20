import SPR.General.WideBoxes.Laurent

/-!
# Uniform bounds for pairing coefficients

A numerator whose successive ratios remain within the reference budgets
has geometrically decreasing off-diagonal terms in each pairing coefficient.
Both tails are bounded without a factor depending on the order.
-/
namespace SPR.General.WideBoxes
open Polynomial

noncomputable section

/-- Local numerator bounds allowed by the multiplier region. -/
structure CoefficientControl {n : ℕ} (K : RawBox n) (b : ℝ[X]) : Prop where
  degree : b.natDegree = n
  positive : ∀ j ≤ n, 0 < b.coeff j
  lower : ∀ j, j + 2 ≤ n → (7/8 : ℝ) * K.lowBudget j * b.coeff j ≤ b.coeff (j + 1)
  upper : ∀ j, 1 ≤ j → j + 1 ≤ n →
    b.coeff (j + 1) ≤ (9/8 : ℝ) * K.highBudget j * b.coeff j

private theorem RawBox.coeff_bounds_nat {n : ℕ} (K : RawBox n) {a : ℝ[X]}
    (ha : K.Contains a) {j : ℕ} (hj : j ≤ n) :
    K.lo j ≤ a.coeff j ∧ a.coeff j ≤ K.hi j := by
  simpa [RawBox.lo, RawBox.hi, hj] using ha.2 ⟨j, by omega⟩

theorem RawBox.source_step_iterate {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) {j h : ℕ} (hh : j + 2*h + 1 ≤ n) :
    K.hi (j + 2*h + 1) / K.hi (j + 2*h) ≤
      (epsilon ^ 2) ^ h * (K.hi (j + 1) / K.hi j) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show j + 2*(h+1) = j + 2*h + 2 by omega,
      show j + 2*h + 2 + 1 = (j + 2*h) + 3 by omega, pow_succ', mul_assoc]
    exact (K.source_two_step hs hw (by omega)).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg _))

private def leftEnvelope {n : ℕ} (K : RawBox n) (b : ℝ[X]) (k h : ℕ) : ℝ :=
  if h ≤ k ∧ k + h ≤ n then b.coeff (k-h) * K.hi (k+h) else 0

private def rightEnvelope {n : ℕ} (K : RawBox n) (b : ℝ[X]) (k h : ℕ) : ℝ :=
  if h ≤ k ∧ k + h ≤ n then K.hi (k-h) * b.coeff (k+h) else 0

private theorem leftEnvelope_nonneg {n k h : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hb : CoefficientControl K b) : 0 ≤ leftEnvelope K b k h := by
  unfold leftEnvelope
  split
  · case isTrue hh => exact mul_nonneg (hb.positive _ (by omega)).le (K.hi_pos _).le
  · rfl

private theorem rightEnvelope_nonneg {n k h : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hb : CoefficientControl K b) : 0 ≤ rightEnvelope K b k h := by
  unfold rightEnvelope
  split
  · case isTrue hh => exact mul_nonneg (K.hi_pos _).le (hb.positive _ hh.2).le
  · rfl

private theorem bound_left_step {n : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hb : CoefficientControl K b) {j : ℕ} (hj : 1 ≤ j) (hn : j + 1 ≤ n) :
    b.coeff (j-1) * (K.hi (j+1) / K.hi j) ≤ (8/7 : ℝ) * b.coeff j := by
  have hh := hb.lower (j-1) (by omega)
  rw [show j-1+1 = j by omega, RawBox.lowBudget, show j-1+2 = j+1 by omega,
    show j-1+1 = j by omega] at hh
  have hcmp := div_le_div_of_nonneg_left (K.hi_pos (j+1)).le (K.lo_pos j) (K.lo_le_hi j)
  calc
    _ ≤ b.coeff (j-1) * (K.hi (j+1) / K.lo j) :=
      mul_le_mul_of_nonneg_left hcmp (hb.positive _ (by omega)).le
    _ ≤ _ := by nlinarith only [hh]

private theorem leftEnvelope_succ {n : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (hb : CoefficientControl K b)
    {k h : ℕ} (hh : 1 ≤ h) :
    leftEnvelope K b k (h+1) ≤ (2*epsilon^2) * leftEnvelope K b k h := by
  by_cases H : h+1 ≤ k ∧ k+(h+1) ≤ n
  · have H' : h ≤ k ∧ k+h ≤ n := ⟨by omega, by omega⟩
    simp only [leftEnvelope, if_pos H, if_pos H']
    let j := k-h
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hjh : j + 2*h = k+h := by dsimp [j]; omega
    have hp := K.source_step_iterate hs hw (j := j) (h := h) (by omega)
    rw [hjh] at hp
    have hb0 : 0 < b.coeff (j-1) := hb.positive _ (by dsimp [j]; omega)
    have hh₀ := bound_left_step hb hj (by dsimp [j]; omega)
    have hpow : (epsilon^2) ^ h ≤ epsilon^2 := by
      simpa using pow_le_pow_of_le_one (sq_nonneg epsilon)
        (by norm_num [epsilon] : epsilon^2 ≤ 1) hh
    have hlim : (8/7 : ℝ) * (epsilon^2)^h ≤ 2*epsilon^2 := by
      nlinarith only [hpow, sq_nonneg epsilon]
    rw [show k-(h+1) = j-1 by dsimp [j]; omega,
      show k+(h+1) = k+h+1 by omega]
    calc
      _ = K.hi (k+h) * (b.coeff (j-1) * (K.hi (k+h+1) / K.hi (k+h))) := by
        field_simp [(K.hi_pos (k+h)).ne']
      _ ≤ K.hi (k+h) * ((epsilon^2)^h * (b.coeff (j-1)*(K.hi (j+1)/K.hi j))) := by
        apply mul_le_mul_of_nonneg_left _ (K.hi_pos _).le
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hp hb0.le
      _ ≤ K.hi (k+h) * ((epsilon^2)^h * ((8/7 : ℝ) * b.coeff j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh₀ (pow_nonneg (sq_nonneg _) _))
          (K.hi_pos _).le
      _ = ((8/7 : ℝ)*(epsilon^2)^h) * (b.coeff j * K.hi (k+h)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlim
        (mul_nonneg (hb.positive j (by dsimp [j]; omega)).le (K.hi_pos _).le)
  · rw [leftEnvelope, if_neg H]
    exact mul_nonneg (by positivity) (leftEnvelope_nonneg hb)

private theorem rightEnvelope_succ {n : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (hb : CoefficientControl K b)
    {k h : ℕ} (hh : 1 ≤ h) :
    rightEnvelope K b k (h+1) ≤ (2*epsilon^2) * rightEnvelope K b k h := by
  by_cases H : h+1 ≤ k ∧ k+(h+1) ≤ n
  · have H' : h ≤ k ∧ k+h ≤ n := ⟨by omega, by omega⟩
    simp only [rightEnvelope, if_pos H, if_pos H']
    let j := k-h-1
    have he : j+2*h = k+h-1 := by dsimp [j]; omega
    have he' : j+2*h+1 = k+h := by dsimp [j]; omega
    have hp := K.source_step_iterate hs hw (j := j) (h := h) (by omega)
    rw [he', he] at hp
    have hU := hb.upper (k+h) (by omega) (by omega)
    unfold RawBox.highBudget at hU
    have hc : b.coeff (k+h+1) ≤ (9/8 : ℝ) *
        (K.hi (k+h) / K.hi (k+h-1)) * b.coeff (k+h) := by
      exact hU.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (K.lo_le_hi _) (K.hi_pos _).le) (by norm_num))
        (hb.positive _ H'.2).le)
    have hf : 0 ≤ b.coeff (k+h) := (hb.positive _ H'.2).le
    have hpow : (epsilon^2) ^ h ≤ epsilon^2 := by
      simpa using pow_le_pow_of_le_one (sq_nonneg epsilon)
        (by norm_num [epsilon] : epsilon^2 ≤ 1) hh
    have hlim : (9/8 : ℝ) * (epsilon^2)^h ≤ 2*epsilon^2 := by
      nlinarith only [hpow, sq_nonneg epsilon]
    rw [show k-(h+1) = j by dsimp [j]; omega, show k+(h+1)=k+h+1 by omega]
    calc
      _ ≤ K.hi j * ((9/8 : ℝ) * (K.hi (k+h) / K.hi (k+h-1)) * b.coeff (k+h)) :=
        mul_le_mul_of_nonneg_left hc (K.hi_pos _).le
      _ ≤ K.hi j * ((9/8 : ℝ) * ((epsilon^2)^h * (K.hi (j+1) / K.hi j)) * b.coeff (k+h)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hf)
          (K.hi_pos _).le
      _ = ((9/8 : ℝ)*(epsilon^2)^h) * (K.hi (j+1) * b.coeff (k+h)) := by
        field_simp [(K.hi_pos j).ne']
      _ ≤ _ := by
        rw [show j+1=k-h by dsimp [j]; omega]
        exact mul_le_mul_of_nonneg_right hlim (mul_nonneg (K.hi_pos _).le hf)
  · rw [rightEnvelope, if_neg H]
    exact mul_nonneg (by positivity) (rightEnvelope_nonneg hb)

private theorem leftEnvelope_one {n : ℕ} {K : RawBox n} {b : ℝ[X]} (hb : CoefficientControl K b)
    (k : ℕ) (hk : k ≤ n) : leftEnvelope K b k 1 ≤ (8/7 : ℝ)*b.coeff k*K.lo k := by
  by_cases H : 1 ≤ k ∧ k+1 ≤ n
  · rw [leftEnvelope, if_pos H]
    have hh := hb.lower (k-1) (by omega)
    rw [show k-1+1 = k by omega, RawBox.lowBudget, show k-1+2 = k+1 by omega,
      show k-1+1 = k by omega] at hh
    have h := mul_le_mul_of_nonneg_right hh (K.lo_pos k).le
    rw [show (7/8 : ℝ) * (K.hi (k+1) / K.lo k) * b.coeff (k-1) * K.lo k =
      (7/8 : ℝ) * (b.coeff (k-1) * K.hi (k+1)) by field_simp [(K.lo_pos k).ne']] at h
    nlinarith only [h]
  · simp only [leftEnvelope, if_neg H]
    exact mul_nonneg (mul_nonneg (by norm_num) (hb.positive _ hk).le) (K.lo_pos _).le

private theorem rightEnvelope_one {n : ℕ} {K : RawBox n} {b : ℝ[X]} (hb : CoefficientControl K b)
    (k : ℕ) (hk : k ≤ n) : rightEnvelope K b k 1 ≤ (8/7 : ℝ)*b.coeff k*K.lo k := by
  by_cases H : 1 ≤ k ∧ k+1 ≤ n
  · rw [rightEnvelope, if_pos H]
    have hh := hb.upper k H.1 H.2
    unfold RawBox.highBudget at hh
    have h := mul_le_mul_of_nonneg_left hh (K.hi_pos (k-1)).le
    rw [show K.hi (k-1) * ((9/8 : ℝ) * (K.lo k / K.hi (k-1)) * b.coeff k) =
      (9/8 : ℝ) * (b.coeff k * K.lo k) by field_simp [(K.hi_pos (k-1)).ne']] at h
    nlinarith only [h, mul_nonneg (hb.positive _ hk).le (K.lo_pos k).le]
  · simp only [rightEnvelope, if_neg H]
    exact mul_nonneg (mul_nonneg (by norm_num) (hb.positive _ hk).le) (K.lo_pos _).le

private theorem envelope_iteration {f : ℕ → ℝ} {S q : ℝ}
    (hq : 0 ≤ q) (h₁ : f 1 ≤ S) (hs : ∀ h, 1 ≤ h → f (h + 1) ≤ q * f h)
    (h : ℕ) : f (h + 1) ≤ S * q ^ h := by
  induction h with
  | zero => simpa using h₁
  | succ h ih =>
    calc
      _ ≤ q * f (h+1) := hs (h+1) (by omega)
      _ ≤ q * (S * q^h) := mul_le_mul_of_nonneg_left ih hq
      _ = _ := by rw [pow_succ]; ring

private theorem actual_pairs_bound {n k h : ℕ} {K : RawBox n} {a b : ℝ[X]}
    (ha : K.Contains a) (hb : CoefficientControl K b) (hh : h ≤ k) :
    |b.coeff (k-h) * a.coeff (k+h) + a.coeff (k-h) * b.coeff (k+h)| ≤
      leftEnvelope K b k h + rightEnvelope K b k h := by
  by_cases H : k+h ≤ n
  · have H' : h ≤ k ∧ k+h ≤ n := ⟨hh, H⟩
    have hl := K.coeff_bounds_nat ha (j := k-h) (by omega)
    have hr := K.coeff_bounds_nat ha H
    have hbL := (hb.positive (k-h) (by omega)).le
    have hbR := (hb.positive (k+h) H).le
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hbL ((K.lo_pos _).le.trans hr.1))
      (mul_nonneg ((K.lo_pos _).le.trans hl.1) hbR))]
    simp only [leftEnvelope, rightEnvelope, if_pos H']
    exact add_le_add (mul_le_mul_of_nonneg_left hr.2 hbL) (mul_le_mul_of_nonneg_right hl.2 hbR)
  · simp [leftEnvelope, rightEnvelope, H,
      coeff_eq_zero_of_natDegree_lt (p := a) (by rw [ha.1]; omega : a.natDegree < k+h),
      coeff_eq_zero_of_natDegree_lt (p := b) (by rw [hb.degree]; omega : b.natDegree < k+h)]

/-- The complete deviation from the diagonal is bounded by its local lower-endpoint unit. -/
theorem pairingCoeff_diagonal_error {n : ℕ} {K : RawBox n} {a b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (ha : K.Contains a) (hb : CoefficientControl K b)
    {k : ℕ} (hk : k ≤ n) :
    |pairingCoeff a b k - b.coeff k * a.coeff k| ≤ 4 * (b.coeff k * K.lo k) := by
  have hunit : 0 ≤ b.coeff k * K.lo k := mul_nonneg (hb.positive _ hk).le (K.lo_pos _).le
  let q := 2*epsilon^2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by norm_num [q, epsilon]
  let f (j : ℕ) := (-1 : ℝ)^(j+1) * (b.coeff (k-(j+1)) * a.coeff (k+j+1) +
    a.coeff (k-(j+1)) * b.coeff (k+j+1))
  have hf (j : ℕ) (hj : j < k) : |f j| ≤ ((16/7 : ℝ) * (b.coeff k * K.lo k)) * q^j := by
    have hleft := envelope_iteration hq (leftEnvelope_one hb k hk)
      (fun h hh ↦ leftEnvelope_succ hs hw hb (k := k) hh) j
    have hright := envelope_iteration hq (rightEnvelope_one hb k hk)
      (fun h hh ↦ rightEnvelope_succ hs hw hb (k := k) hh) j
    dsimp [f]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have he := actual_pairs_bound ha hb (k := k) (h := j+1) (by omega)
    rw [show k+(j+1)=k+j+1 by omega] at he
    exact he.trans ((add_le_add hleft hright).trans_eq (by ring))
  have h := finite_tail_bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16/7) hunit) hq hq1 k f hf
  rw [pairingCoeff_distance, add_sub_cancel_left]
  change |∑ j ∈ Finset.range k, f j| ≤ _
  refine h.trans ?_
  rw [show (16/7 : ℝ) * (b.coeff k * K.lo k) / (1-q) =
    ((16/7 : ℝ) / (1-q)) * (b.coeff k * K.lo k) by ring]
  apply mul_le_mul_of_nonneg_right _ hunit
  norm_num [q, epsilon]

/-- An actual upper endpoint on the diagonal supplies a positive anchor. -/
theorem pairingCoeff_upper_anchor {n : ℕ} {K : RawBox n} {a b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (ha : K.Contains a) (hb : CoefficientControl K b)
    {k : ℕ} (hk : 1 ≤ k) (hn : k < n) (hkUpper : a.coeff k = K.hi k) :
    (1 - 4*epsilon) * (b.coeff k * K.hi k) ≤ pairingCoeff a b k := by
  have h := (abs_le.mp (pairingCoeff_diagonal_error hs hw ha hb hn.le)).1
  rw [hkUpper] at h
  have hwidth := mul_le_mul_of_nonneg_left (K.wide_nat hw hk hn) (hb.positive k hn.le).le
  nlinarith only [h, hwidth]

end
end SPR.General.WideBoxes
