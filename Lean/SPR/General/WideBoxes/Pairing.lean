import SPR.General.WideBoxes.FourCoefficient
import SPR.General.LowEndAlgebra
import SPR.General.WeakRatio

/-!
# Real pairing coefficients for an arbitrary-order denominator

The polynomial (b(s)a(-s)) gives the cleared real pairing on the
imaginary axis. Its even coefficients give a polynomial in squared
frequency. The diagonal and the signed pairs at each distance are
recorded by a coefficient formula.
-/
namespace SPR.General.WideBoxes
open Polynomial Complex

noncomputable section

theorem coeff_reflect_argument (a : ℝ[X]) (k : ℕ) :
    (a.comp (-X)).coeff k = (-1 : ℝ) ^ k * a.coeff k := by
  have hPow (j : ℕ) : (-X : ℝ[X]) ^ j = C ((-1 : ℝ) ^ j) * X ^ j := by
    rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← C_pow]
  have h : a.comp (-X) = ∑ j ∈ a.support, C (a.coeff j * (-1) ^ j) * X ^ j := by
    rw [comp_eq_sum_left, Polynomial.sum]
    simp only [hPow, ← mul_assoc, ← C_mul]
  classical
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k ∈ a.support
  · rw [Finset.sum_eq_single_of_mem k hk]
    · simp [mul_comm]
    · intro j _ hj
      simp [hj.symm]
  · have hzero := notMem_support_iff.mp hk
    rw [hzero, mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    simp [show k ≠ j from fun e ↦ hk (e ▸ hj)]

/-- Coefficient of the cleared real pairing in the squared frequency. -/
def pairingCoeff (a b : ℝ[X]) (k : ℕ) : ℝ :=
  (-1) ^ k * (b * a.comp (-X)).coeff (2 * k)

private theorem imaginary_power (w : ℝ) (j : ℕ) :
    (axis w) ^ j = ((-(w ^ 2) : ℝ) : ℂ) ^ (j / 2) *
      (if j % 2 = 0 then 1 else axis w) := by
  have h : j = 2 * (j / 2) + j % 2 := by omega
  conv_lhs => rw [h]
  rw [pow_add, pow_mul, axis_pow_two, ofReal_neg]
  have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hmod with hmod | hmod <;> simp [hmod]

private theorem imaginary_real_power (w : ℝ) (j : ℕ) :
    ((axis w) ^ j).re = if j % 2 = 0 then (-1 : ℝ) ^ (j / 2) * (w ^ 2) ^ (j / 2) else 0 := by
  rw [imaginary_power, ← ofReal_pow]
  split
  · simp only [mul_one, ofReal_re]
    rw [show -(w ^ 2) = (-1 : ℝ) * w ^ 2 by ring, mul_pow]
  · simp only [axis, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      zero_mul, mul_zero, sub_zero]

theorem value_at_axis_as_pairing (a b : ℝ[X]) (w : ℝ) :
    Segment.pairing a b w = (Segment.value (b * a.comp (-X)) (axis w)).re := by
  have h : Segment.value (a.comp (-X)) (axis w) = star (Segment.value a (axis w)) := by
    have hs : star (axis w) = -(axis w) := star_axis w
    rw [← value_conj, hs]
    simp [Segment.value, eval₂_comp]
  rw [show Segment.value (b * a.comp (-X)) (axis w) =
    Segment.value b (axis w) * Segment.value (a.comp (-X)) (axis w) by simp [Segment.value],
    h]
  rfl

private theorem natDegree_reflect_argument_le (a : ℝ[X]) :
    (a.comp (-X)).natDegree ≤ a.natDegree := by
  exact (natDegree_comp_le (p := a) (q := -X)).trans (by simp)

private theorem sum_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j =
      ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    abel

/-- The ordinary cleared pairing is the squared-frequency polynomial with
these coefficients, including its exact endpoints. -/
theorem pairing_sum {n : ℕ} {a b : ℝ[X]} (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n) (w : ℝ) :
    Segment.pairing a b w = ∑ k ∈ Finset.range (n + 1), pairingCoeff a b k * (w ^ 2) ^ k := by
  let p := b * a.comp (-X)
  have hp : p.natDegree < 2 * (n + 1) :=
    (natDegree_mul_le).trans_lt (by
      have := (natDegree_reflect_argument_le a).trans ha
      omega)
  rw [value_at_axis_as_pairing]
  change (Segment.value p (axis w)).re = _
  unfold Segment.value
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hp]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Complex.coe_algebraMap,
    Complex.re_sum, Complex.re_ofReal_mul, imaginary_real_power]
  rw [sum_pairs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [pairingCoeff, p, show (2 * k) % 2 = 0 by omega,
    show (2 * k + 1) % 2 = 1 by omega, show (2 * k) / 2 = k by omega]
  ring

/-- The coefficient formula runs over all pairs with total degree `2k`.
Each pair contributes with the parity of its distance from the diagonal. -/
theorem pairingCoeff_sum (a b : ℝ[X]) (k : ℕ) :
    pairingCoeff a b k =
      ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ (k+j) * b.coeff (2 * k - j) * a.coeff j := by
  unfold pairingCoeff
  rw [mul_comm b, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l ↦ (a.comp (-X)).coeff j * b.coeff l) (2 * k), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_reflect_argument, pow_add]
  ring

/-- Symmetric distance expansion of a pairing coefficient. -/
theorem pairingCoeff_distance (a b : ℝ[X]) (k : ℕ) :
    pairingCoeff a b k = b.coeff k * a.coeff k +
      ∑ h ∈ Finset.range k, (-1 : ℝ) ^ (h + 1) *
        (b.coeff (k - (h + 1)) * a.coeff (k + h + 1) +
          a.coeff (k - (h + 1)) * b.coeff (k + h + 1)) := by
  let f (j : ℕ) := (-1 : ℝ) ^ (k + j) * b.coeff (2 * k - j) * a.coeff j
  rw [pairingCoeff_sum]
  change ∑ j ∈ Finset.range (2 * k + 1), f j = _
  rw [show 2 * k + 1 = (k + 1) + k by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hk : f k = b.coeff k * a.coeff k := by
    dsimp [f]
    rw [show k + k = 2 * k by omega, pow_mul, show (-1 : ℝ)^2 = 1 by norm_num,
      one_pow, one_mul, show 2*k-k = k by omega]
  rw [hk]
  let A := ∑ j ∈ Finset.range k, f j
  let B := ∑ j ∈ Finset.range k, f (k + 1 + j)
  change A + b.coeff k * a.coeff k + B = _
  rw [show A + b.coeff k * a.coeff k + B = b.coeff k * a.coeff k + (A+B) by abel]
  dsimp [A, B]
  rw [← Finset.sum_range_reflect f k, ← Finset.sum_add_distrib]
  apply congrArg (b.coeff k * a.coeff k + ·)
  apply Finset.sum_congr rfl
  intro h hh
  have hl := Finset.mem_range.mp hh
  dsimp [f]
  have h₁ : k + (k - 1 - h) = 2 * (k - (h + 1)) + (h + 1) := by omega
  have h₂ : k + (k + 1 + h) = 2 * k + (h + 1) := by omega
  have hsign (d : ℕ) : (-1 : ℝ) ^ (2 * d + (h + 1)) = (-1 : ℝ) ^ (h + 1) := by
    rw [pow_add, pow_mul, show (-1 : ℝ)^2 = 1 by norm_num, one_pow, one_mul]
  simp only [h₁, h₂, hsign]
  rw [show 2*k-(k-1-h) = k+h+1 by omega, show (k-1-h) = k-(h+1) by omega,
    show 2*k-(k+1+h) = k-(h+1) by omega, show k+1+h = k+h+1 by omega]
  ring

theorem RawBox.coeff_pos {n : ℕ} (K : RawBox n) {a : ℝ[X]} (ha : K.Contains a)
    (j : Fin (n + 1)) : 0 < a.coeff j :=
  (K.positive j).trans_le (ha.2 j).1

/-- The order-one and order-two cases require no width bound. -/
theorem synthesize_low_orders {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 2) (K : RawBox n)
    (hs : K.Stable) :
    ∃ b : ℝ[X], b.natDegree = n ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  have hn'' : n = 1 ∨ n = 2 := by omega
  rcases hn'' with rfl | rfl
  · let b : ℝ[X] := 1 + X
    have hdeg : b.natDegree = 1 := by unfold b; compute_degree!
    refine ⟨b, hdeg, fun a ha ↦ ?_⟩
    change Segment.FrequencySPR a b
    refine (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr fun w ↦ ?_
    rw [pairing_sum ha.1.le hdeg.le]
    have h2 : a.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; omega : a.natDegree < 2)
    norm_num [Finset.sum_range_succ, pairingCoeff_sum, b, h2, coeff_one, coeff_X]
    exact add_pos_of_pos_of_nonneg (K.coeff_pos ha 0)
      (mul_nonneg (K.coeff_pos ha 1).le (sq_nonneg _))
  · let B := (K.upper 0 + K.upper 2 + 1) / K.lower 1
    let b : ℝ[X] := 1 + C B * X + X ^ 2
    have hdeg : b.natDegree = 2 := by unfold b; compute_degree!
    refine ⟨b, hdeg, fun a ha ↦ ?_⟩
    change Segment.FrequencySPR a b
    refine (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr fun w ↦ ?_
    have hb : a.coeff 2 + a.coeff 0 < B * a.coeff 1 := by
      have h1 : 0 < K.lower (1 : Fin 3) := K.positive 1
      have hB : 0 < B := by
        dsimp [B]
        have h0 := (K.positive 0).trans_le (K.ordered 0)
        have h2 := (K.positive 2).trans_le (K.ordered 2)
        positivity
      calc
        _ ≤ K.upper 0 + K.upper 2 := by
          exact add_le_add (ha.2 (2 : Fin 3)).2 (ha.2 (0 : Fin 3)).2 |>.trans_eq (add_comm _ _)
        _ < B * K.lower 1 := by dsimp [B]; rw [div_mul_cancel₀ _ h1.ne']; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (ha.2 1).1 hB.le
    have h3 : a.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; omega : a.natDegree < 3)
    have h4 : a.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; omega : a.natDegree < 4)
    rw [pairing_sum ha.1.le hdeg.le]
    have he : ∑ k ∈ Finset.range (2 + 1), pairingCoeff a b k * (w ^ 2) ^ k =
          a.coeff 0 + (B * a.coeff 1 - a.coeff 2 - a.coeff 0) * w^2 + a.coeff 2 * w^4 := by
      norm_num [Finset.sum_range_succ, pairingCoeff_sum, b, h3, h4, coeff_one, coeff_X]
      ring
    rw [he]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (K.coeff_pos ha 0) (mul_nonneg (by linarith) (sq_nonneg _)))
      (mul_nonneg (K.coeff_pos ha 2).le (by positivity))

end
end SPR.General.WideBoxes
