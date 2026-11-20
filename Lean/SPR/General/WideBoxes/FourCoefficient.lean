import SPR.General.WideBoxes.Definitions

/-!
# The strict four-coefficient inequality for Hurwitz polynomials

The inequality is preserved when a positive coefficient sequence is
convolved with a Hurwitz linear or quadratic factor. Factorization over
the reals then gives the inequality at every interior index.
-/
namespace SPR.General.WideBoxes

open Polynomial

/-- Extended coefficient sequence, zero at every negative index. -/
noncomputable def coeffAt (p : ℝ[X]) (i : ℤ) : ℝ :=
  if 0 ≤ i then p.coeff i.toNat else 0

@[simp] theorem coeffAt_nat (p : ℝ[X]) (i : ℕ) : coeffAt p i = p.coeff i := by
  simp [coeffAt]

theorem coeffAt_eq_zero {p : ℝ[X]} {i : ℤ}
    (h : i < 0 ∨ (p.natDegree : ℤ) < i) : coeffAt p i = 0 := by
  rcases h with h | h
  · simp [coeffAt, h.not_ge]
  · rw [coeffAt, if_pos (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeffAt_pos {p : ℝ[X]} (hp : IsHurwitz p) (h : 0 < p.leadingCoeff)
    {i : ℤ} (hi : 0 ≤ i) (hj : i ≤ (p.natDegree : ℤ)) : 0 < coeffAt p i := by
  rw [coeffAt, if_pos hi]
  exact Hurwitz.hurwitz_coeff_pos hp h i.toNat (by omega)

private theorem coeffAt_nonneg {p : ℝ[X]} (hp : IsHurwitz p) (h : 0 < p.leadingCoeff)
    (i : ℤ) : 0 ≤ coeffAt p i := by
  by_cases hi : 0 ≤ i ∧ i ≤ (p.natDegree : ℤ)
  · exact (coeffAt_pos hp h hi.1 hi.2).le
  · rw [coeffAt_eq_zero (by omega)]

/-- The ascending four-coefficient determinant at index `i`. -/
noncomputable def minor (a : ℤ → ℝ) (i : ℤ) : ℝ :=
  a i * a (i + 1) - a (i - 1) * a (i + 2)

private theorem minor_nonneg {p : ℝ[X]} (hp : IsHurwitz p) (h : 0 < p.leadingCoeff)
    (hd : ∀ i : ℤ, 1 ≤ i → i + 2 ≤ (p.natDegree : ℤ) → 0 < minor (coeffAt p) i)
    (i : ℤ) : 0 ≤ minor (coeffAt p) i := by
  by_cases hi : 1 ≤ i ∧ i + 2 ≤ (p.natDegree : ℤ)
  · exact (hd i hi.1 hi.2).le
  · rcases not_and_or.mp hi with h₁ | h₂
    · rw [minor, coeffAt_eq_zero (Or.inl (by omega) : i - 1 < 0 ∨ _), zero_mul, sub_zero]
      exact mul_nonneg (coeffAt_nonneg hp h _) (coeffAt_nonneg hp h _)
    · rw [minor, coeffAt_eq_zero (Or.inr (by omega) : _ ∨ (p.natDegree : ℤ) < i + 2),
        mul_zero, sub_zero]
      exact mul_nonneg (coeffAt_nonneg hp h _) (coeffAt_nonneg hp h _)

private theorem square_gap {p : ℝ[X]} (hp : IsHurwitz p) (h : 0 < p.leadingCoeff)
    (hh : ∀ i, 0 ≤ minor (coeffAt p) i) (i : ℤ) :
    0 ≤ coeffAt p i ^ 2 - coeffAt p (i - 2) * coeffAt p (i + 2) := by
  by_cases hi : 0 ≤ i - 2 ∧ i + 2 ≤ (p.natDegree : ℤ)
  · have h₁ := hh (i - 1)
    have h₂ := hh i
    simp only [minor, sub_add_cancel, show i - 1 - 1 = i - 2 by omega,
      show i - 1 + 2 = i + 1 by omega] at h₁ h₂
    have ha := coeffAt_pos hp h (i := i - 1) (by omega) (by omega)
    have hb := coeffAt_pos hp h (i := i + 1) (by omega) (by omega)
    have hmul := mul_le_mul (sub_nonneg.mp h₁) (sub_nonneg.mp h₂)
      (mul_nonneg (coeffAt_nonneg hp h _) (coeffAt_nonneg hp h _))
      (mul_nonneg (coeffAt_nonneg hp h _) (coeffAt_nonneg hp h _))
    have hle : (coeffAt p (i - 2) * coeffAt p (i + 2)) *
        (coeffAt p (i - 1) * coeffAt p (i + 1)) ≤
        coeffAt p i ^ 2 * (coeffAt p (i - 1) * coeffAt p (i + 1)) := by
      convert hmul using 1 <;> ring
    exact sub_nonneg.mpr (le_of_mul_le_mul_right hle (mul_pos ha hb))
  · rcases not_and_or.mp hi with hi | hi
    · rw [coeffAt_eq_zero (Or.inl (by omega) : i - 2 < 0 ∨ _), zero_mul, sub_zero]
      exact sq_nonneg _
    · rw [coeffAt_eq_zero (Or.inr (by omega) : _ ∨ (p.natDegree : ℤ) < i + 2),
        mul_zero, sub_zero]
      exact sq_nonneg _

private theorem pair_gap {p : ℝ[X]} (hp : IsHurwitz p) (h : 0 < p.leadingCoeff)
    (hh : ∀ i, 0 ≤ minor (coeffAt p) i) (i : ℤ) :
    0 ≤ coeffAt p (i - 2) * coeffAt p (i + 1) -
      coeffAt p (i - 3) * coeffAt p (i + 2) := by
  by_cases hi : 0 ≤ i - 3 ∧ i + 2 ≤ (p.natDegree : ℤ)
  · have h₁ := hh (i - 2)
    have h₂ := hh i
    simp only [minor, show i - 2 + 1 = i - 1 by omega,
      show i - 2 - 1 = i - 3 by omega, sub_add_cancel] at h₁ h₂
    have ha := coeffAt_pos hp h (i := i - 1) (by omega) (by omega)
    have hb := coeffAt_pos hp h (i := i) (by omega) (by omega)
    have hmul := mul_le_mul (sub_nonneg.mp h₁) (sub_nonneg.mp h₂)
      (mul_nonneg (coeffAt_nonneg hp h _) (coeffAt_nonneg hp h _))
      (mul_nonneg (coeffAt_nonneg hp h _) (coeffAt_nonneg hp h _))
    have hle : (coeffAt p (i - 3) * coeffAt p (i + 2)) *
        (coeffAt p (i - 1) * coeffAt p i) ≤
        (coeffAt p (i - 2) * coeffAt p (i + 1)) *
          (coeffAt p (i - 1) * coeffAt p i) := by
      convert hmul using 1 <;> ring
    exact sub_nonneg.mpr (le_of_mul_le_mul_right hle (mul_pos ha hb))
  · rcases not_and_or.mp hi with hi | hi
    · rw [coeffAt_eq_zero (Or.inl (by omega) : i - 3 < 0 ∨ _), zero_mul, sub_zero]
      exact mul_nonneg (coeffAt_nonneg hp h _) (coeffAt_nonneg hp h _)
    · rw [coeffAt_eq_zero (Or.inr (by omega) : _ ∨ (p.natDegree : ℤ) < i + 2),
        mul_zero, sub_zero]
      exact mul_nonneg (coeffAt_nonneg hp h _) (coeffAt_nonneg hp h _)

private theorem coeffAt_add (p q : ℝ[X]) (i : ℤ) :
    coeffAt (p + q) i = coeffAt p i + coeffAt q i := by
  unfold coeffAt
  split <;> simp

private theorem coeffAt_C_mul (p : ℝ[X]) (c : ℝ) (i : ℤ) :
    coeffAt (C c * p) i = c * coeffAt p i := by
  unfold coeffAt
  split <;> simp

private theorem coeffAt_X_pow_mul (p : ℝ[X]) (n : ℕ) (i : ℤ) :
    coeffAt (X ^ n * p) i = coeffAt p (i - (n : ℤ)) := by
  by_cases hi : 0 ≤ i
  · rw [coeffAt, if_pos hi, coeff_X_pow_mul']
    by_cases h : n ≤ i.toNat
    · rw [if_pos h, coeffAt, if_pos (by omega), show (i - (n : ℤ)).toNat = i.toNat - n by omega]
    · rw [if_neg h, coeffAt, if_neg (by omega)]
  · rw [coeffAt, if_neg hi, coeffAt, if_neg (by omega)]

private theorem coeffAt_quadratic_mul (p : ℝ[X]) (c d e : ℝ) (i : ℤ) :
    coeffAt ((C c + C d * X + C e * X ^ 2) * p) i =
      c * coeffAt p i + d * coeffAt p (i - 1) + e * coeffAt p (i - 2) := by
  have hX : coeffAt (X * p) i = coeffAt p (i - 1) := by
    simpa using coeffAt_X_pow_mul p 1 i
  simp only [add_mul, coeffAt_add, mul_assoc, coeffAt_C_mul, hX, coeffAt_X_pow_mul]
  rfl

private theorem minor_conv (a : ℤ → ℝ) (c d e : ℝ) (i : ℤ) :
    minor (fun j ↦ c * a j + d * a (j - 1) + e * a (j - 2)) i =
      c ^ 2 * minor a i + d ^ 2 * minor a (i - 1) + e ^ 2 * minor a (i - 2) +
      c * d * (a i ^ 2 - a (i - 2) * a (i + 2)) +
      d * e * (a (i - 1) ^ 2 - a (i - 3) * a (i + 1)) +
      c * e * (a (i - 2) * a (i + 1) - a (i - 3) * a (i + 2)) := by
  simp only [minor, add_sub_cancel_right, sub_add_cancel]
  ring_nf

private theorem minor_mul_of_small_degree {q p : ℝ[X]} (hq : IsHurwitz q)
    (hp : IsHurwitz p) (hqc : 0 < q.leadingCoeff) (hpc : 0 < p.leadingCoeff)
    (hq1 : 1 ≤ q.natDegree) (hq2 : q.natDegree ≤ 2)
    (hmins : ∀ i : ℤ, 1 ≤ i → i + 2 ≤ (p.natDegree : ℤ) → 0 < minor (coeffAt p) i)
    (i : ℤ) (hi : 1 ≤ i) (hid : i + 2 ≤ ((q * p).natDegree : ℤ)) :
    0 < minor (coeffAt (q * p)) i := by
  have hnq : q ≠ 0 := leadingCoeff_ne_zero.mp hqc.ne'
  have hnp : p ≠ 0 := leadingCoeff_ne_zero.mp hpc.ne'
  rw [natDegree_mul hnq hnp] at hid
  have hi' : i ≤ (p.natDegree : ℤ) := by omega
  have hq0 := Hurwitz.hurwitz_coeff_pos hq hqc 0 (Nat.zero_le _)
  have hq₁ := Hurwitz.hurwitz_coeff_pos hq hqc 1 hq1
  have hq₂ : 0 ≤ q.coeff 2 := coeffAt_nat q 2 ▸ coeffAt_nonneg hq hqc (2 : ℕ)
  let a := coeffAt p
  let c := q.coeff 0
  let d := q.coeff 1
  let e := q.coeff 2
  have hqeq : q = C c + C d * X + C e * X ^ 2 := by
    nth_rw 1 [q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    simp [c, d, e, Finset.sum_range_succ]
  have hh (j : ℤ) : 0 ≤ minor a j := minor_nonneg hp hpc hmins j
  have hsq (j : ℤ) : 0 ≤ a j ^ 2 - a (j - 2) * a (j + 2) := square_gap hp hpc hh j
  have hpair : 0 ≤ a (i - 2) * a (i + 1) - a (i - 3) * a (i + 2) := pair_gap hp hpc hh i
  have hrewrite : coeffAt (q * p) = fun j ↦ c * a j + d * a (j - 1) + e * a (j - 2) := by
    funext j
    conv_lhs => rw [hqeq]
    exact coeffAt_quadratic_mul p c d e j
  rw [hrewrite, minor_conv]
  have hc : 0 < c := hq0
  have hd : 0 < d := hq₁
  have he : 0 ≤ e := hq₂
  have h₂ := mul_nonneg (sq_nonneg d) (hh (i - 1))
  have h₃ := mul_nonneg (sq_nonneg e) (hh (i - 2))
  have h₅ := mul_nonneg (mul_nonneg hd.le he) (by
    simpa only [show i - 1 - 2 = i - 3 by omega, show i - 1 + 2 = i + 1 by omega]
      using hsq (i - 1))
  have h₆ := mul_nonneg (mul_nonneg hc.le he) hpair
  by_cases hmid : i + 2 ≤ (p.natDegree : ℤ)
  · have h₁ := mul_pos (sq_pos_of_pos hc) (hmins i hi hmid)
    have h₄ := mul_nonneg (mul_nonneg hc.le hd.le) (hsq i)
    linarith
  · have hzero : a (i + 2) = 0 := coeffAt_eq_zero (Or.inr (by omega))
    have hai : 0 < a i := coeffAt_pos hp hpc (by omega) hi'
    have h₄ : 0 < c * d * (a i ^ 2 - a (i - 2) * a (i + 2)) := by
      rw [hzero, mul_zero, sub_zero]
      exact mul_pos (mul_pos hc hd) (sq_pos_of_pos hai)
    have h₁ := mul_nonneg (sq_nonneg c) (hh i)
    linarith

private theorem stable_factor {q p : ℝ[X]} (h : IsHurwitz (q * p)) :
    IsHurwitz q ∧ IsHurwitz p := by
  constructor <;> intro z hz <;> apply h z <;>
    simp_all only [Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, mul_zero, zero_mul]

/-- Every strictly Hurwitz real polynomial with positive leading coefficient
has strictly positive four-coefficient determinants at all eligible indices. -/
theorem hurwitz_minor_pos {p : ℝ[X]} (hp : IsHurwitz p) (hc : 0 < p.leadingCoeff)
    (i : ℤ) (hi : 1 ≤ i) (hid : i + 2 ≤ (p.natDegree : ℤ)) :
    0 < minor (coeffAt p) i := by
  have H (m : ℕ) : ∀ (p : ℝ[X]), p.natDegree = m → IsHurwitz p → 0 < p.leadingCoeff →
      ∀ (i : ℤ), 1 ≤ i → i + 2 ≤ (m : ℤ) → 0 < minor (coeffAt p) i := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro p hm hp hl i hi hd
      have hp0 := leadingCoeff_ne_zero.mp hl.ne'
      have hnu : ¬ IsUnit p := fun h ↦ by
        have := natDegree_eq_zero_of_isUnit h
        omega
      obtain ⟨q, hq, f, hfactor⟩ := WfDvdMonoid.exists_irreducible_factor hnu hp0
      have hf0 : f ≠ 0 := by
        intro hf
        exact hp0 (by simp [hfactor, hf])
      have hqLc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq.ne_zero
      have hq1 : 1 ≤ q.natDegree := Nat.one_le_iff_ne_zero.mpr
        (fun hz ↦ hq.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [degree_eq_natDegree hq.ne_zero, hz, Nat.cast_zero])))
      let Q := C (q.leadingCoeff⁻¹) * q
      let F := C q.leadingCoeff * f
      have hQF : Q * F = p := by
        calc
          Q * F = (C q.leadingCoeff⁻¹ * C q.leadingCoeff) * (q * f) := by dsimp [Q, F]; ring
          _ = p := by rw [← C_mul, inv_mul_cancel₀ hqLc, C_1, one_mul, ← hfactor]
      have hQlc : Q.leadingCoeff = 1 := by
        simp [Q, leadingCoeff_mul, inv_mul_cancel₀ hqLc]
      have hFlc : 0 < F.leadingCoeff := by
        rw [← hQF, leadingCoeff_mul, hQlc, one_mul] at hl
        exact hl
      have hQdeg : Q.natDegree = q.natDegree := by
        simp [Q, natDegree_mul, hq.ne_zero, hqLc]
      have hFdeg : F.natDegree = f.natDegree := by
        simp [F, natDegree_mul, hf0, hqLc]
      have hFsmall : F.natDegree < m := by
        rw [hFdeg, ← hm, hfactor, natDegree_mul hq.ne_zero hf0]
        omega
      have hs := stable_factor (show IsHurwitz (Q * F) by rwa [hQF])
      rw [← hQF]
      apply minor_mul_of_small_degree hs.1 hs.2 (by simp [hQlc]) hFlc
        (hQdeg ▸ hq1) (hQdeg ▸ hq.natDegree_le_two)
        (ih F.natDegree hFsmall F rfl hs.2 hFlc) i hi
      rwa [hQF, hm]
  exact H p.natDegree p rfl hp hc i hi hid

/-- The four independently attainable endpoints satisfy the strict A63 bound. -/
theorem RawBox.four_coefficient {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (i : ℕ) (hi : 1 ≤ i) (hn : i + 2 ≤ n) :
    K.upper ⟨i - 1, by omega⟩ * K.upper ⟨i + 2, by omega⟩ <
      K.lower ⟨i, by omega⟩ * K.lower ⟨i + 1, by omega⟩ := by
  let c (j : Fin (n + 1)) := if (j : ℕ) = i ∨ (j : ℕ) = i + 1 then K.lower j else K.upper j
  have hm : K.Contains (polynomial c) := K.contains_polynomial c (by
    intro j
    dsimp [c]
    split
    · exact ⟨le_rfl, K.ordered j⟩
    · exact ⟨K.ordered j, le_rfl⟩)
  have hlc : 0 < (polynomial c).leadingCoeff := by
    rw [leadingCoeff, hm.1]
    exact (K.positive (Fin.last n)).trans_le (hm.2 (Fin.last n)).1
  have h := hurwitz_minor_pos (hs _ hm) hlc (i : ℤ) (by omega) (by rw [hm.1]; omega)
  unfold minor at h
  have h := sub_pos.mp h
  rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega,
    show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega,
    show (i : ℤ) + 2 = ((i + 2 : ℕ) : ℤ) by omega] at h
  simp only [coeffAt_nat] at h
  let i₀ : Fin (n + 1) := ⟨i - 1, by omega⟩
  let i₁ : Fin (n + 1) := ⟨i, by omega⟩
  let i₂ : Fin (n + 1) := ⟨i + 1, by omega⟩
  let i₃ : Fin (n + 1) := ⟨i + 2, by omega⟩
  change (polynomial c).coeff i₀ * (polynomial c).coeff i₃ <
    (polynomial c).coeff i₁ * (polynomial c).coeff i₂ at h
  simp only [polynomial_coeff] at h
  simpa [i₀, i₁, i₂, i₃, c, show i - 1 ≠ i by omega,
    show i - 1 ≠ i + 1 by omega, show i + 2 ≠ i by omega, show i + 2 ≠ i + 1 by omega] using h

end SPR.General.WideBoxes
