import SPR.General.WideBoxes.ScaledParity

/-!
# Quantitative bounds for normalized parity ladders

The normalized coefficients can be bounded by actual coefficients or
by upper endpoints. Only a first coefficient and one adjacent ratio
inequality from the respective ladder are needed.
-/
namespace SPR.General.WideBoxes

open Polynomial

noncomputable section

theorem parityLow_abs_le {p : ℝ[X]} {u : ℕ → ℝ} {j h k : ℕ} {T C : ℝ}
    (hT : 0 < T) (hC : 0 < C) (hu : |p.coeff (j-2*(h+k))| ≤ u (j-2*(h+k))) :
    |parityLow p j h T C k| ≤ u (j-2*(h+k)) * (T⁻¹)^(h+k) / C := by
  unfold parityLow
  rw [zpow_neg, zpow_natCast, ← inv_pow, abs_div, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hC,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hT.le) _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) hC.le

theorem parityHigh_abs_le {p : ℝ[X]} {u : ℕ → ℝ} {j h k : ℕ} {T C : ℝ}
    (hT : 0 < T) (hC : 0 < C) (hu : |p.coeff (j+2*(h+k))| ≤ u (j+2*(h+k))) :
    |parityHigh p j h T C k| ≤ u (j+2*(h+k)) * T^(h+k) / C := by
  unfold parityHigh
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hC, abs_of_nonneg (pow_nonneg hT.le _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) hC.le

/-- A bound on the lower ladder from successive coefficient inequalities. -/
theorem parityLow_geometric {p : ℝ[X]} {u : ℕ → ℝ} {j h m : ℕ} {T C A q : ℝ}
    (hT : 0 < T) (hC : 0 < C) (hq : 0 ≤ q)
    (hu : ∀ k < m, |p.coeff (j-2*(h+k))| ≤ u (j-2*(h+k)))
    (hfirst : 0 < m → u (j-2*h) ≤ A*(C*T^h))
    (hstep : ∀ k, k+1 < m → u (j-2*(h+(k+1))) ≤ q*T*u (j-2*(h+k))) :
    ∀ k < m, |parityLow p j h T C k| ≤ A*q^k := by
  let f (k : ℕ) := u (j-2*(h+k)) * T⁻¹^(h+k) / C
  have hf0 (hh : 0 < m) : f 0 ≤ A := by
    dsimp [f]
    rw [div_le_iff₀ hC, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hT _)]
    simpa only [mul_assoc] using hfirst hh
  have hfs (k : ℕ) (hk : k+1 < m) : f (k+1) ≤ q*f k := by
    dsimp [f]
    have hn := mul_le_mul_of_nonneg_right (hstep k hk)
      (pow_nonneg (inv_nonneg.mpr hT.le) (h+(k+1)))
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hC]
    convert hn using 1
    rw [show h+(k+1)=h+k+1 by omega, pow_succ]
    field_simp [hT.ne']
    <;> ring
  exact fun k hk ↦ (parityLow_abs_le hT hC (hu k hk)).trans
    (ladder_bound hq hf0 hfs k hk)

/-- A bound on the upper ladder from successive coefficient inequalities. -/
theorem parityHigh_geometric {p : ℝ[X]} {u : ℕ → ℝ} {j h m : ℕ} {T C A q : ℝ}
    (hT : 0 < T) (hC : 0 < C) (hq : 0 ≤ q)
    (hu : ∀ k < m, |p.coeff (j+2*(h+k))| ≤ u (j+2*(h+k)))
    (hfirst : 0 < m → u (j+2*h)*T^h ≤ A*C)
    (hstep : ∀ k, k+1 < m → T*u (j+2*(h+(k+1))) ≤ q*u (j+2*(h+k))) :
    ∀ k < m, |parityHigh p j h T C k| ≤ A*q^k := by
  let f (k : ℕ) := u (j+2*(h+k))*T^(h+k)/C
  have hf0 (hh : 0 < m) : f 0 ≤ A := (div_le_iff₀ hC).2 (by simpa [f] using hfirst hh)
  have hfs (k : ℕ) (hk : k+1 < m) : f (k+1) ≤ q*f k := by
    dsimp [f]
    have hn := mul_le_mul_of_nonneg_right (hstep k hk) (pow_nonneg hT.le (h+k))
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hC]
    convert hn using 1
    · rw [show h+(k+1)=h+k+1 by omega, pow_succ]
      ring
    · ring
  exact fun k hk ↦ (parityHigh_abs_le hT hC (hu k hk)).trans
    (ladder_bound hq hf0 hfs k hk)

end
end SPR.General.WideBoxes
