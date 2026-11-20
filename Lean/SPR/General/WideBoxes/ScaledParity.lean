import SPR.General.WideBoxes.ParityBlocks
import SPR.General.WideBoxes.ParityTail

/-!
# Normalized parity blocks and omitted terms

The algebraic interface exposes the exact finite tails and their
derivatives. It allows independent proofs of coefficient size and of
the geometry of the two retained terms.
-/
namespace SPR.General.WideBoxes

open Polynomial Set

noncomputable section

/-- Signed coefficient in the lower ladder, in local units. -/
def parityLow (p : ℝ[X]) (j h : ℕ) (T C : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (h+k) * p.coeff (j-2*(h+k)) * T^(-(↑(h+k) : ℤ)) / C

/-- Signed coefficient in the upper ladder, in local units. -/
def parityHigh (p : ℝ[X]) (j h : ℕ) (T C : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (h+k) * p.coeff (j+2*(h+k)) * T^(h+k) / C

/-- Exact scaled parity block, with no Taylor approximation. -/
theorem scaled_parityBlock (n : ℕ) (p : ℝ[X]) (j : ℕ) (T C v : ℝ) :
    parityBlock n p j (T*v) / C =
      p.coeff j / C +
        powerTail (parityLow p j 1 T C) (j/2) 1 (-1) v +
        powerTail (parityHigh p j 1 T C) ((n-j)/2) 1 1 v := by
  unfold parityBlock powerTail parityLow parityHigh
  rw [add_div, add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_zpow]
    push_cast
    ring
  · apply Finset.sum_congr rfl
    intro k _
    simp only [one_mul, zpow_natCast, mul_pow, add_comm 1 k]
    ring

/-- Extract the leading inverse term from the lower ladder. -/
theorem powerTail_low_succ (p : ℝ[X]) (j h m : ℕ) (T C v : ℝ) :
    powerTail (parityLow p j h T C) (m+1) h (-1) v =
      parityLow p j h T C 0 * v^(-(h : ℤ)) +
        powerTail (parityLow p j (h+1) T C) m (h+1) (-1) v := by
  rw [powerTail, Finset.sum_range_succ']
  simp only [add_zero, neg_one_mul, add_comm (∑ k ∈ Finset.range m, _), powerTail]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show h+(k+1)=h+1+k by omega]
  unfold parityLow
  rw [show h+(k+1)=h+1+k by omega]

/-- Extract the leading linear term from the upper ladder. -/
theorem powerTail_high_succ (p : ℝ[X]) (j h m : ℕ) (T C v : ℝ) :
    powerTail (parityHigh p j h T C) (m+1) h 1 v =
      parityHigh p j h T C 0 * v^h +
        powerTail (parityHigh p j (h+1) T C) m (h+1) 1 v := by
  rw [powerTail, Finset.sum_range_succ']
  simp only [add_zero, one_mul, zpow_natCast,
    add_comm (∑ k ∈ Finset.range m, _), powerTail]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold parityHigh
  rw [show h+(k+1)=h+1+k by omega]

/-- A finite nonnegative ladder bound obtained by iterating the
adjacent coefficient ratio. The first coefficient may be absent. -/
theorem ladder_bound {f : ℕ → ℝ} {m : ℕ} {A q : ℝ} (hq : 0 ≤ q)
    (hfirst : 0 < m → f 0 ≤ A)
    (hnext : ∀ j, j+1 < m → f (j+1) ≤ q * f j) :
    ∀ j < m, f j ≤ A*q^j := by
  intro j
  induction j with
  | zero => simpa using hfirst
  | succ j ih =>
    intro hj
    calc
      _ ≤ q*f j := hnext j hj
      _ ≤ q*(A*q^j) := mul_le_mul_of_nonneg_left (ih (by omega)) hq
      _ = _ := by rw [pow_succ]; ring

end
end SPR.General.WideBoxes
