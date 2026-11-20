import SPR.General.Boxes

/-!
# Ordinary boxes with a positive variable leading coefficient

Endpoints are indexed by ascending power, including the constant and leading
coefficients. The width condition of A70 is imposed only on the interior
indices and allows equality with the threshold.
-/
namespace SPR.General.WideBoxes

open Polynomial

/-- An ordinary independent positive coefficient box of order `n`. -/
structure RawBox (n : ℕ) where
  lower : Fin (n + 1) → ℝ
  upper : Fin (n + 1) → ℝ
  positive : ∀ j, 0 < lower j
  ordered : ∀ j, lower j ≤ upper j

/-- A polynomial from its ascending coefficient vector. -/
noncomputable def polynomial {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ)

@[simp] theorem polynomial_coeff {n : ℕ} (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (polynomial c).coeff i = c i := by
  classical
  simp [polynomial, finsetSum_coeff, Fin.val_inj]

theorem polynomial_degree_le {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (polynomial c).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

theorem polynomial_degree {n : ℕ} (c : Fin (n + 1) → ℝ) (h : c (Fin.last n) ≠ 0) :
    (polynomial c).natDegree = n :=
  (polynomial_degree_le c).antisymm (le_natDegree_of_ne_zero (by
    change (polynomial c).coeff (Fin.last n : ℕ) ≠ 0
    rwa [polynomial_coeff]))

/-- All coefficients have their independent closed interval constraints. -/
def RawBox.Contains {n : ℕ} (K : RawBox n) (a : ℝ[X]) : Prop :=
  a.natDegree = n ∧ ∀ j, K.lower j ≤ a.coeff (j : Fin (n + 1)) ∧ a.coeff j ≤ K.upper j

/-- All members have their complex roots strictly in the left half-plane. -/
def RawBox.Stable {n : ℕ} (K : RawBox n) : Prop :=
  ∀ a, K.Contains a → IsHurwitz a

/-- The upper-to-lower ratio condition of A70 at every interior coefficient. -/
def RawBox.Wide {n : ℕ} (K : RawBox n) : Prop :=
  ∀ j : Fin (n + 1), 0 < (j : ℕ) → (j : ℕ) < n → 100000 * K.lower j ≤ K.upper j

theorem RawBox.contains_polynomial {n : ℕ} (K : RawBox n) (c : Fin (n + 1) → ℝ)
    (hc : ∀ j, K.lower j ≤ c j ∧ c j ≤ K.upper j) : K.Contains (polynomial c) := by
  exact ⟨polynomial_degree c ((K.positive _).trans_le (hc _).1).ne',
    fun j ↦ by simpa only [polynomial_coeff] using hc j⟩

/-- Exact all-order synthesis proposition of A70, including variable endpoints. -/
def UniformSynthesis : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K : RawBox n, K.Stable → K.Wide →
    ∃ b : ℝ[X], b.natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w

end SPR.General.WideBoxes
