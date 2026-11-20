import SPR.Segment.Definitions

/-!
# Independent coefficient boxes and the original SPR proposition

The leading coefficient is fixed at one. All lower coefficients vary
independently in closed intervals. The failure statement quantifies over
every nonzero numerator of degree at most the denominator order.
-/
namespace SPR.General

open Polynomial
open scoped BigOperators

/-- Closed intervals for the coefficients in ascending order. -/
structure Box (n : ℕ) where
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  ordered : ∀ j, lower j ≤ upper j

/-- The ordinary monic polynomial associated with a lower coefficient vector. -/
noncomputable def monicPoly {n : ℕ} (a : Fin n → ℝ) : ℝ[X] :=
  X ^ n + ∑ j : Fin n, C (a j) * X ^ (j : ℕ)

theorem coeff_monicPoly {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    (monicPoly a).coeff j = a j := by
  classical
  simp [monicPoly, finsetSum_coeff, coeff_X_pow, j.isLt.ne, Fin.val_inj]

theorem monicPoly_degree {n : ℕ} (a : Fin n → ℝ) :
    (monicPoly a).Monic ∧ (monicPoly a).natDegree = n := by
  have hsum : (∑ j : Fin n, C (a j) * X ^ (j : ℕ)).natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans j.isLt.le
  have hn : (monicPoly a).natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le (by simp) hsum)
  have hc : (monicPoly a).coeff n = 1 := by
    simp [monicPoly, finsetSum_coeff, fun j : Fin n ↦ j.isLt.ne']
  have hd := hn.antisymm (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  exact ⟨by simpa [Monic, leadingCoeff, hd] using hc, hd⟩

/-- A member is a monic, exactly order-`n` polynomial within all the lower-coefficient intervals. -/
def Box.Contains {n : ℕ} (K : Box n) (a : ℝ[X]) : Prop :=
  a.Monic ∧ a.natDegree = n ∧
    ∀ j : Fin n, K.lower j ≤ a.coeff j ∧ a.coeff j ≤ K.upper j

theorem Box.contains_monicPoly {n : ℕ} (K : Box n) (a : Fin n → ℝ)
    (ha : ∀ j, K.lower j ≤ a j ∧ a j ≤ K.upper j) : K.Contains (monicPoly a) := by
  exact ⟨(monicPoly_degree a).1, (monicPoly_degree a).2,
    fun j ↦ by simpa only [coeff_monicPoly] using ha j⟩

theorem eq_monicPoly_of_monic {n : ℕ} {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = n) :
    a = monicPoly (n := n) (fun j ↦ a.coeff j) := by
  ext j
  rcases lt_trichotomy j n with h | h | h
  · exact (coeff_monicPoly (fun j : Fin n ↦ a.coeff j) ⟨j, h⟩).symm
  · subst j
    exact (show a.coeff n = 1 by rw [← hd, coeff_natDegree, hm.leadingCoeff]).trans
      (show (monicPoly (fun j : Fin n ↦ a.coeff j)).coeff n = 1 by
        let c : Fin n → ℝ := fun j ↦ a.coeff j
        change (monicPoly c).coeff n = 1
        calc
          _ = (monicPoly c).coeff (monicPoly c).natDegree :=
            congrArg (monicPoly c).coeff (monicPoly_degree c).2.symm
          _ = 1 := (monicPoly_degree c).1).symm
  · rw [coeff_eq_zero_of_natDegree_lt (hd ▸ h),
      coeff_eq_zero_of_natDegree_lt ((monicPoly_degree _).2 ▸ h)]

/-- All members of the entire closed box are strictly Hurwitz. -/
def Box.Stable {n : ℕ} (K : Box n) : Prop :=
  ∀ a : ℝ[X], K.Contains a → IsHurwitz a

/-- Every non-leading interval has strictly positive width and rational endpoints. -/
def Box.FullWidthRational {n : ℕ} (K : Box n) : Prop :=
  ∀ j : Fin n, K.lower j < K.upper j ∧
    ∃ l u : ℚ, K.lower j = l ∧ K.upper j = u

/-- Real part of the original transfer ratio at the real frequency `w`. -/
noncomputable def ratioRe (a b : ℝ[X]) (w : ℝ) : ℝ :=
  let s : ℂ := Complex.I * (w : ℂ)
  (b.eval₂ (algebraMap ℝ ℂ) s / a.eval₂ (algebraMap ℝ ℂ) s).re

/-- Original `Pₙ`, allowing degenerate intervals and requiring exact numerator degree. -/
def P (n : ℕ) : Prop :=
  ∀ K : Box n, K.Stable →
    ∃ b : ℝ[X], b.natDegree = n ∧
      ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w

/-- A strict negative witness at positive frequency for each admissible nonzero numerator. -/
def Box.ExcludesWeak {n : ℕ} (K : Box n) : Prop :=
  ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ n →
    ∃ a : ℝ[X], K.Contains a ∧ ∃ w : ℝ, 0 < w ∧ ratioRe a b w < 0

theorem not_P_of_excludesWeak {n : ℕ} (hn : 0 < n) {K : Box n}
    (hs : K.Stable) (he : K.ExcludesWeak) : ¬ P n := by
  intro h
  obtain ⟨b, hb, hpos⟩ := h K hs
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
    omega
  obtain ⟨a, ha, w, _, hw⟩ := he b hb0 hb.le
  exact hw.not_gt (hpos a ha w)

end SPR.General
