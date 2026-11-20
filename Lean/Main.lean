import SPR.N10.LowerMoment
import SPR.General.LowEndPropagation
import SPR.General.WeakStrictification
import SPR.General.WideBoxes.Synthesis

/-! # Public theorems about ordinary interval boxes -/

namespace SPR.N10.Direct

/-- B17a's explicit rational box has strict Hurwitz stability throughout
and excludes every nonzero numerator of degree at most ten on its twelve tests. -/
theorem counterexample :
    N10.box.FullWidthRational ∧ N10.box.Stable ∧
      ∀ b : Polynomial ℝ, b ≠ 0 → b.natDegree ≤ 10 →
        ∃ i : Fin 12, 0 < N10.frequency i ∧ N10.box.Contains (N10.denominator i) ∧
          General.ratioRe (N10.denominator i) b (N10.frequency i) < 0 := by
  refine ⟨N10.fullWidthRational, N10.stable, ?_⟩
  intro b hb hdegree
  obtain ⟨i, hi⟩ := N10.negative_test b hb hdegree
  exact ⟨i, N10.frequency_pos i, N10.denominator_mem i, hi⟩

/-- The original strictly positive real synthesis statement fails at order ten. -/
theorem not_P : ¬ General.P 10 :=
  General.not_P_of_excludesWeak (by decide) N10.stable N10.excludesWeak

end SPR.N10.Direct

namespace SPR.General.Direct

/-- For every order at least ten, a full-width rational ordinary monic box
has only strictly Hurwitz members. Every nonzero numerator of degree at most
the box order has a strictly negative ratio on a member at positive frequency. -/
theorem counterexample {n : ℕ} (hn : 10 ≤ n) :
    ∃ K : Box n, K.FullWidthRational ∧ K.Stable ∧
      ∀ b : Polynomial ℝ, b ≠ 0 → b.natDegree ≤ n →
        ∃ a : Polynomial ℝ, K.Contains a ∧
          ∃ w : ℝ, 0 < w ∧ ratioRe a b w < 0 := by
  rcases eq_or_lt_of_le hn with rfl | _
  · exact ⟨N10.box, N10.fullWidthRational, N10.stable, N10.excludesWeak⟩
  · exact rational_counterexample_of_failure
      (lower_failure_tail (by decide : 2 ≤ 10) hn N10.lower_seed)

/-- The original common exact-degree strict SPR proposition fails at every
order at least ten, with the full closed-box and all-finite-frequency quantifiers. -/
theorem not_P {n : ℕ} (hn : 10 ≤ n) : ¬ P n := by
  obtain ⟨K, _, hs, he⟩ := counterexample hn
  exact not_P_of_excludesWeak (by omega) hs he

/-- If every interior upper endpoint is at least one hundred thousand times
its positive lower endpoint, a stable ordinary box has one exact-degree
strict numerator. Both endpoint intervals may vary or degenerate. -/
theorem uniformWideSynthesis {n : ℕ} (hn : 1 ≤ n) (K : WideBoxes.RawBox n)
    (hs : K.Stable) (hw : K.Wide) :
    ∃ b : Polynomial ℝ, b.natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w :=
  WideBoxes.uniformSynthesis n hn K hs hw

end SPR.General.Direct
