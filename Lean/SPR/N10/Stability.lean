import SPR.N10.Data
import SPR.General.Interlacing

/-!
# Strict Hurwitz stability of the B17a box

At the four separated pairs of gates, the odd axis changes sign and
the even axis has its prescribed alternating sign. Each of the five gaps
then contains one even root. Degree bounds exhaust both root counts.
-/
namespace SPR.N10
open General Polynomial

noncomputable section

/-- Even terms in the variable `s²`. -/
def evenPoly (a : ℝ[X]) : ℝ[X] :=
  X ^ 5 + ∑ i : Fin 5, C (a.coeff (2 * i)) * X ^ (i : ℕ)

/-- Odd terms in the variable `s²`, after removing a factor of `s`. -/
def oddPoly (a : ℝ[X]) : ℝ[X] :=
  ∑ i : Fin 5, C (a.coeff (2 * i + 1)) * X ^ (i : ℕ)

theorem even_monic_degree (a : ℝ[X]) :
    (evenPoly a).Monic ∧ (evenPoly a).natDegree = 5 :=
  monicPoly_degree (fun i : Fin 5 ↦ a.coeff (2 * i))

theorem odd_degree (a : ℝ[X]) : (oddPoly a).natDegree ≤ 4 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem leading_coeff_eq_one {a : ℝ[X]} (ha : box.Contains a) : a.coeff 10 = 1 :=
  (congrArg a.coeff ha.2.1.symm).trans ha.1

/-- Reconstruction from the two parity polynomials. -/
theorem parity_assembly {a : ℝ[X]} (ha : box.Contains a) :
    a = (evenPoly a).comp (X ^ 2) + X * (oddPoly a).comp (X ^ 2) := by
  conv_lhs => rw [eq_monicPoly_of_monic ha.1 ha.2.1]
  simp [monicPoly, evenPoly, oddPoly, Fin.sum_univ_succ]
  ring

theorem eval_even {a : ℝ[X]} (ha : box.Contains a) (t : ℝ) :
    (evenPoly a).eval (-t) = ∑ k : Fin 6, a.coeff (2 * k) * (-t) ^ (k : ℕ) := by
  rw [Fin.sum_univ_castSucc]
  simp [evenPoly, eval_finsetSum, leading_coeff_eq_one ha, add_comm]

theorem eval_odd (a : ℝ[X]) (t : ℝ) :
    (oddPoly a).eval (-t) = ∑ k : Fin 5, a.coeff (2 * k + 1) * (-t) ^ (k : ℕ) := by
  simp [oddPoly, eval_finsetSum]

private theorem bounds_at {a : ℝ[X]} (ha : box.Contains a) (j : ℕ) (hj : j ≤ 10) :
    (lower q j : ℝ) ≤ a.coeff j ∧ a.coeff j ≤ (upper q j : ℝ) := by
  rcases lt_or_eq_of_le hj with h | rfl
  · exact ha.2.2 ⟨j, h⟩
  · simp [leading_coeff_eq_one ha, leading_endpoints]

private theorem even_upper_bound {a : ℝ[X]} (ha : box.Contains a)
    (i : Fin 4) {t : ℚ} (ht : 0 < t) :
    (-1 : ℝ) ^ (i : ℕ) * (evenPoly a).eval (- (t : ℝ)) ≤
      (((-1 : ℚ) ^ (i : ℕ) * evenAxis (vertex ((i : ℕ) + 1) true true) t : ℚ) : ℝ) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  rw [eval_even ha, Finset.mul_sum]
  simp only [evenAxis, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have h := bounds_at ha (2 * k) (by omega)
  have hL := mul_le_mul_of_nonneg_right h.1 (pow_nonneg ht'.le (k : ℕ))
  have hU := mul_le_mul_of_nonneg_right h.2 (pow_nonneg ht'.le (k : ℕ))
  fin_cases i <;> fin_cases k <;>
    norm_num [vertex, neg_pow] at hL hU ⊢ <;> nlinarith only [hL, hU]

set_option maxHeartbeats 1000000 in
-- The two endpoint comparisons expand the five terms in each of four bands.
private theorem odd_bounds {a : ℝ[X]} (ha : box.Contains a)
    (i : Fin 4) {t : ℚ} (ht : 0 < t) :
    (((-1 : ℚ) ^ (i : ℕ) * oddAxis (vertex ((i : ℕ) + 1) true false) t : ℚ) : ℝ) ≤
      (-1 : ℝ) ^ (i : ℕ) * (oddPoly a).eval (- (t : ℝ)) ∧
    (-1 : ℝ) ^ (i : ℕ) * (oddPoly a).eval (- (t : ℝ)) ≤
      (((-1 : ℚ) ^ (i : ℕ) * oddAxis (vertex ((i : ℕ) + 1) true true) t : ℚ) : ℝ) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  rw [eval_odd]
  simp only [oddAxis, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_sum, Finset.mul_sum]
  constructor
  all_goals
    apply Finset.sum_le_sum
    intro k _
    have h := bounds_at ha (2 * k + 1) (by omega)
    have hL := mul_le_mul_of_nonneg_right h.1 (pow_nonneg ht'.le (k : ℕ))
    have hU := mul_le_mul_of_nonneg_right h.2 (pow_nonneg ht'.le (k : ℕ))
    fin_cases i <;> fin_cases k <;>
      norm_num [vertex, neg_pow] at hL hU ⊢ <;> nlinarith only [hL, hU]

private theorem positive_gates (i : Fin 4) :
    0 < bandLeft ((i : ℕ) + 1) ∧ 0 < bandRight ((i : ℕ) + 1) := by
  revert i
  decide +kernel

/-- Uniform signs at the rational gates, for every real member of the box. -/
theorem gates {a : ℝ[X]} (ha : box.Contains a) (i : Fin 4) :
    let h := (i : ℕ) + 1
    let L : ℝ := bandLeft h
    let R : ℝ := bandRight h
    let sign : ℝ := (-1) ^ (i : ℕ)
    0 < sign * (oddPoly a).eval (-L) ∧ sign * (oddPoly a).eval (-R) < 0 ∧
    sign * (evenPoly a).eval (-L) < 0 ∧ sign * (evenPoly a).eval (-R) < 0 := by
  dsimp
  obtain ⟨hoL, hoR, heL, heR⟩ := band_signs i
  have ht := positive_gates i
  exact ⟨lt_of_lt_of_le (by exact_mod_cast hoL) (odd_bounds ha i ht.1).1,
    lt_of_le_of_lt (odd_bounds ha i ht.2).2 (by exact_mod_cast hoR),
    lt_of_le_of_lt (even_upper_bound ha i ht.1) (by
      have he : evenAxis (vertex ((i : ℕ) + 1) true false) (bandLeft ((i : ℕ) + 1)) =
          evenAxis (vertex ((i : ℕ) + 1) true true) (bandLeft ((i : ℕ) + 1)) := by
        simp [evenAxis, vertex]
      rw [he] at heL
      exact_mod_cast heL),
    lt_of_le_of_lt (even_upper_bound ha i ht.2) (by exact_mod_cast heR)⟩

/-- The four odd root bands and five adjacent even-root gaps give strict interlacing. -/
private theorem interlacing {a : ℝ[X]} (ha : box.Contains a) :
    ∃ (e : Fin 5 → ℝ) (o : Fin 4 → ℝ), (∀ i, 0 < e i) ∧ StrictMono e ∧ StrictMono o ∧
      (∀ i, e i.castSucc < o i ∧ o i < e i.succ) ∧
      (∀ i, (evenPoly a).eval (-e i) = 0) ∧ (∀ i, (oddPoly a).eval (-o i) = 0) := by
  let L (h : ℕ) : ℝ := bandLeft h
  let R (h : ℕ) : ℝ := bandRight h
  let E (x : ℝ) := (evenPoly a).eval (-x)
  let O (x : ℝ) := (oddPoly a).eval (-x)
  have hE : Continuous E := (evenPoly a).continuous.comp continuous_neg
  have hO : Continuous O := (oddPoly a).continuous.comp continuous_neg
  obtain ⟨hL, h1, h12, h2, h23, h3, h34, h4⟩ := band_order
  have hL' : 0 < L 1 := by
    dsimp [L, R]
    exact_mod_cast hL
  have h1' : L 1 < R 1 := by
    dsimp [L, R]
    exact_mod_cast h1
  have h12' : R 1 < L 2 := by
    dsimp [L, R]
    exact_mod_cast h12
  have h2' : L 2 < R 2 := by
    dsimp [L, R]
    exact_mod_cast h2
  have h23' : R 2 < L 3 := by
    dsimp [L, R]
    exact_mod_cast h23
  have h3' : L 3 < R 3 := by
    dsimp [L, R]
    exact_mod_cast h3
  have h34' : R 3 < L 4 := by
    dsimp [L, R]
    exact_mod_cast h34
  have h4' : L 4 < R 4 := by
    dsimp [L, R]
    exact_mod_cast h4
  have hEnd : R 4 < (lastNode : ℝ) := by
    dsimp [L, R]
    exact_mod_cast final_gap.1
  have hEnd_pos : 0 < lastNode := by
    exact (positive_gates 3).2.trans final_gap.1
  have hEEnd : E lastNode < 0 :=
    lt_of_le_of_lt (by simpa using even_upper_bound ha 0 hEnd_pos)
      (by exact_mod_cast final_gap.2)
  have hE0 : 0 < E 0 := by
    have hconst := ha.2.2 (0 : Fin 10)
    have hp : (0 : ℝ) < (lower q 0 : ℝ) := by exact_mod_cast (endpoint_width 0).1
    simpa [E, eval_even ha, Fin.sum_univ_succ] using hp.trans_le hconst.1
  have hg₁ : 0 < O (L 1) ∧ O (R 1) < 0 ∧ E (L 1) < 0 ∧ E (R 1) < 0 := by
    simpa [L, R, O, E] using gates ha 0
  have hg₂ : O (L 2) < 0 ∧ 0 < O (R 2) ∧ 0 < E (L 2) ∧ 0 < E (R 2) := by
    simpa [L, R, O, E] using gates ha 1
  have hg₃ : 0 < O (L 3) ∧ O (R 3) < 0 ∧ E (L 3) < 0 ∧ E (R 3) < 0 := by
    simpa [L, R, O, E] using gates ha 2
  have hg₄ : O (L 4) < 0 ∧ 0 < O (R 4) ∧ 0 < E (L 4) ∧ 0 < E (R 4) := by
    convert gates ha 3 using 1 <;> norm_num [L, R, O, E]
  obtain ⟨o₀, hol₀, hor₀, ho₀⟩ := DegreeNecessity.root_between' hO h1' hg₁.1 hg₁.2.1
  obtain ⟨o₁, hol₁, hor₁, ho₁⟩ := DegreeNecessity.root_between hO h2' hg₂.1 hg₂.2.1
  obtain ⟨o₂, hol₂, hor₂, ho₂⟩ := DegreeNecessity.root_between' hO h3' hg₃.1 hg₃.2.1
  obtain ⟨o₃, hol₃, hor₃, ho₃⟩ := DegreeNecessity.root_between hO h4' hg₄.1 hg₄.2.1
  obtain ⟨e₀, hel₀, her₀, he₀⟩ := DegreeNecessity.root_between' hE hL' hE0 hg₁.2.2.1
  obtain ⟨e₁, hel₁, her₁, he₁⟩ := DegreeNecessity.root_between hE h12' hg₁.2.2.2 hg₂.2.2.1
  obtain ⟨e₂, hel₂, her₂, he₂⟩ := DegreeNecessity.root_between' hE h23' hg₂.2.2.2 hg₃.2.2.1
  obtain ⟨e₃, hel₃, her₃, he₃⟩ := DegreeNecessity.root_between hE h34' hg₃.2.2.2 hg₄.2.2.1
  obtain ⟨e₄, hel₄, her₄, he₄⟩ := DegreeNecessity.root_between' hE hEnd hg₄.2.2.2 hEEnd
  let e : Fin 5 → ℝ := ![e₀, e₁, e₂, e₃, e₄]
  let o : Fin 4 → ℝ := ![o₀, o₁, o₂, o₃]
  have hio (i : Fin 4) : e i.castSucc < o i ∧ o i < e i.succ := by
    fin_cases i <;> simp [e, o] <;> constructor <;> linarith
  have hmE : StrictMono e := Fin.strictMono_iff_lt_succ.mpr
    fun i ↦ (hio i).1.trans (hio i).2
  have hmO : StrictMono o := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [o] <;> linarith
  refine ⟨e, o, fun i ↦ hel₀.trans_le (hmE.monotone (Fin.zero_le i)), hmE, hmO, hio, ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact he₀ | exact he₁ | exact he₂ | exact he₃ | exact he₄
  · intro i
    fin_cases i <;> first | exact ho₀ | exact ho₁ | exact ho₂ | exact ho₃

/-- Every member of the independent B17a box is strictly Hurwitz. -/
theorem stable : box.Stable := by
  intro a ha
  obtain ⟨e, o, he, hme, hmo, hio, heval, hoval⟩ := interlacing ha
  have hE := even_monic_degree a
  have hcO : (oddPoly a).coeff 4 = a.coeff 9 := by
    norm_num [oddPoly, finsetSum_coeff, Fin.sum_univ_succ]
  have hc9 : 0 < a.coeff 9 :=
    (show (0 : ℝ) < (lower q 9 : ℝ) by exact_mod_cast (endpoint_width 9).1).trans_le
      (ha.2.2 9).1
  have hO4 : 4 ≤ (oddPoly a).natDegree := le_natDegree_of_ne_zero (by
    rw [hcO]
    exact hc9.ne')
  have hOpos : 0 < (oddPoly a).leadingCoeff := by
    rw [leadingCoeff, (odd_degree a).antisymm hO4, hcO]
    exact hc9
  have hEf := factor_of_distinct_roots hE.1.ne_zero hE.2.le (fun i ↦ -e i)
    (fun _ _ h ↦ hme.injective (neg_inj.mp h)) heval
  have hOf := factor_of_distinct_roots (leadingCoeff_ne_zero.mp hOpos.ne') (odd_degree a)
    (fun i ↦ -o i) (fun _ _ h ↦ hmo.injective (neg_inj.mp h)) hoval
  simp only [hE.1.leadingCoeff, C_1, one_mul, C_neg, sub_neg_eq_add] at hEf
  simp only [C_neg, sub_neg_eq_add] at hOf
  rw [parity_assembly ha, hEf]
  refine hurwitz_of_positive_residues e he hme.injective (oddPoly a) ?_ ?_
  · exact (degree_le_of_natDegree_le (odd_degree a)).trans_lt (by norm_num)
  · intro i
    rw [hOf]
    exact positive_residues_of_interlacing e o hme hio hOpos i

end
end SPR.N10
