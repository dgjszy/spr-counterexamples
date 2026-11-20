import DegreeNecessity.Stability

/-!
# A stability criterion from the even roots

At a simple negative root of the even polynomial, the odd/even quotient
has a residue. Positive residues and positive even root parameters give
nonnegative real part for each resonator in the right half-plane.
-/
namespace SPR.General
open Polynomial Complex

noncomputable section

/-- A polynomial of bounded degree with the specified distinct roots factors
into their linear factors and its leading coefficient. -/
theorem factor_of_distinct_roots {m : ℕ} {p : ℝ[X]} (hp : p ≠ 0)
    (hd : p.natDegree ≤ m) (v : Fin m → ℝ) (hv : Function.Injective v)
    (hr : ∀ i, p.eval (v i) = 0) :
    p = C p.leadingCoeff * ∏ i, (X - C (v i)) := by
  classical
  let s := Finset.univ.image v
  have hs : s.card = m := by simp [s, Finset.card_image_of_injective _ hv]
  have hroots : p.roots = s.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ (hs ▸ hd) hp
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hr i
  have hcard : p.roots.card = p.natDegree := by
    have h := p.card_roots'
    rw [hroots, Finset.card_val, hs] at h
    rw [hroots, Finset.card_val, hs]
    exact le_antisymm h hd
  calc
    p = C p.leadingCoeff * (p.roots.map fun x ↦ X - C x).prod :=
      (C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
    _ = _ := by
      rw [hroots]
      congr 1
      change (∏ x ∈ s, (X - C x)) = _
      exact Finset.prod_image (fun _ _ _ _ h ↦ hv h)

set_option maxHeartbeats 1000000 in
-- Clearing the complex interpolation identity expands several finite products.
/-- Positive real residues at distinct positive even-root parameters suffice
for strict Hurwitz stability of the even/odd assembly. -/
theorem hurwitz_of_positive_residues {m : ℕ} (e : Fin m → ℝ)
    (he : ∀ i, 0 < e i) (hinj : Function.Injective e) (O : ℝ[X])
    (hO : O.degree < m)
    (hres : ∀ i, 0 < O.eval (-e i) / ∏ j ∈ Finset.univ.erase i, (e j - e i)) :
    IsHurwitz ((∏ i, (X + C (e i))).comp (X ^ 2) + X * O.comp (X ^ 2)) := by
  classical
  let v := fun i ↦ -e i
  let r := fun i ↦ O.eval (-e i) / ∏ j ∈ Finset.univ.erase i, (e j - e i)
  have hv : Set.InjOn v (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
    intro i _ j _ hij
    exact hinj (neg_inj.mp hij)
  have hinterp : O = ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, (X + C (e j)) := by
    calc
      O = Lagrange.interpolate Finset.univ v (fun i ↦ O.eval (v i)) :=
        Lagrange.eq_interpolate hv (by simpa using hO)
      _ = _ := by
        rw [Lagrange.interpolate_eq_sum]
        simp [v, r, sub_eq_add_neg, add_comm]
  intro s hs
  by_contra! hRe
  have hz :
      (∏ i, (s ^ 2 + (e i : ℂ))) + s * O.eval₂ (algebraMap ℝ ℂ) (s ^ 2) = 0 := by
    simpa [IsRoot, eval_map, eval₂_comp, eval₂_finsetProd] using hs
  by_cases h : ∃ i, s ^ 2 + (e i : ℂ) = 0
  · obtain ⟨i, hi⟩ := h
    have hs2 : s ^ 2 = (-e i : ℝ) := by
      rw [ofReal_neg]
      exact eq_neg_of_add_eq_zero_left hi
    have hsne : s ≠ 0 := by
      intro hzero
      simp [hzero, (he i).ne'] at hi
    have hprod : (∏ j, (s ^ 2 + (e j : ℂ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hh := (mul_eq_zero.mp (by simpa [hprod] using hz :
      s * O.eval₂ (algebraMap ℝ ℂ) (s ^ 2) = 0)).resolve_left hsne
    rw [hs2] at hh
    change O.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) (-e i)) = 0 at hh
    rw [eval₂_at_apply] at hh
    have hOr : O.eval (-e i) = 0 := by
      rw [Complex.coe_algebraMap] at hh
      exact_mod_cast hh
    simpa [hOr] using hres i
  · push Not at h
    let f : Fin m → ℂ := fun i ↦ s ^ 2 + (e i : ℂ)
    let P := ∏ i, f i
    have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ h i)
    have hrel (i : Fin m) :
        (∏ j ∈ Finset.univ.erase i, (s ^ 2 + (e j : ℂ))) =
          P / (s ^ 2 + (e i : ℂ)) := by
      apply (eq_div_iff (h i)).2
      rw [mul_comm]
      exact Finset.mul_prod_erase _ f (Finset.mem_univ i)
    have heval : O.eval₂ (algebraMap ℝ ℂ) (s ^ 2) =
        ∑ i, (r i : ℂ) * (P / (s ^ 2 + (e i : ℂ))) := by
      conv_lhs => rw [hinterp]
      simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_add, eval₂_X,
        Complex.coe_algebraMap, hrel]
    have hsum :
        1 + ∑ i, (r i : ℂ) * (s / (s ^ 2 + (e i : ℂ))) = 0 := by
      rw [heval] at hz
      change P + _ = 0 at hz
      have hz' : (P + s * ∑ i, (r i : ℂ) * (P / (s ^ 2 + (e i : ℂ)))) / P = 0 := by
        rw [hz, zero_div]
      rw [add_div, div_self hp, Finset.mul_sum, Finset.sum_div] at hz'
      convert hz' using 2
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hp, h i]
    have hnonneg : ∀ i : Fin m, 0 ≤ (r i : ℝ) * (s / (s ^ 2 + (e i : ℂ))).re :=
      fun i ↦ mul_nonneg (hres i).le (DegreeNecessity.resonator_nonneg hRe (he i).le)
    have hreal := congrArg Complex.re hsum
    simp only [add_re, one_re, re_sum, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      zero_re] at hreal
    have hsum_nonneg : 0 ≤ ∑ i, r i * (s / (s ^ 2 + (e i : ℂ))).re :=
      Finset.sum_nonneg fun i _ ↦ hnonneg i
    linarith

private theorem prod_erase_fin {m : ℕ} (i : Fin (m + 1)) (f : Fin (m + 1) → ℝ) :
    ∏ j ∈ Finset.univ.erase i, f j = ∏ j : Fin m, f (i.succAbove j) := by
  let g := fun j ↦ if j = i then (1 : ℝ) else f j
  calc
    _ = ∏ j ∈ Finset.univ.erase i, g j :=
      Finset.prod_congr rfl fun j hj ↦ (if_neg (Finset.ne_of_mem_erase hj)).symm
    _ = ∏ j, g j := by
      rw [← Finset.mul_prod_erase _ g (Finset.mem_univ i)]
      simp [g]
    _ = _ := by
      rw [Fin.prod_univ_succAbove g i]
      simp [g, Fin.succAbove_ne]

/-- Strictly interlaced roots give positive residues, by pairing the
factors on each side of the residue expression in their natural order. -/
theorem positive_residues_of_interlacing {m : ℕ} (e : Fin (m + 1) → ℝ)
    (o : Fin m → ℝ) (he : StrictMono e)
    (hi : ∀ j, e j.castSucc < o j ∧ o j < e j.succ) {c : ℝ} (hc : 0 < c)
    (i : Fin (m + 1)) :
    0 < (C c * ∏ j, (X + C (o j))).eval (-e i) /
      ∏ j ∈ Finset.univ.erase i, (e j - e i) := by
  rw [eval_mul, eval_C, eval_prod, prod_erase_fin, mul_div_assoc, ← Finset.prod_div_distrib]
  simp only [eval_add, eval_X, eval_C]
  refine mul_pos hc (Finset.prod_pos fun j _ ↦ ?_)
  by_cases hj : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    have hje : j.succ ≤ i := Fin.castSucc_lt_iff_succ_le.mp hj
    apply div_pos_of_neg_of_neg
    · linarith [(hi j).2, he.monotone hje]
    · exact sub_neg.mpr (he hj)
  · have hj' : i ≤ j.castSucc := le_of_not_gt hj
    rw [Fin.succAbove_of_le_castSucc _ _ hj']
    apply div_pos
    · linarith [(hi j).1, he.monotone hj']
    · exact sub_pos.mpr (he (hj'.trans_lt j.castSucc_lt_succ))

end
end SPR.General
