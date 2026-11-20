import SPR.General.WideBoxes.Continuation

/-!
# Simultaneous equations with controlled adjacent ratios

Normalize the first numerator multiplier to one. The feasible coefficient
region constrains each subsequent multiplier relative to its predecessor.
The affine continuation lemma applies when every equation is uniformly
close to the corresponding consecutive difference in its own local unit.
-/
namespace SPR.General.WideBoxes
open Set Matrix
open scoped Topology

noncomputable section

/-- The predecessor in a vector whose anchored first entry was omitted. -/
def predecessor {m : ℕ} (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  if hi : 0 < (i : ℕ) then z ⟨(i : ℕ) - 1, by omega⟩ else 1

/-- The feasible region for consecutive ratios. -/
def ratioRegion (m : ℕ) : Set (Fin m → ℝ) :=
  {z | ∀ i, (7/8 : ℝ) * predecessor z i ≤ z i ∧ z i ≤ (9/8 : ℝ) * predecessor z i}

private theorem continuous_predecessor {m : ℕ} (i : Fin m) :
    Continuous (fun z ↦ predecessor z i) := by
  unfold predecessor
  split
  · exact continuous_apply _
  · exact continuous_const

private theorem ratioRegion_bounds {m : ℕ} {z : Fin m → ℝ} (hz : z ∈ ratioRegion m)
    (i : Fin m) : 0 < z i ∧ z i ≤ (9/8 : ℝ) ^ ((i : ℕ) + 1) := by
  have h (k : ℕ) (hk : k < m) : 0 < z ⟨k, hk⟩ ∧ z ⟨k, hk⟩ ≤ (9/8 : ℝ) ^ (k + 1) := by
    induction k with
    | zero =>
      have hb := hz ⟨0, hk⟩
      simp [predecessor] at hb ⊢
      exact ⟨(by norm_num : (0 : ℝ) < 7/8).trans_le hb.1, hb.2⟩
    | succ k ih =>
      have hb := hz ⟨k + 1, hk⟩
      have hi := ih (by omega)
      simp only [predecessor, Fin.val_mk, Nat.zero_lt_succ, dite_true,
        Nat.add_sub_cancel] at hb
      refine ⟨(mul_pos (by norm_num) hi.1).trans_le hb.1, ?_⟩
      rw [pow_succ, mul_comm]
      exact hb.2.trans (mul_le_mul_of_nonneg_left hi.2 (by norm_num))
  exact h i i.isLt

theorem ratioRegion_pos {m : ℕ} {z : Fin m → ℝ} (hz : z ∈ ratioRegion m) (i : Fin m) :
    0 < z i :=
  (ratioRegion_bounds hz i).1

theorem predecessor_pos {m : ℕ} {z : Fin m → ℝ} (hz : z ∈ ratioRegion m) (i : Fin m) :
    0 < predecessor z i := by
  unfold predecessor
  split
  · exact (ratioRegion_bounds hz _).1
  · exact zero_lt_one

private theorem compact_ratioRegion (m : ℕ) : IsCompact (ratioRegion m) := by
  have hc : IsClosed (ratioRegion m) := by
    rw [show ratioRegion m = ⋂ i : Fin m, {z | (7/8 : ℝ) * predecessor z i ≤ z i ∧
        z i ≤ (9/8 : ℝ) * predecessor z i} by ext z; simp [ratioRegion]]
    exact isClosed_iInter fun i ↦
      (isClosed_le (continuous_const.mul (continuous_predecessor i)) (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) (continuous_const.mul (continuous_predecessor i)))
  apply IsCompact.of_isClosed_subset (s := Icc 0 (fun _ ↦ (9/8 : ℝ) ^ m)) isCompact_Icc hc
  intro z hz
  constructor <;> intro i
  · exact (ratioRegion_bounds hz i).1.le
  · exact (ratioRegion_bounds hz i).2.trans (pow_le_pow_right₀ (by norm_num) i.isLt)

private theorem mem_interior_ratioRegion {m : ℕ} {z : Fin m → ℝ}
    (hz : ∀ i, (7/8 : ℝ) * predecessor z i < z i ∧ z i < (9/8 : ℝ) * predecessor z i) :
    z ∈ interior (ratioRegion m) := by
  let S := ⋂ i : Fin m, {z | (7/8 : ℝ) * predecessor z i < z i ∧
    z i < (9/8 : ℝ) * predecessor z i}
  have hO : IsOpen S := isOpen_iInter_of_finite fun i ↦
    (isOpen_lt (continuous_const.mul (continuous_predecessor i)) (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) (continuous_const.mul (continuous_predecessor i)))
  have hs : z ∈ S := Set.mem_iInter.mpr hz
  apply interior_maximal _ hO hs
  intro x hx i
  have hi := Set.mem_iInter.mp hx i
  exact ⟨hi.1.le, hi.2.le⟩

private def previousMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ if hi : 0 < (i : ℕ) then if (j : ℕ) = (i : ℕ) - 1 then 1 else 0 else 0

private def initialRhs {m : ℕ} (i : Fin m) : ℝ := if 0 < (i : ℕ) then 0 else 1

private theorem reference_equation {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    ((1 - previousMatrix m) *ᵥ z) i - initialRhs i = z i - predecessor z i := by
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  by_cases hi : 0 < (i : ℕ)
  · let k : Fin m := ⟨(i : ℕ) - 1, by omega⟩
    have hm : (previousMatrix m *ᵥ z) i = z k := by
      change ∑ j, previousMatrix m i j * z j = _
      rw [Finset.sum_eq_single k]
      · simp [previousMatrix, hi, k]
      · intro j _ hj
        have h' : (j : ℕ) ≠ (i : ℕ) - 1 := fun hh ↦ hj (Fin.ext hh)
        simp [previousMatrix, hi, h']
      · simp
    rw [hm]
    simp [initialRhs, predecessor, hi, k]
  · have hm : (previousMatrix m *ᵥ z) i = 0 := by
      simp [Matrix.mulVec, dotProduct, previousMatrix, hi]
    rw [hm]
    simp [initialRhs, predecessor, hi]

/-- Controlled row errors in local units give one simultaneous solution
with all adjacent multipliers in the prescribed ratio region. -/
theorem exists_ratio_solution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    {η : ℝ} (hη : η < 1/8)
    (herror : ∀ z ∈ ratioRegion m, ∀ i,
      |(A *ᵥ z) i - b i - (z i - predecessor z i)| ≤ η * predecessor z i) :
    ∃ z ∈ ratioRegion m, A *ᵥ z = b := by
  let A₀ : Matrix (Fin m) (Fin m) ℝ := 1 - previousMatrix m
  let F (t : ℝ) := (1 - t) • A₀ + t • A
  let g (t : ℝ) := (1 - t) • (initialRhs : Fin m → ℝ) + t • b
  have h0 : ∃ z ∈ ratioRegion m, F 0 *ᵥ z = g 0 := by
    let z : Fin m → ℝ := fun _ ↦ 1
    have hp (i : Fin m) : predecessor z i = 1 := by unfold predecessor; split <;> rfl
    refine ⟨z, fun i ↦ ?_, ?_⟩
    · rw [hp]
      norm_num [z]
    · funext i
      have h := reference_equation z i
      have hEq : (A₀ *ᵥ z) i = initialRhs i := by
        apply sub_eq_zero.mp
        simpa [A₀, z, hp i] using h
      simpa [F, g] using hEq
  have hI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : Fin m → ℝ)
      (hz : z ∈ ratioRegion m) (he : F t *ᵥ z = g t) : z ∈ interior (ratioRegion m) := by
    apply mem_interior_ratioRegion
    intro i
    let p := predecessor z i
    let E := (A *ᵥ z) i - b i - (z i - p)
    have hp : 0 < p := predecessor_pos hz i
    have he₀ : (A₀ *ᵥ z) i - initialRhs i = z i - p := reference_equation z i
    have hEq := congrFun he i
    simp only [F, g, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hEq
    have hid : z i - p = -(t * E) := by
      dsimp [E]
      linear_combination hEq - (1-t) * he₀
    have habs : |z i - p| ≤ η * p := by
      rw [hid, abs_neg, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg E)).trans_eq (one_mul _)
        |>.trans (herror z hz i)
    have hsmall : |z i - p| < (1/8 : ℝ) * p :=
      habs.trans_lt (mul_lt_mul_of_pos_right hη hp)
    rcases abs_lt.mp hsmall with ⟨hl, hu⟩
    constructor <;> change _ at hl hu <;> linarith only [hl, hu]
  obtain ⟨z, hz, he⟩ := exists_of_affine_homotopy (compact_ratioRegion m) F g
    (by unfold F; fun_prop) (by unfold g; fun_prop) h0 hI
  exact ⟨z, hz, by simpa [F, g] using he⟩

end
end SPR.General.WideBoxes
