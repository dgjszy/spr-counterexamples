import SPR.General.WideBoxes.FourCoefficient

/-!
# Physical and reference scales for A70

The four-coefficient inequality and the interior width assumption give
absolute two-step separation of the source scales. The reference numerator
chooses the low budget at every interior interface. The two endpoint weights are fixed at one sixteenth.
-/
namespace SPR.General.WideBoxes

noncomputable section

/-- The closed endpoint ratio used uniformly at every order. -/
def epsilon : ℝ := 1 / 100000

/-- The endpoint budget in the reference numerator. -/
def edgeWeight : ℝ := 1 / 16

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon]
theorem edgeWeight_pos : 0 < edgeWeight := by norm_num [edgeWeight]
theorem edgeWeight_le_one : edgeWeight ≤ 1 := by norm_num [edgeWeight]

/-- Natural-index endpoint access. Values beyond the order serve only
as positive defaults in unused ratios. -/
def RawBox.lo {n : ℕ} (K : RawBox n) (j : ℕ) : ℝ :=
  if hj : j ≤ n then K.lower ⟨j, by omega⟩ else 1

def RawBox.hi {n : ℕ} (K : RawBox n) (j : ℕ) : ℝ :=
  if hj : j ≤ n then K.upper ⟨j, by omega⟩ else 1

theorem RawBox.lo_pos {n : ℕ} (K : RawBox n) (j : ℕ) : 0 < K.lo j := by
  unfold RawBox.lo
  split
  · exact K.positive _
  · exact zero_lt_one

theorem RawBox.hi_pos {n : ℕ} (K : RawBox n) (j : ℕ) : 0 < K.hi j := by
  unfold RawBox.hi
  split
  · exact (K.positive _).trans_le (K.ordered _)
  · exact zero_lt_one

theorem RawBox.lo_le_hi {n : ℕ} (K : RawBox n) (j : ℕ) : K.lo j ≤ K.hi j := by
  by_cases hj : j ≤ n
  · simpa [RawBox.lo, RawBox.hi, hj] using K.ordered ⟨j, Nat.lt_succ_of_le hj⟩
  · simp [RawBox.lo, RawBox.hi, hj]

theorem RawBox.wide_nat {n : ℕ} {K : RawBox n} (hw : K.Wide) {j : ℕ}
    (hj : 1 ≤ j) (hn : j < n) : K.lo j ≤ epsilon * K.hi j := by
  have hh := hw ⟨j, by omega⟩ (by exact hj) hn
  simp only [RawBox.lo, RawBox.hi, dif_pos hn.le, epsilon]
  change 100000 * K.lower ⟨j, by omega⟩ ≤ K.upper ⟨j, by omega⟩ at hh
  linarith

/-- The lower and upper budgets for the ratio of neighboring numerator coefficients. -/
def RawBox.lowBudget {n : ℕ} (K : RawBox n) (i : ℕ) : ℝ := K.hi (i + 2) / K.lo (i + 1)

def RawBox.highBudget {n : ℕ} (K : RawBox n) (i : ℕ) : ℝ := K.lo i / K.hi (i - 1)

theorem RawBox.lowBudget_pos {n : ℕ} (K : RawBox n) (i : ℕ) : 0 < K.lowBudget i :=
  div_pos (K.hi_pos _) (K.lo_pos _)

theorem RawBox.highBudget_pos {n : ℕ} (K : RawBox n) (i : ℕ) : 0 < K.highBudget i :=
  div_pos (K.lo_pos _) (K.hi_pos _)

theorem RawBox.budgets_ordered {n : ℕ} (K : RawBox n) (hs : K.Stable)
    {i : ℕ} (hi : 1 ≤ i) (hn : i + 2 ≤ n) : K.lowBudget i < K.highBudget i := by
  apply (div_lt_div_iff₀ (K.lo_pos _) (K.hi_pos _)).2
  have hh := K.four_coefficient hs i hi hn
  unfold RawBox.lo RawBox.hi
  simpa only [dif_pos (show i - 1 ≤ n by omega), dif_pos hn, dif_pos (show i ≤ n by omega),
    dif_pos (show i + 1 ≤ n by omega), mul_comm] using hh

/-- Two-step separation of the successive source coefficient ratios. -/
theorem RawBox.source_two_step {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hw : K.Wide) {j : ℕ} (hj : j + 3 ≤ n) :
    K.hi (j + 3) / K.hi (j + 2) ≤ epsilon ^ 2 * (K.hi (j + 1) / K.hi j) := by
  have h₁ := K.wide_nat hw (j := j + 1) (by omega) (by omega)
  have h₂ := K.wide_nat hw (j := j + 2) (by omega) (by omega)
  have h₃ := K.four_coefficient hs (j+1) (by omega) (by omega)
  have hh : K.hi j * K.hi (j + 3) ≤
      epsilon ^ 2 * (K.hi (j + 1) * K.hi (j + 2)) := by
    apply le_trans _ (show K.lo (j + 1) * K.lo (j + 2) ≤ _ from ?_)
    · unfold RawBox.hi RawBox.lo
      have hh₀ : j + 1 - 1 = j := by omega
      simpa only [hh₀, dif_pos (show j ≤ n by omega), dif_pos hj,
        dif_pos (show j + 1 ≤ n by omega), dif_pos (show j + 2 ≤ n by omega)]
        using h₃.le
    · have hm := mul_le_mul h₁ h₂ (K.lo_pos _).le (mul_pos epsilon_pos (K.hi_pos _)).le
      convert hm using 1 <;> ring
  rw [← mul_div_assoc, div_le_div_iff₀ (K.hi_pos _) (K.hi_pos _)]
  convert hh using 1 <;> ring

/-- Interface ratio (D_i), written with the budget units. -/
def RawBox.interfaceRatio {n : ℕ} (K : RawBox n) (i : ℕ) : ℝ :=
  K.highBudget i / K.lowBudget i

theorem RawBox.interfaceRatio_gt_one {n : ℕ} (K : RawBox n) (hs : K.Stable)
    {i : ℕ} (hi : 1 ≤ i) (hn : i + 2 ≤ n) : 1 < K.interfaceRatio i := by
  unfold RawBox.interfaceRatio
  rw [lt_div_iff₀ (K.lowBudget_pos _), one_mul]
  exact K.budgets_ordered hs hi hn

/-- The reference step, including the two endpoint rules. -/
def RawBox.referenceRatio {n : ℕ} (K : RawBox n) (j : ℕ) : ℝ :=
  if j = 0 then K.hi 2 / (edgeWeight * K.lo 1)
  else if j + 1 = n then edgeWeight * K.highBudget j
  else K.lowBudget j

theorem RawBox.referenceRatio_pos {n : ℕ} (K : RawBox n) (j : ℕ) :
    0 < K.referenceRatio j := by
  unfold RawBox.referenceRatio
  split_ifs
  · exact div_pos (K.hi_pos _) (mul_pos edgeWeight_pos (K.lo_pos _))
  · exact mul_pos edgeWeight_pos (K.highBudget_pos _)
  · exact K.lowBudget_pos _

/-- All steps except the last meet their lower ratio budget. -/
theorem RawBox.reference_lower {n : ℕ} (K : RawBox n)
    {j : ℕ} (hj : j + 2 ≤ n) : K.lowBudget j ≤ K.referenceRatio j := by
  by_cases hzero : j = 0
  · subst j
    simp only [RawBox.referenceRatio, RawBox.lowBudget, if_pos rfl, Nat.zero_add]
    exact div_le_div_of_nonneg_left (K.hi_pos 2).le
      (mul_pos edgeWeight_pos (K.lo_pos 1))
      (mul_le_of_le_one_left (K.lo_pos 1).le edgeWeight_le_one)
  · rw [RawBox.referenceRatio, if_neg hzero, if_neg (by omega)]

/-- All steps except the first meet their upper ratio budget. -/
theorem RawBox.reference_upper {n : ℕ} (K : RawBox n) (hs : K.Stable)
    {j : ℕ} (hj : 1 ≤ j) (hn : j + 1 ≤ n) : K.referenceRatio j ≤ K.highBudget j := by
  rw [RawBox.referenceRatio, if_neg (by omega : j ≠ 0)]
  by_cases hj' : j + 1 = n
  · rw [if_pos hj']
    exact mul_le_of_le_one_left (K.highBudget_pos _).le edgeWeight_le_one
  · rw [if_neg hj']
    exact (K.budgets_ordered hs hj (by omega)).le

/-- The interior reference ratio is exactly the low budget. -/
theorem RawBox.reference_interior {n : ℕ} (K : RawBox n) {i : ℕ}
    (hi : 1 ≤ i) (hn : i + 2 ≤ n) : K.referenceRatio i = K.lowBudget i := by
  rw [RawBox.referenceRatio, if_neg (by omega), if_neg (by omega)]

/-- The reference coefficient vector, with constant coefficient normalized to one. -/
def RawBox.referenceCoeff {n : ℕ} (K : RawBox n) (j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, K.referenceRatio k

theorem RawBox.referenceCoeff_pos {n : ℕ} (K : RawBox n) (j : ℕ) : 0 < K.referenceCoeff j :=
  Finset.prod_pos fun k _ ↦ K.referenceRatio_pos k

theorem RawBox.referenceCoeff_succ {n : ℕ} (K : RawBox n) (j : ℕ) :
    K.referenceCoeff (j + 1) = K.referenceCoeff j * K.referenceRatio j := by
  simp [RawBox.referenceCoeff, Finset.prod_range_succ]

end
end SPR.General.WideBoxes
