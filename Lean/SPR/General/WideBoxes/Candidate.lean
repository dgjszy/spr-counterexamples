import SPR.General.WideBoxes.FrequencyScales
import SPR.General.WideBoxes.RatioEquations

/-!
# Candidate numerator with anchored endpoint ratios

The reference coefficients are multiplied by one affine vector of
unknowns. The first two multipliers are one. The last two are equal,
preserving both exact endpoint slopes while the interior slopes vary.
-/
namespace SPR.General.WideBoxes

open Polynomial Set Matrix
open scoped BigOperators

noncomputable section

/-- Extend the free multipliers with exact anchoring at both ends. -/
def multiplier {n : ℕ} (z : Fin (n-2) → ℝ) (j : ℕ) : ℝ :=
  if h : 3 ≤ n ∧ 2 ≤ j ∧ j ≤ n then z ⟨min j (n-1) - 2, by omega⟩ else 1

/-- The actual polynomial associated to a free multiplier vector. -/
def RawBox.candidate {n : ℕ} (K : RawBox n) (z : Fin (n-2) → ℝ) : ℝ[X] :=
  polynomial (n := n) fun j ↦ K.referenceCoeff j * multiplier z j

theorem RawBox.candidate_coeff {n : ℕ} (K : RawBox n) (z : Fin (n-2) → ℝ) {j : ℕ}
    (hj : j ≤ n) : (K.candidate z).coeff j = K.referenceCoeff j * multiplier z j := by
  change (K.candidate z).coeff (⟨j, by omega⟩ : Fin (n+1)) = _
  exact polynomial_coeff _ _

theorem multiplier_pos {n : ℕ} {z : Fin (n-2) → ℝ} (hz : z ∈ ratioRegion (n-2))
    (j : ℕ) : 0 < multiplier z j := by
  unfold multiplier
  split
  · exact ratioRegion_pos hz _
  · exact zero_lt_one

theorem multiplier_head {n : ℕ} (z : Fin (n-2) → ℝ) :
    multiplier z 0 = 1 ∧ multiplier z 1 = 1 := by simp [multiplier]

theorem multiplier_last {n : ℕ} (z : Fin (n-2) → ℝ) (hn : 3 ≤ n) :
    multiplier z n = multiplier z (n-1) := by
  rw [multiplier, dif_pos ⟨hn, by omega, le_rfl⟩, multiplier,
    dif_pos ⟨hn, by omega, by omega⟩]
  apply congrArg z
  apply Fin.ext
  simp [min_eq_right (show n-1 ≤ n by omega)]

theorem multiplier_contact {n : ℕ} (z : Fin (n-2) → ℝ) (i : Fin (n-2)) :
    multiplier z (i+1) = predecessor z i ∧ multiplier z (i+2) = z i := by
  have hi := i.isLt
  have hn : 3 ≤ n := by omega
  constructor
  · by_cases hj : 0 < (i : ℕ)
    · simp only [predecessor, dif_pos hj, multiplier,
        dif_pos (show 3 ≤ n ∧ 2 ≤ (i : ℕ)+1 ∧ (i : ℕ)+1 ≤ n from ⟨hn, by omega, by omega⟩),
        min_eq_left (show (i : ℕ)+1 ≤ n-1 by omega)]
      apply congrArg z
      apply Fin.ext
      change (i : ℕ)+1-2=(i : ℕ)-1
      omega
    · have hi0 : (i : ℕ) = 0 := by omega
      simp [predecessor, hj, multiplier, hi0]
  · simp only [multiplier,
      dif_pos (show 3 ≤ n ∧ 2 ≤ (i : ℕ)+2 ∧ (i : ℕ)+2 ≤ n from ⟨hn, by omega, by omega⟩),
      min_eq_left (show (i : ℕ)+2 ≤ n-1 by omega)]
    apply congrArg z
    apply Fin.ext
    simp

theorem multiplier_adjacent {n : ℕ} {z : Fin (n-2) → ℝ} (hz : z ∈ ratioRegion (n-2))
    (hn : 3 ≤ n) {j : ℕ} (hj : j+1 ≤ n) :
    (7/8 : ℝ)*multiplier z j ≤ multiplier z (j+1) ∧
      multiplier z (j+1) ≤ (9/8 : ℝ)*multiplier z j := by
  by_cases hj₀ : j = 0
  · subst j
    rcases multiplier_head z with ⟨h₀, h₁⟩
    rw [h₀, h₁]
    norm_num
  by_cases hj₁ : j+1 = n
  · rw [hj₁, multiplier_last z hn, show n-1=j by omega]
    constructor <;> nlinarith only [multiplier_pos hz j]
  let i : Fin (n-2) := ⟨j-1, by omega⟩
  obtain ⟨h₀, h₁⟩ := multiplier_contact z i
  rw [show (i : ℕ)+1=j by dsimp [i]; omega] at h₀
  rw [show (i : ℕ)+2=j+1 by dsimp [i]; omega] at h₁
  rw [h₀, h₁]
  exact hz i

/-- Actual coefficients of every feasible candidate satisfy the two
opposing ratio budgets used by the pairing and frequency estimates. -/
theorem RawBox.candidate_control {n : ℕ} (K : RawBox n) (hs : K.Stable)
    (hn : 3 ≤ n) {z : Fin (n-2) → ℝ} (hz : z ∈ ratioRegion (n-2)) :
    CoefficientControl K (K.candidate z) := by
  have hp (j : ℕ) : 0 < K.referenceCoeff j * multiplier z j :=
    mul_pos (K.referenceCoeff_pos _) (multiplier_pos hz _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact polynomial_degree _ (hp n).ne'
  · intro j hj
    rw [K.candidate_coeff z hj]
    exact hp j
  · intro j hj
    rw [K.candidate_coeff z (by omega : j ≤ n), K.candidate_coeff z (by omega : j+1 ≤ n),
      K.referenceCoeff_succ]
    have he := mul_le_mul_of_nonneg_left (multiplier_adjacent hz hn (by omega : j+1 ≤ n)).1
      (mul_pos (K.referenceCoeff_pos j) (K.referenceRatio_pos j)).le
    have hh := mul_le_mul_of_nonneg_right (K.reference_lower hj)
      (mul_pos (by norm_num : (0 : ℝ) < 7/8) (hp j)).le
    nlinarith only [hh, he]
  · intro j hj hj'
    rw [K.candidate_coeff z (by omega : j ≤ n), K.candidate_coeff z hj', K.referenceCoeff_succ]
    have he := mul_le_mul_of_nonneg_left (multiplier_adjacent hz hn hj').2
      (mul_pos (K.referenceCoeff_pos j) (K.referenceRatio_pos j)).le
    have hh := mul_le_mul_of_nonneg_right (K.reference_upper hs hj hj')
      (mul_pos (by norm_num : (0 : ℝ) < 9/8) (hp j)).le
    nlinarith only [hh, he]

theorem RawBox.candidate_step_interior {n : ℕ} (K : RawBox n) (z : Fin (n-2) → ℝ)
    {i : ℕ} (hi : 1 ≤ i) (hn : i+2 ≤ n) :
    (K.candidate z).coeff (i+1) =
      K.referenceCoeff i * K.lowBudget i * multiplier z (i+1) := by
  rw [K.candidate_coeff z (by omega : i+1 ≤ n), K.referenceCoeff_succ,
    K.reference_interior hi hn]

theorem RawBox.candidate_upper_lowBudget {n : ℕ} (K : RawBox n)
    {z : Fin (n-2) → ℝ} (hz : z ∈ ratioRegion (n-2)) {i : ℕ} (hi : 1 ≤ i) (hn : i+2 ≤ n) :
    (K.candidate z).coeff (i+1) ≤ (9/8 : ℝ)*K.lowBudget i*(K.candidate z).coeff i := by
  rw [K.candidate_step_interior z hi hn, K.candidate_coeff z (by omega : i ≤ n)]
  have h := mul_le_mul_of_nonneg_left (multiplier_adjacent hz (by omega) (by omega : i+1 ≤ n)).2
    (mul_pos (K.referenceCoeff_pos i) (K.lowBudget_pos i)).le
  nlinarith only [h]

/-- The actual candidate scale immediately below an interface is small
relative to the exact source contact scale. -/
theorem CoefficientControl.scale_left_contact {n : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hw : K.Wide) (hb : CoefficientControl K b) {i : ℕ} (hi : 1 ≤ i) (hn : i+2 ≤ n) :
    numeratorScale b i ≤ 2*epsilon*K.contactScale i := by
  have p (k : ℕ) (hk : k ≤ n) := hb.positive k hk
  have hm := hb.lower (i-1) (by omega)
  rw [show i-1+1=i by omega, RawBox.lowBudget, show i-1+2=i+1 by omega,
    show i-1+1=i by omega] at hm
  have hh := hb.lower i hn
  rw [RawBox.lowBudget] at hh
  have hl : (7/8 : ℝ)*(K.hi (i+1)*b.coeff (i-1)) ≤ b.coeff i*K.lo i := by
    have h := mul_le_mul_of_nonneg_right hm (K.lo_pos i).le
    convert h using 1
    field_simp [(K.lo_pos i).ne']
    <;> ring
  have hu : (7/8 : ℝ)*(K.hi (i+2)*b.coeff i) ≤ b.coeff (i+1)*K.lo (i+1) := by
    have h := mul_le_mul_of_nonneg_right hh (K.lo_pos (i+1)).le
    convert h using 1
    field_simp [(K.lo_pos (i+1)).ne']
    <;> ring
  have hmul := mul_le_mul hl hu (mul_nonneg (by norm_num)
    (mul_nonneg (K.hi_pos _).le (p i (by omega)).le))
    (mul_nonneg (p i (by omega)).le (K.lo_pos _).le)
  have hwidth := K.wide_nat hw (j := i+1) (by omega) (by omega)
  have hraw : (49/64 : ℝ)*(K.hi (i+2)*b.coeff (i-1)) * (b.coeff i*K.hi (i+1)) ≤
      (epsilon*(K.lo i*b.coeff (i+1)))*(b.coeff i*K.hi (i+1)) := by
    calc
      _ ≤ (b.coeff (i+1)*K.lo (i+1))*(b.coeff i*K.lo i) := by nlinarith only [hmul]
      _ ≤ (b.coeff (i+1)*(epsilon*K.hi (i+1)))*(b.coeff i*K.lo i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth (p (i+1) (by omega)).le)
          (mul_nonneg (p i (by omega)).le (K.lo_pos _).le)
      _ = _ := by ring
  have hr := le_of_mul_le_mul_right hraw (mul_pos (p i (by omega)) (K.hi_pos _))
  unfold numeratorScale RawBox.contactScale
  rw [mul_comm (2*epsilon), div_mul_eq_mul_div, div_le_div_iff₀ (p _ (by omega)) (K.hi_pos _)]
  have hp : 0 ≤ epsilon*(K.lo i*b.coeff (i+1)) :=
    mul_nonneg epsilon_pos.le (mul_nonneg (K.lo_pos _).le (p _ (by omega)).le)
  nlinarith only [hr, hp]

/-- The contact scale is small relative to the actual candidate scale
immediately above the interface. -/
theorem RawBox.candidate_scale_right_contact {n : ℕ} (K : RawBox n)
    (hs : K.Stable) (hw : K.Wide) {z : Fin (n-2) → ℝ} (hz : z ∈ ratioRegion (n-2))
    {i : ℕ} (hi : 1 ≤ i) (hn : i+2 ≤ n) :
    K.contactScale i ≤ 2*epsilon*numeratorScale (K.candidate z) (i+1) := by
  let b := K.candidate z
  have hb := K.candidate_control hs (by omega) hz
  have p (k : ℕ) (hk : k ≤ n) := hb.positive k hk
  have hl := K.candidate_upper_lowBudget hz hi hn
  rw [RawBox.lowBudget] at hl
  have hu := hb.upper (i+1) (by omega) (by omega)
  rw [RawBox.highBudget, show i+1-1=i by omega] at hu
  have h₁ : b.coeff (i+1)*K.lo (i+1) ≤ (9/8 : ℝ)*(K.hi (i+2)*b.coeff i) := by
    have h := mul_le_mul_of_nonneg_right hl (K.lo_pos (i+1)).le
    convert h using 1
    field_simp [(K.lo_pos (i+1)).ne']
    <;> ring
  have h₂ : b.coeff (i+2)*K.hi i ≤ (9/8 : ℝ)*(K.lo (i+1)*b.coeff (i+1)) := by
    have h := mul_le_mul_of_nonneg_right hu (K.hi_pos i).le
    convert h using 1
    field_simp [(K.hi_pos i).ne']
    <;> ring
  have hmul := mul_le_mul h₁ h₂ (mul_nonneg (p _ hn).le (K.hi_pos i).le)
    (mul_nonneg (by norm_num) (mul_nonneg (K.hi_pos _).le (p i (by omega)).le))
  have hraw : (b.coeff (i+2)*K.hi i) * (b.coeff (i+1)*K.lo (i+1)) ≤
      ((81/64 : ℝ)*(K.hi (i+2)*b.coeff i)) * (b.coeff (i+1)*K.lo (i+1)) := by
    nlinarith only [hmul]
  have h := le_of_mul_le_mul_right hraw (mul_pos (p _ (by omega)) (K.lo_pos _))
  have he := mul_le_mul_of_nonneg_left (K.wide_nat hw hi (by omega)) (p _ hn).le
  have hv := mul_le_mul_of_nonneg_left h epsilon_pos.le
  have hp : 0 ≤ epsilon*(K.hi (i+2)*b.coeff i) :=
    mul_nonneg epsilon_pos.le (mul_nonneg (K.hi_pos _).le (p _ (by omega)).le)
  unfold RawBox.contactScale numeratorScale
  rw [← mul_div_assoc, div_le_div_iff₀ (K.hi_pos _) (p _ hn), show i+1-1=i by omega]
  change K.lo i*b.coeff (i+2) ≤ 2*epsilon*b.coeff i*K.hi (i+2)
  nlinarith only [he, hv, hp]

end
end SPR.General.WideBoxes
