import SPR.General.WideBoxes.AnchorSum
import SPR.General.WideBoxes.ContactRows

/-!
# Positive pairings throughout the compatible bands

In the interior both positive anchors dominate the corresponding
second derivative tails. At the ends one positive anchor pays the
tail, leaving a positive quadratic.
-/
namespace SPR.General.WideBoxes

open Polynomial Set

noncomputable section

private def secondWeight (k : ℕ) : ℝ := ((k : ℝ)+1)*((k : ℝ)+2)

private theorem laurentSecond_split (n i : ℕ) (hn : i+2 ≤ n) (c : ℕ → ℝ)
    {t : ℝ} (ht : 0 < t) :
    laurentSecond n i c t =
      (t⁻¹)^3 * (∑ k ∈ Finset.range i, secondWeight k*(c (i-1-k)*(t⁻¹)^k)) +
      ∑ k ∈ Finset.range (n-(i+2)+1), secondWeight k*(c (i+2+k)*t^k) := by
  unfold laurentSecond
  rw [show n+1=i+2+(n-(i+2)+1) by omega, Finset.sum_range_add]
  congr 1
  · rw [show i+2=(i+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have h₁ : (i : ℝ)-(i : ℝ) = 0 := sub_self _
    have h₂ : (((i+1 : ℕ) : ℝ)-(i : ℝ)-1) = 0 := by push_cast; ring
    rw [h₁, h₂]
    simp only [mul_zero, zero_mul, add_zero]
    rw [← Finset.sum_range_reflect (n := i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkr := Finset.mem_range.mp hk
    have he : ((i-1-k : ℕ) : ℤ)-(i : ℤ)-2 = -((k+3 : ℕ) : ℤ) := by omega
    have he' : ((i-1-k : ℕ) : ℝ)-(i : ℝ) = -((k : ℝ)+1) := by
      exact_mod_cast (show ((i-1-k : ℕ) : ℤ)-(i : ℤ) = -((k : ℤ)+1) by omega)
    rw [he, he', zpow_neg, zpow_natCast, ← inv_pow, pow_add]
    unfold secondWeight
    rw [show i-1-k=i-1-k by rfl]
    ring
  · apply Finset.sum_congr rfl
    intro k _
    have he : ((i+2+k : ℕ) : ℤ)-(i : ℤ)-2 = (k : ℤ) := by omega
    rw [he, zpow_natCast]
    unfold secondWeight
    push_cast
    ring

/-- Both positive anchors dominate on any point of a widened interior band. -/
theorem interior_second_pos {n i : ℕ} {K : RawBox n} {b : ℝ[X]}
    (hs : K.Stable) (hw : K.Wide) (hb : CoefficientControl K b)
    (hi : 1 ≤ i) (hn : i+2 ≤ n) {t : ℝ} (ht : 0 < t) (hband : Band n b i t) :
    0 < laurentSecond n i (pairingCoeff (K.corner i) b) t := by
  have hL := paid_low hs hw hb (by omega : i < n) hi ht hband
    (w := secondWeight) (by norm_num [secondWeight]) secondWeight_bound
  have hH := paid_high hs hw hb hn ht hband
    (w := secondWeight) (by norm_num [secondWeight]) secondWeight_bound
  have hLp : 0 < secondWeight 0*envelope K b (i-1)/2 := by
    unfold secondWeight envelope
    have h := hb.positive (i-1) (by omega)
    have h' := K.hi_pos (i-1)
    positivity
  have hHp : 0 < secondWeight 0*envelope K b (i+2)/2 := by
    unfold secondWeight envelope
    have h := hb.positive (i+2) hn
    have h' := K.hi_pos (i+2)
    positivity
  rw [laurentSecond_split n i hn _ ht]
  exact add_pos (mul_pos (pow_pos (inv_pos.mpr ht) _) (hLp.trans_le hL)) (hHp.trans_le hH)

/-- A stationary exact contact with a positive value pays its entire
widened interior band. -/
theorem interior_band_pos {n i : ℕ} {K : RawBox n} {z : Fin (n-2) → ℝ}
    (hs : K.Stable) (hw : K.Wide) (hz : z ∈ ratioRegion (n-2))
    (hi : 1 ≤ i) (hn : i+2 ≤ n) {v : ℝ} (hv : v ∈ Icc (3/4 : ℝ) (5/4))
    (hA : K.sourceEven i v = 0) (hB : 0 < K.sourceOdd i v)
    (hstat : K.contactRow i v (K.candidate z) = 0) {t : ℝ} (hband : Band n (K.candidate z) i t) :
    0 < laurent n i (pairingCoeff (K.corner i) (K.candidate z)) t := by
  let b := K.candidate z
  let T := K.contactScale i
  let L := numeratorScale b i/2
  let R := 2*numeratorScale b (i+1)
  have hb := K.candidate_control hs (by omega) hz
  have hL : 0 < L := div_pos (hb.scale_pos (by omega)) (by norm_num)
  have hT : 0 < T := K.contactScale_pos i
  have hR : 0 < numeratorScale b (i+1) := hb.scale_pos (by omega)
  have hleft := hb.scale_left_contact hw hi hn
  have hright := K.candidate_scale_right_contact hs hw hz hi hn
  have hτ : T*v ∈ Icc L R := by
    constructor
    · have he := mul_le_mul_of_nonneg_left hv.1 hT.le
      dsimp [L]
      nlinarith only [hleft, he, mul_nonneg (by norm_num [epsilon] : 0 ≤ (3/4 : ℝ)-epsilon) hT.le]
    · have he := mul_le_mul_of_nonneg_left hv.2 hT.le
      dsimp [R]
      nlinarith only [hright, he,
        mul_nonneg (by norm_num [epsilon] : 0 ≤ 2-(5/2 : ℝ)*epsilon) hR.le]
  have ht : t ∈ Icc L R := ⟨hband.1 hi, hband.2 (by omega)⟩
  have hpos := K.contactValue_pos hs hw hz hi hn hv hA hB
  have hD : laurentDeriv n i (pairingCoeff (K.corner i) b) (T*v) = 0 := by
    exact (mul_eq_zero.mp hstat).resolve_right
      (div_pos hT (mul_pos (K.referenceCoeff_pos i) (K.lo_pos i))).ne'
  refine laurent_positive_of_stationary _ hL hτ ht ?_ hD hpos
  intro x hx
  exact (interior_second_pos hs hw hb hi hn (hL.trans_le hx.1)
    ⟨fun _ ↦ hx.1, fun _ ↦ hx.2⟩).le

private theorem pairingCoeff_one (a b : ℝ[X]) :
    pairingCoeff a b 1 = b.coeff 1*a.coeff 1 - b.coeff 0*a.coeff 2 - a.coeff 0*b.coeff 2 := by
  rw [pairingCoeff_distance]
  simp
  ring

private theorem pairingCoeff_penultimate {n : ℕ} {a b : ℝ[X]} (hn : 2 ≤ n)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n) :
    pairingCoeff a b (n-1) = b.coeff (n-1)*a.coeff (n-1) -
      b.coeff (n-2)*a.coeff n - a.coeff (n-2)*b.coeff n := by
  rw [pairingCoeff_distance, show n-1=(n-2)+1 by omega, Finset.sum_range_succ']
  have hzero : ∑ j ∈ Finset.range (n-2), (-1 : ℝ)^(j+1+1) *
      (b.coeff ((n-2)+1-(j+1+1))*a.coeff ((n-2)+1+(j+1)+1) +
        a.coeff ((n-2)+1-(j+1+1))*b.coeff ((n-2)+1+(j+1)+1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_eq_zero_of_natDegree_lt (p := a) (by omega : a.natDegree < (n-2)+1+(j+1)+1),
      coeff_eq_zero_of_natDegree_lt (p := b) (by omega : b.natDegree < (n-2)+1+(j+1)+1)]
    ring
  rw [hzero]
  simp only [zero_add, pow_one]
  rw [show n-2+1-1=n-2 by omega, show n-2+1+0+1=n by omega]
  ring

private theorem laurent_first_split (n : ℕ) (hn : 2 ≤ n) (c : ℕ → ℝ) (t : ℝ) :
    laurent n 0 c t = c 0+c 1*t+t^2*∑ k ∈ Finset.range (n-2+1), c (2+k)*t^k := by
  unfold laurent
  rw [show n+1=2+(n-2+1) by omega, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.mul_sum]
  simp only [Nat.cast_zero, sub_zero, zpow_natCast, zpow_zero, mul_one, pow_one,
    Nat.cast_one, zpow_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add]
  ring

private theorem laurent_last_split (n : ℕ) (hn : 2 ≤ n) (c : ℕ → ℝ) {t : ℝ} :
    laurent n n c t = c n+c (n-1)*t⁻¹+(t⁻¹)^2*
      ∑ k ∈ Finset.range (n-1), c (n-2-k)*(t⁻¹)^k := by
  unfold laurent
  rw [Finset.sum_range_succ, show n=n-1+1 by omega,
    Finset.sum_range_succ]
  have hN : n-1+1=n := by omega
  simp only [hN, sub_self, zpow_zero, mul_one]
  have hprev : ((n-1 : ℕ) : ℤ)-(n : ℤ) = -1 := by omega
  rw [hprev, zpow_neg_one,
    show ∀ A B C : ℝ, (A+B)+C=C+B+A by intro A B C; ring,
    ← Finset.sum_range_reflect (n := n-1), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkr := Finset.mem_range.mp hk
  have hJ : n-1-1-k=n-2-k := by omega
  have hpow : ((n-1-1-k : ℕ) : ℤ)-n = -((k+2 : ℕ) : ℤ) := by omega
  rw [hpow, hJ, zpow_neg, zpow_natCast, ← inv_pow, pow_add]
  ring


/-- The exact reference endpoint rule regulates the linear term at the
low-frequency end. -/
theorem first_band_pos {n : ℕ} {K : RawBox n} {z : Fin (n-2) → ℝ} (hn : 3 ≤ n)
    (hs : K.Stable) (hw : K.Wide) (hz : z ∈ ratioRegion (n-2))
    {t : ℝ} (ht : 0 < t) (hband : Band n (K.candidate z) 0 t) :
    0 < laurent n 0 (pairingCoeff (K.corner 0) (K.candidate z)) t := by
  let b := K.candidate z
  let a := K.corner 0
  let A := b.coeff 0*K.lo 0
  let S := b.coeff 1*K.lo 1
  let C := envelope K b 2
  let M := b.coeff 2*K.lo 0
  have hb := K.candidate_control hs hn hz
  have hAp : 0 < A := mul_pos (hb.positive _ (by omega)) (K.lo_pos _)
  have hSp : 0 < S := mul_pos (hb.positive _ (by omega)) (K.lo_pos _)
  have hCp : 0 < C := mul_pos (hb.positive _ (by omega)) (K.hi_pos _)
  have hδ : b.coeff 0*K.hi 2 = edgeWeight*S := by
    dsimp [S, b]
    rw [K.candidate_coeff z (by omega : 0 ≤ n), K.candidate_coeff z (by omega : 1 ≤ n)]
    rcases multiplier_head z with ⟨h₀, h₁⟩
    rw [h₀, h₁, mul_one, mul_one]
    have he := K.referenceCoeff_succ 0
    change K.referenceCoeff 1 = _ at he
    rw [he, RawBox.referenceRatio, if_pos rfl]
    field_simp [edgeWeight_pos.ne', (K.lo_pos 1).ne']
  have hprod : A*C = edgeWeight*S*M := by
    dsimp [A, C, M, envelope]
    calc
      _ = (b.coeff 0*K.hi 2)*(b.coeff 2*K.lo 0) := by ring
      _ = _ := by rw [hδ]
  have hM : M ≤ (8/7 : ℝ)*S := by
    have hu := hb.upper 1 (by omega) (by omega)
    unfold RawBox.highBudget at hu
    norm_num at hu
    have he := mul_le_mul_of_nonneg_right hu (K.hi_pos 0).le
    have he' : b.coeff 2*K.hi 0 ≤ (9/8 : ℝ)*S := by
      convert he using 1
      dsimp [S]
      field_simp [(K.hi_pos 0).ne']
      <;> ring
    have hlo := mul_le_mul_of_nonneg_left (K.lo_le_hi 0) (hb.positive 2 (by omega)).le
    change b.coeff 2*K.lo 0 ≤ _
    nlinarith only [he', hlo, hSp]
  have h0 : pairingCoeff a b 0 = A := by
    rw [pairingCoeff_at_zero, K.corner_center (by omega : 0 ≤ n)]
  have h1 : pairingCoeff a b 1 = S-edgeWeight*S-M := by
    rw [pairingCoeff_one]
    change b.coeff 1*(K.corner 0).coeff (0+1) - b.coeff 0*(K.corner 0).coeff (0+2) -
      (K.corner 0).coeff 0*b.coeff 2 = _
    rw [K.corner_center_next (by omega : 0+1 ≤ n), K.corner_center (by omega : 0 ≤ n),
      K.corner_anchor_high (by omega : 0+2 ≤ n)]
    change b.coeff 1*K.lo 1-b.coeff 0*K.hi 2-K.lo 0*b.coeff 2 = _
    rw [hδ]
    dsimp [S, M]
    ring
  have htail := paid_high hs hw hb (i := 0) (by omega) ht hband
    (w := fun _ ↦ 1) le_rfl (by
      intro k
      rw [abs_one]
      have hh : (1 : ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
      linarith)
  simp only [Nat.zero_add, one_mul] at htail
  have hquad := endpoint_quadratic hAp hCp hSp hprod hM ht.le
  rw [laurent_first_split _ (by omega) _ _, h0, h1]
  apply hquad.trans_le
  rw [mul_comm (C/2)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left htail (sq_nonneg _)) _

/-- The high-frequency end obeys the same positive quadratic in the
inverse squared frequency. -/
theorem last_band_pos {n : ℕ} {K : RawBox n} {z : Fin (n-2) → ℝ} (hn : 3 ≤ n)
    (hs : K.Stable) (hw : K.Wide) (hz : z ∈ ratioRegion (n-2))
    {t : ℝ} (ht : 0 < t) (hband : Band n (K.candidate z) (n-1) t) :
    0 < laurent n n (pairingCoeff (K.corner (n-1)) (K.candidate z)) t := by
  let b := K.candidate z
  let a := K.corner (n-1)
  let A := b.coeff n*K.lo n
  let S := b.coeff (n-1)*K.lo (n-1)
  let C := envelope K b (n-2)
  let M := b.coeff (n-2)*K.lo n
  have hb := K.candidate_control hs hn hz
  have ha := K.corner_contains (n-1)
  have hAp : 0 < A := mul_pos (hb.positive _ le_rfl) (K.lo_pos _)
  have hSp : 0 < S := mul_pos (hb.positive _ (by omega)) (K.lo_pos _)
  have hCp : 0 < C := mul_pos (hb.positive _ (by omega)) (K.hi_pos _)
  have hl : n-1+1=n := by omega
  have hδ : b.coeff n*K.hi (n-2) = edgeWeight*S := by
    dsimp [S, b]
    rw [K.candidate_coeff z le_rfl, K.candidate_coeff z (by omega : n-1 ≤ n)]
    have hRef := K.referenceCoeff_succ (n-1)
    rw [hl, RawBox.referenceRatio, if_neg (by omega : n-1 ≠ 0), if_pos hl,
      RawBox.highBudget, show n-1-1=n-2 by omega] at hRef
    rw [hRef, multiplier_last z hn]
    field_simp [(K.hi_pos (n-2)).ne']
  have hprod : A*C = edgeWeight*S*M := by
    dsimp [A, C, M, envelope]
    calc
      _ = (b.coeff n*K.hi (n-2))*(b.coeff (n-2)*K.lo n) := by ring
      _ = _ := by rw [hδ]
  have hM : M ≤ (8/7 : ℝ)*S := by
    have hu := hb.lower (n-2) (by omega)
    rw [RawBox.lowBudget, show n-2+1=n-1 by omega, show n-2+2=n by omega] at hu
    have he := mul_le_mul_of_nonneg_right hu (K.lo_pos (n-1)).le
    have he' : (7/8 : ℝ)*(b.coeff (n-2)*K.hi n) ≤ S := by
      convert he using 1
      dsimp [S]
      field_simp [(K.lo_pos (n-1)).ne']
      <;> ring
    have hlo := mul_le_mul_of_nonneg_left (K.lo_le_hi n) (hb.positive (n-2) (by omega)).le
    change b.coeff (n-2)*K.lo n ≤ _
    nlinarith only [he', hlo]
  have htop : a.coeff n = K.lo n := by
    have he := K.corner_center_next (i := n-1) (by omega)
    rw [hl] at he
    exact he
  have hlower : a.coeff (n-2) = K.hi (n-2) := by
    have he := K.corner_anchor_low (i := n-1) (by omega) (by omega)
    simpa only [show n-1-1=n-2 by omega] using he
  have h0 : pairingCoeff a b n = A := by
    rw [pairingCoeff_at_top ha.1.le hb.degree.le, htop]
  have h1 : pairingCoeff a b (n-1) = S-edgeWeight*S-M := by
    rw [pairingCoeff_penultimate (by omega) ha.1.le hb.degree.le, htop, hlower]
    change b.coeff (n-1)*(K.corner (n-1)).coeff (n-1) - b.coeff (n-2)*K.lo n -
      K.hi (n-2)*b.coeff n = _
    rw [K.corner_center (by omega : n-1 ≤ n), mul_comm (K.hi (n-2)), hδ]
    dsimp [S, M]
    ring
  have htail := paid_low hs hw hb (i := n-1) (by omega) (by omega) ht hband
    (w := fun _ ↦ 1) le_rfl (by
      intro k
      rw [abs_one]
      have hh : (1 : ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
      linarith)
  simp only [show n-1-1=n-2 by omega, one_mul] at htail
  have hquad := endpoint_quadratic hAp hCp hSp hprod hM (inv_nonneg.mpr ht.le)
  rw [laurent_last_split _ (by omega) _, h0, h1]
  apply hquad.trans_le
  rw [mul_comm (C/2)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left htail (sq_nonneg _)) _

end
end SPR.General.WideBoxes
