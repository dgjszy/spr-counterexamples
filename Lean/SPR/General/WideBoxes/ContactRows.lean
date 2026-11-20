import SPR.General.WideBoxes.NumeratorBlocks
import SPR.General.WideBoxes.SourceContacts
import SPR.General.WideBoxes.Bands

/-!
# Exact linear rows for the interior contacts

Each row is the derivative of the actual Laurent pairing at a source
contact, rescaled in a fixed reference unit. When the candidate is
feasible, the derivative estimate puts the row uniformly close to the
corresponding successive multiplier difference.
-/
namespace SPR.General.WideBoxes

open Set Polynomial Complex

noncomputable section

/-- The normalized numerator blocks on the contact window. -/
def RawBox.numEven {n : ℕ} (K : RawBox n) (b : ℝ[X]) (i : ℕ) (v : ℝ) : ℝ :=
  parityBlock n b i (K.contactScale i * v) / b.coeff i

def RawBox.numOdd {n : ℕ} (K : RawBox n) (b : ℝ[X]) (i : ℕ) (v : ℝ) : ℝ :=
  parityBlock n b (i+1) (K.contactScale i * v) / (b.coeff i * K.lowBudget i)

/-- Fixed-unit derivative row used in the affine system. -/
def RawBox.contactRow {n : ℕ} (K : RawBox n) (i : ℕ) (v : ℝ) (b : ℝ[X]) : ℝ :=
  laurentDeriv n i (pairingCoeff (K.corner i) b) (K.contactScale i*v) *
    (K.contactScale i/(K.referenceCoeff i*K.lo i))

private theorem normalized_pairing {n i : ℕ} (K : RawBox n) {b : ℝ[X]}
    (hb : CoefficientControl K b) (hi : i+1 ≤ n) {v : ℝ} (hv : 0 < v) :
    laurent n i (pairingCoeff (K.corner i) b) (K.contactScale i*v) /
        (b.coeff i*K.lo i) =
      K.sourceEven i v*K.numEven b i v + v*K.sourceOdd i v*K.numOdd b i v := by
  let a := K.corner i
  let T := K.contactScale i
  let w := Real.sqrt (T*v)
  have hT : 0 < T := K.contactScale_pos i
  have wp : 0 < w := Real.sqrt_pos_of_pos (mul_pos hT hv)
  have w₂ : w^2 = T*v := Real.sq_sqrt (mul_pos hT hv).le
  have ha := K.corner_contains i
  let z := axis w^i
  have hz : z ≠ 0 := pow_ne_zero _ (axis_ne_zero wp.ne')
  have hp (p : ℝ[X]) : Segment.value p (axis w) = z*rotatedValue p i w := by
    dsimp [z, rotatedValue]
    field_simp [axis_ne_zero wp.ne']
  have haxis : normSq (axis w) = w^2 := by
    simp [axis, normSq_mul, Complex.normSq_apply, pow_two]
  have hpow (k : ℕ) : normSq (axis w^k) = (w^2)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ (axis w), normSq_mul, ih, haxis, pow_succ (w^2) k]
  have hnorm : normSq z = (w^2)^i := hpow i
  have hc : z * star z = (normSq z : ℂ) := Complex.mul_conj z
  have he : laurent n i (pairingCoeff a b) (T*v) =
      (rotatedValue b i w).re*(rotatedValue a i w).re +
      (rotatedValue b i w).im*(rotatedValue a i w).im := by
    rw [← w₂, laurent_pairing ha.1.le hb.degree.le i wp.ne']
    change (Segment.value b (axis w) * star (Segment.value a (axis w))).re / (w^2)^i = _
    rw [hp b, hp a, star_mul,
      show z * rotatedValue b i w * (star (rotatedValue a i w) * star z) =
        (z*star z)*(rotatedValue b i w*star (rotatedValue a i w)) by ring,
      hc, Complex.re_ofReal_mul, hnorm,
      mul_comm ((w^2)^i), mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ wp.ne'))]
    simp [Complex.mul_re]
  have hbudget : T*K.lowBudget i*K.lo (i+1) = K.lo i := by
    dsimp [T, RawBox.contactScale, RawBox.lowBudget]
    field_simp [(K.hi_pos (i+2)).ne', (K.lo_pos (i+1)).ne']
  rw [he, rotated_real_parityBlock b hb.degree.le (by omega : i ≤ n) wp.ne',
    rotated_real_parityBlock a ha.1.le (by omega : i ≤ n) wp.ne',
    rotated_imaginary_parityBlock b hb.degree.le hi wp.ne',
    rotated_imaginary_parityBlock a ha.1.le hi wp.ne']
  rw [show ∀ x y : ℝ, w*x*(w*y) = w^2 * (x*y) by intro x y; ring, w₂]
  unfold RawBox.sourceEven RawBox.numEven RawBox.sourceOdd RawBox.numOdd
  have hi' := hb.positive i (by omega)
  have hLo := K.lo_pos i
  have hLo' := K.lo_pos (i+1)
  have hBudget := K.lowBudget_pos i
  change (_ + T*v * (_ * _)) / (b.coeff i*K.lo i) = _
  field_simp [hi'.ne', hLo.ne', hLo'.ne', hBudget.ne']
  simp only [mul_comm v (K.contactScale i)]
  linear_combination
    (v * parityBlock n b (i+1) (T*v) * parityBlock n a (i+1) (T*v)) * hbudget

private theorem candidate_blocks {n i : ℕ} (K : RawBox n) (hs : K.Stable) (hw : K.Wide)
    {z : Fin (n-2) → ℝ} (hz : z ∈ ratioRegion (n-2)) (hi : 1 ≤ i) (hn : i+2 ≤ n)
    {v : ℝ} (hv : v ∈ Icc (1/2 : ℝ) 2) :
    let b := K.candidate z
    let x := multiplier z (i+1) / multiplier z i
    x ∈ Icc (7/8 : ℝ) (9/8) ∧ |K.numEven b i v-1| ≤ 64*epsilon ∧
      |K.numOdd b i v-x| ≤ 64*epsilon ∧
        ∃ u' d, HasDerivAt (K.numEven b i) u' v ∧
          HasDerivAt (K.numOdd b i) d v ∧ |d| ≤ 64*epsilon := by
  dsimp only
  let b := K.candidate z
  let x := multiplier z (i+1)/multiplier z i
  have hb := K.candidate_control hs (by omega) hz
  have vp : 0 < multiplier z i := multiplier_pos hz i
  have hratio := multiplier_adjacent hz (by omega) (by omega : i+1 ≤ n)
  have hx : x ∈ Icc (7/8 : ℝ) (9/8) := ⟨(le_div_iff₀ vp).2 hratio.1,
    (div_le_iff₀ vp).2 hratio.2⟩
  have hL := hb.scale_left_contact hw hi hn
  have hR := K.candidate_scale_right_contact hs hw hz hi hn
  obtain ⟨hU, u', hu', _⟩ := numerator_block_jet hw hb (by omega : i ≤ n)
    (K.contactScale_pos i) (fun h ↦ (hb.scale_mono hw (by omega) (by omega)
      (by omega : i+1 ≤ n)).trans hL) (fun _ ↦ hR) hv
  obtain ⟨hV, v', hv', hvb⟩ := numerator_block_jet hw hb (by omega : i+1 ≤ n)
    (K.contactScale_pos i) (fun _ ↦ by simpa only [show i+1-1=i by omega] using hL)
    (fun h ↦ hR.trans (mul_le_mul_of_nonneg_left
      (hb.scale_mono hw (by omega) (by omega) (by omega : i+1+1+1 ≤ n))
      (mul_nonneg (by norm_num) epsilon_pos.le))) hv
  let g (y : ℝ) := parityBlock n b (i+1) (K.contactScale i*y)/b.coeff (i+1)
  have hcoeff : b.coeff (i+1) = x*(b.coeff i*K.lowBudget i) := by
    dsimp only [b, x]
    rw [K.candidate_step_interior z hi hn, K.candidate_coeff z (by omega : i ≤ n)]
    field_simp [vp.ne']
  have he (y : ℝ) : K.numOdd b i y = x*g y := by
    unfold RawBox.numOdd
    dsimp [g]
    rw [hcoeff]
    have hpos := hb.positive i (by omega)
    have hxp : 0 < x := (by norm_num : (0 : ℝ) < 7/8).trans_le hx.1
    field_simp [hpos.ne', (K.lowBudget_pos i).ne', hxp.ne']
  have hxabs : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨hx, hU.trans (by nlinarith only [epsilon_pos]), ?_, u', x*v', hu', ?_, ?_⟩
  · rw [he, show x*g v-x=x*(g v-1) by ring, abs_mul]
    have h := mul_le_mul hxabs hV (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h]
  · have h : K.numOdd b i = fun y ↦ x*g y := funext he
    rw [h]
    exact hv'.const_mul x
  · rw [abs_mul]
    have h := mul_le_mul hxabs hvb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h]

/-- The exact row at the source contact differs from the consecutive
multiplier difference by at most four hundredths of its local unit. -/
theorem RawBox.contactRow_error {n i : ℕ} (K : RawBox n) (hs : K.Stable) (hw : K.Wide)
    {z : Fin (n-2) → ℝ} (hz : z ∈ ratioRegion (n-2)) (hi : 1 ≤ i) (hn : i+2 ≤ n)
    {v : ℝ} (hv : v ∈ Icc (3/4 : ℝ) (5/4)) (hzero : K.sourceEven i v = 0) :
    |K.contactRow i v (K.candidate z) - (multiplier z (i+1)-multiplier z i)| ≤
      4000*epsilon*multiplier z i := by
  let b := K.candidate z
  let U := K.numEven b i
  let V := K.numOdd b i
  let A := K.sourceEven i
  let B := K.sourceOdd i
  let p := multiplier z i
  let x := multiplier z (i+1) / p
  have hp := multiplier_pos hz i
  have hb := K.candidate_control hs (by omega) hz
  have hi' : i+1 ≤ n := by omega
  have hv' := Icc_subset_Icc (by norm_num : (1/2 : ℝ) ≤ 3/4)
    (by norm_num : (5/4 : ℝ) ≤ 2) hv
  have hvp : 0 < v := (by norm_num : (0 : ℝ) < 3/4).trans_le hv.1
  obtain ⟨_, a', ha', haerr⟩ := K.sourceEven_jet hs hw hi hn hv'
  obtain ⟨hbval, b', hb', hberr⟩ := K.sourceOdd_jet hs hw hi hn hv'
  obtain ⟨hx, hUerr, hVerr, u', d, hu', hd, hderr⟩ :=
    candidate_blocks K hs hw hz hi hn hv'
  let F (v : ℝ) := A v*U v+v*B v*V v
  let f := a'*U v+(B v+v*b')*V v+v*B v*d
  have hF : HasDerivAt F f v := by
    have hh := (ha'.mul hu').add (((hasDerivAt_id v).mul hb').mul hd)
    convert hh using 1
    simp [f, A, B, U, V, hzero]
    ring
  let G (v : ℝ) := laurent n i (pairingCoeff (K.corner i) b) (K.contactScale i*v) /
    (b.coeff i*K.lo i)
  have hge : G =ᶠ[nhds v] F := by
    filter_upwards [lt_mem_nhds hvp] with y hy
    exact normalized_pairing K hb hi' hy
  have hT := K.contactScale_pos i
  have hin : HasDerivAt (fun s : ℝ ↦ K.contactScale i*s) (K.contactScale i) v := by
    simpa using (hasDerivAt_id v).const_mul (K.contactScale i)
  have hG : HasDerivAt G
      (laurentDeriv n i (pairingCoeff (K.corner i) b) (K.contactScale i*v) *
        K.contactScale i/(b.coeff i*K.lo i)) v := by
    exact (((hasDerivAt_laurent n i (pairingCoeff (K.corner i) b)
      (mul_pos hT hvp)).comp v hin).div_const _)
  have hslope := (hF.congr_of_eventuallyEq hge).unique hG
  have he : K.contactRow i v b = p*f := by
    rw [hslope]
    unfold RawBox.contactRow
    dsimp only [p, b]
    rw [K.candidate_coeff z (by omega : i ≤ n)]
    field_simp [hp.ne', (K.referenceCoeff_pos i).ne', (K.lo_pos i).ne']
  have happrox : |f-(x-1)| ≤ 4000*epsilon :=
    contact_derivative_error hv (K.interfaceRatio_gt_one hs hi hn).le hx
      haerr hbval hberr hUerr hVerr hderr
  change |K.contactRow i v b - (multiplier z (i+1)-p)| ≤ 4000*epsilon*p
  rw [he, show p*f-(multiplier z (i+1)-p)= p*(f-(x-1)) by
    have hpp : p ≠ 0 := hp.ne'
    dsimp only [x]
    field_simp [hpp]
    <;> ring, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left happrox hp.le).trans_eq (mul_comm _ _)

/-- The actual normalized Laurent pairing is strictly positive at the
exact contact of a feasible candidate. -/
theorem RawBox.contactValue_pos {n i : ℕ} (K : RawBox n) (hs : K.Stable) (hw : K.Wide)
    {z : Fin (n-2) → ℝ} (hz : z ∈ ratioRegion (n-2)) (hi : 1 ≤ i) (hn : i+2 ≤ n)
    {v : ℝ} (hv : v ∈ Icc (3/4 : ℝ) (5/4)) (hzero : K.sourceEven i v = 0)
    (hpos : 0 < K.sourceOdd i v) :
    0 < laurent n i (pairingCoeff (K.corner i) (K.candidate z)) (K.contactScale i*v) := by
  have hb := K.candidate_control hs (by omega) hz
  have hv' := Icc_subset_Icc (by norm_num : (1/2 : ℝ) ≤ 3/4)
    (by norm_num : (5/4 : ℝ) ≤ 2) hv
  have hvp : 0 < v := (by norm_num : (0 : ℝ) < 3/4).trans_le hv.1
  obtain ⟨hx, _, hV, _⟩ := candidate_blocks K hs hw hz hi hn hv'
  have he := normalized_pairing K hb (by omega : i+1 ≤ n) hvp
  rw [hzero, zero_mul, zero_add] at he
  have hVpos := positive_odd_block hx.1 hV
  have hp : 0 < (K.candidate z).coeff i * K.lo i :=
    mul_pos (hb.positive _ (by omega)) (K.lo_pos i)
  exact (div_pos_iff_of_pos_right hp).mp (he ▸ mul_pos (mul_pos hvp hpos) hVpos)

end
end SPR.General.WideBoxes
