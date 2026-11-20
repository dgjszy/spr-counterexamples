import SPR.General.StableBoxes

/-!
# Continuation of affine equations in a compact coefficient region

For the A70 stationarity equations we use their linearity in the numerator
coefficients. A homotopy with all feasible zeros in the interior can continue
from the reference system to the actual system.
-/
namespace SPR.General.WideBoxes

open Matrix Set Filter
open scoped Topology

private theorem injective_at_interior_solutions {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : IsCompact S) (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hInterior : ∀ x ∈ S, A *ᵥ x = b → x ∈ interior S)
    (x : ι → ℝ) (hx : x ∈ S) (hxb : A *ᵥ x = b) : Function.Injective A.mulVec := by
  have hk (v : ι → ℝ) (hv : A *ᵥ v = 0) : v = 0 := by
    let f (r : ℝ) := x + r • v
    have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have hfiber (r : ℝ) : A *ᵥ f r = b := by
      change A *ᵥ (x + r • v) = b
      rw [mulVec_add, mulVec_smul, hxb, hv, smul_zero, add_zero]
    have hclopen : IsClopen (f ⁻¹' S) := by
      refine ⟨hS.isClosed.preimage hf, ?_⟩
      have heq : f ⁻¹' S = f ⁻¹' interior S := by
        ext r
        exact ⟨fun hr ↦ hInterior _ hr (hfiber r), fun hr ↦ interior_subset (s := S) (show f r ∈ interior S from hr)⟩
      rw [heq]
      exact isOpen_interior.preimage hf
    have hAll := hclopen.eq_univ (show (f ⁻¹' S).Nonempty from ⟨0, by simpa [f] using hx⟩)
    obtain ⟨C, hC⟩ := hS.isBounded.exists_norm_le
    by_contra hn
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hn
    let r : ℝ := max 0 (C + ‖x‖ + 1) / ‖v‖
    have hr : 0 ≤ r := div_nonneg (le_max_left _ _) hvpos.le
    have hrMem : f r ∈ S := by
      change r ∈ f ⁻¹' S
      rw [hAll]
      exact mem_univ _
    have hrv : ‖r • v‖ ≤ C + ‖x‖ := by
      calc
        ‖r • v‖ = ‖f r - x‖ := by rw [show f r - x = r • v by dsimp [f]; abel]
        _ ≤ ‖f r‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ C + ‖x‖ := add_le_add (hC _ hrMem) le_rfl
    rw [norm_smul, Real.norm_of_nonneg hr] at hrv
    dsimp [r] at hrv
    rw [div_mul_cancel₀ _ hvpos.ne'] at hrv
    linarith [le_max_right 0 (C + ‖x‖ + 1)]
  intro v w h
  exact sub_eq_zero.mp (hk (v - w) (by rw [mulVec_sub, h, sub_self]))

/-- A continuous homotopy of square affine systems has a feasible endpoint
if it has a feasible initial solution and no feasible boundary zero. -/
theorem exists_of_affine_homotopy {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : IsCompact S)
    (A : ℝ → Matrix ι ι ℝ) (b : ℝ → ι → ℝ) (hA : Continuous A) (hb : Continuous b)
    (hstart : ∃ x ∈ S, A 0 *ᵥ x = b 0)
    (hInterior : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, A t *ᵥ x = b t → x ∈ interior S) :
    ∃ x ∈ S, A 1 *ᵥ x = b 1 := by
  classical
  let T := Icc (0 : ℝ) 1
  letI : PreconnectedSpace T :=
    isPreconnected_iff_preconnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPreconnected)
  let E : Set T := {t | ∃ x ∈ S, A t *ᵥ x = b t}
  have hEclosed : IsClosed E := by
    have ho : IsOpen {t : ℝ | ∀ x ∈ S, A t *ᵥ x ≠ b t} :=
      isOpen_universal_compact hS
        (isOpen_ne_fun (hA.comp continuous_fst |>.matrix_mulVec continuous_snd)
          (hb.comp continuous_fst))
    apply isOpen_compl_iff.mp
    convert ho.preimage continuous_subtype_val using 1
    ext t
    simp [E]
  have hEopen : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨x, hx, he⟩ := ht
    have hinj := injective_at_interior_solutions hS (A t) (b t)
      (hInterior t t.property) x hx he
    have hu := mulVec_injective_iff_isUnit.mp hinj
    have hd := (isUnit_iff_isUnit_det _).mp hu
    let g (t : T) := (A t)⁻¹ *ᵥ b t
    have hAA : Continuous (fun t : T ↦ A t) := hA.comp continuous_subtype_val
    have hbB : Continuous (fun t : T ↦ b t) := hb.comp continuous_subtype_val
    have hInv : ContinuousAt (fun v : T ↦ (A v)⁻¹) t := by
      have hInv0 : ContinuousAt (fun M : Matrix ι ι ℝ ↦ M⁻¹) (A t) := by
        apply continuousAt_matrix_inv
        simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd.ne_zero
      exact ContinuousAt.comp (f := fun t : T ↦ A t) hInv0 hAA.continuousAt
    have hg : ContinuousAt g t := by
      have hCont : Continuous (fun v : Matrix ι ι ℝ × (ι → ℝ) ↦ v.1 *ᵥ v.2) :=
        continuous_fst.matrix_mulVec continuous_snd
      exact ContinuousAt.comp (f := fun t : T ↦ ((A t)⁻¹, b t)) hCont.continuousAt
        (hInv.prodMk hbB.continuousAt)
    have hgx : g t = x := by
      change (A t)⁻¹ *ᵥ b t = x
      rw [← he, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
    have htI : g t ∈ interior S := hgx ▸ hInterior t t.property x hx he
    have hEventually : ∀ᶠ v in 𝓝 t, g v ∈ interior S :=
      hg.eventually_mem (isOpen_interior.mem_nhds htI)
    have hdet : ∀ᶠ v : T in 𝓝 t, (A v).det ≠ 0 :=
      (hAA.matrix_det.continuousAt (x := t)).eventually_ne hd.ne_zero
    filter_upwards [hEventually, hdet] with v hv hvd
    refine ⟨g v, interior_subset hv, ?_⟩
    change A v *ᵥ ((A v)⁻¹ *ᵥ b v) = b v
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hvd), one_mulVec]
  let z : T := ⟨0, by constructor <;> norm_num⟩
  let o : T := ⟨1, by constructor <;> norm_num⟩
  have hAll := IsClopen.eq_univ ⟨hEclosed, hEopen⟩ ⟨z, hstart⟩
  have h : o ∈ E := by rw [hAll]; exact mem_univ _
  exact h

end SPR.General.WideBoxes
