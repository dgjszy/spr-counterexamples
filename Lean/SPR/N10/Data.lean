import SPR.General.Boxes

/-!
# The rational tenth-order box and its test nodes

The two choices of ratio vector implement B15/B16 and B17a. The old box
only specifies units and test nodes. The source coefficients of each test
are selected from the B17a box.
-/
namespace SPR.N10

open General Polynomial

private def invTen (k : ℕ) : ℚ := 1 / 10 ^ k

def z : ℚ := invTen 24
def gamma : ℚ := invTen 6
def tau : ℚ := invTen 8
def narrow : ℚ := z ^ 10
def q : ℚ := 1 - invTen 300

/-- The B16 ratios use `q'=1`, and the B17a ratios use `q'=q`. -/
def ratio (q' : ℚ) (j : ℕ) : ℚ :=
  ([narrow, gamma / q', q', q', narrow, gamma / q', q', q', narrow, gamma / q', 1]
    : List ℚ).getD j 0

/-- Reciprocal of the B15 four-coefficient ratio at index `i`, for `1 ≤ i ≤ 8`. -/
def reciprocalGate (i : ℕ) : ℚ :=
  let h := (i + 1) / 2
  (1 - z ^ (h + 1)) * (if h = 2 then
    if i % 2 = 1 then 1 - gamma * tau else tau
    else 1 / (1 + gamma))

private def unscaledUpper (q' : ℚ) : List ℚ :=
  (List.range 8).foldl (fun u k ↦
    let i := k + 1
    u ++ [reciprocalGate i * ratio q' i * ratio q' (i + 1) *
      u.getD i 0 * u.getD (i + 1) 0 / u.getD (i - 1) 0]) [1, 1, 1]

/-- The upper endpoint from the recurrence, divided by the tenth coefficient. -/
def upper (q' : ℚ) (j : ℕ) : ℚ :=
  (unscaledUpper q').getD j 0 / (unscaledUpper q').getD 10 0

/-- The lower endpoint from the same recurrence and ratio at `j`. -/
def lower (q' : ℚ) (j : ℕ) : ℚ := ratio q' j * upper q' j

set_option maxRecDepth 8192

theorem endpoint_width (j : Fin 10) : 0 < lower q j ∧ lower q j < upper q j := by
  revert j
  decide +kernel

theorem leading_endpoints : lower q 10 = 1 ∧ upper q 10 = 1 := by
  decide +kernel

/-- The four B17a model gates retain their exact B15 values. -/
theorem exact_model_gates (i : Fin 4) :
    let k := 2 * ((i : ℕ) + 1)
    let χ := ratio q (k - 1) * ratio q (k + 1)
    let d := upper q (k - 2) * upper q (k + 1) / (lower q (k - 1) * lower q k)
    let f := upper q (k - 1) * upper q (k + 2) / (lower q k * lower q (k + 1))
    max (d + χ * f) (χ * d + f) = 1 - z ^ ((i : ℕ) + 2) := by
  revert i
  decide +kernel

/-- The actual B17a box with ten independent, positive-width intervals. -/
noncomputable def box : Box 10 where
  lower j := lower q j
  upper j := upper q j
  ordered j := by exact_mod_cast (endpoint_width j).2.le

theorem fullWidthRational : box.FullWidthRational := by
  intro j
  exact ⟨by
    change (↑(lower q j) : ℝ) < ↑(upper q j)
    exact_mod_cast (endpoint_width j).2, lower q j, upper q j, rfl, rfl⟩

/-- One of the four alternating coefficient vertices, in the orientation of band `h`. -/
def vertex (h : ℕ) (evenHigh oddHigh : Bool) (j : ℕ) : ℚ :=
  let positive := (j / 2 + h - 1) % 2 == 0
  let high := if j % 2 = 0 then evenHigh else oddHigh
  if positive == high then upper q j else lower q j

theorem vertex_leading (h : ℕ) (evenHigh oddHigh : Bool) :
    vertex h evenHigh oddHigh 10 = 1 := by
  simp only [vertex]
  split <;> simp [leading_endpoints]

theorem vertex_mem (h : ℕ) (evenHigh oddHigh : Bool) :
    box.Contains (monicPoly (fun j : Fin 10 ↦ (vertex h evenHigh oddHigh j : ℝ))) := by
  apply box.contains_monicPoly
  intro j
  have hw := box.ordered j
  change (↑(lower q j) : ℝ) ≤ ↑(vertex h evenHigh oddHigh j) ∧
    (↑(vertex h evenHigh oddHigh j) : ℝ) ≤ ↑(upper q j)
  simp only [vertex]
  split <;> split <;> exact ⟨by first | exact hw | exact le_rfl,
    by first | exact hw | exact le_rfl⟩

/-- The B16 frequency scale at the centre `k=2h`, where `1 ≤ h ≤ 4`. -/
def scale (h : ℕ) : ℚ := upper 1 (2 * h - 1) / upper 1 (2 * h + 1)

def bandLeft (h : ℕ) : ℚ :=
  scale h * ratio 1 (2 * h - 1) * (1 - invTen 155)

def bandRight (h : ℕ) : ℚ :=
  scale h * (1 + invTen 155) / ratio 1 (2 * h + 1)

def evenAxis (a : ℕ → ℚ) (t : ℚ) : ℚ := ∑ k : Fin 6, a (2 * k) * (-t) ^ (k : ℕ)
def oddAxis (a : ℕ → ℚ) (t : ℚ) : ℚ := ∑ k : Fin 5, a (2 * k + 1) * (-t) ^ (k : ℕ)

/-- The left and right gates are positive and the four root bands are disjoint. -/
theorem band_order :
    0 < bandLeft 1 ∧ bandLeft 1 < bandRight 1 ∧ bandRight 1 < bandLeft 2 ∧
    bandLeft 2 < bandRight 2 ∧ bandRight 2 < bandLeft 3 ∧
    bandLeft 3 < bandRight 3 ∧ bandRight 3 < bandLeft 4 ∧ bandLeft 4 < bandRight 4 := by
  decide +kernel

/-- Exact tests of the appropriate extremal axis at both endpoints of every band. -/
theorem band_signs (i : Fin 4) :
    let h := (i : ℕ) + 1
    let orientation : ℚ := (-1) ^ (i : ℕ)
    0 < orientation * oddAxis (vertex h true false) (bandLeft h) ∧
    orientation * oddAxis (vertex h true true) (bandRight h) < 0 ∧
    orientation * evenAxis (vertex h true false) (bandLeft h) < 0 ∧
    orientation * evenAxis (vertex h true true) (bandRight h) < 0 := by
  revert i
  decide +kernel

/-- The B16 rational units for the eleven free numerator coefficients. -/
def unit (j : ℕ) : ℚ :=
  let pOdd := fun h : ℕ ↦ upper 1 (2 * h + 1) / upper 1 1
  if j = 0 then lower 1 1 / upper 1 2
  else if j = 10 then pOdd 4 * lower 1 9 / (narrow * upper 1 8)
  else if j % 2 = 1 then pOdd (j / 2)
  else pOdd (j / 2) * upper 1 (j - 1) / lower 1 j

theorem unit_pos (j : Fin 11) : 0 < unit j := by
  revert j
  decide +kernel

structure Test where
  band : ℕ
  squaredFrequency : ℚ
  evenHigh : Bool
  oddHigh : Bool
  divisor : ℚ

private def testInBand (h : ℕ) (v : ℚ) (eh oh : Bool) (d : ℚ) : Test :=
  ⟨h, scale h * v, eh, oh, d⟩

private def firstTests : Fin 11 → Test :=
  let a := invTen 15
  ![testInBand 1 (gamma * (1 - a)) true false (gamma * a),
    testInBand 1 (1 + a) true true a,
    testInBand 1 (invTen 18) false false gamma,
    testInBand 1 4 false true 16,
    testInBand 2 (1 + a) true false a,
    testInBand 2 4 true true 4,
    testInBand 3 (gamma * (1 - a)) true false (gamma * a),
    testInBand 3 (1 - a) true true a,
    testInBand 3 (1/4) true false (1/4),
    testInBand 4 (1 + a) true false a,
    testInBand 4 ((1 - a) / gamma) true true (a / gamma)]

/-- The twelfth squared frequency uses the third test's B17a vertex. -/
def lastNode : ℚ :=
  10 ^ 12 * (1 + ∑ j : Fin 10, vertex 1 false false j) *
    (1 + ∑ j : Fin 10, unit j / unit 10)

set_option maxRecDepth 8192 in
/-- A finite right endpoint for the final even-root gap. -/
theorem final_gap : bandRight 4 < lastNode ∧ evenAxis (vertex 1 true true) lastNode < 0 := by
  decide +kernel

/-- The twelve specified rational squared frequencies with their actual B17a sources. -/
def test (i : Fin 12) : Test :=
  if hi : (i : ℕ) < 11 then firstTests ⟨i, hi⟩ else ⟨1, lastNode, false, false, 1⟩

def source (i : Fin 12) (j : ℕ) : ℚ :=
  vertex (test i).band (test i).evenHigh (test i).oddHigh j

noncomputable def denominator (i : Fin 12) : ℝ[X] :=
  monicPoly (fun j : Fin 10 ↦ (source i j : ℝ))

theorem denominator_mem (i : Fin 12) : box.Contains (denominator i) := vertex_mem _ _ _

/-- The four actual alternating vertices, oriented as in the first band. -/
noncomputable def actualVertex (k : Fin 4) : ℝ[X] :=
  monicPoly (fun j : Fin 10 ↦ (vertex 1 ((k : ℕ) / 2 == 1) ((k : ℕ) % 2 == 1) j : ℝ))

/-- Which of the four actual vertices is used at each node. -/
def vertexIndex : Fin 12 → Fin 4 := ![2, 3, 0, 1, 1, 0, 2, 3, 2, 1, 0, 0]

private theorem source_vertexIndex (i : Fin 12) (j : Fin 10) :
    source i j =
      vertex 1 ((vertexIndex i : ℕ) / 2 == 1) ((vertexIndex i : ℕ) % 2 == 1) j := by
  revert i j
  decide +kernel

/-- Each of the twelve tests uses its indicated actual vertex of the new box. -/
theorem denominator_eq_actualVertex (i : Fin 12) :
    denominator i = actualVertex (vertexIndex i) := by
  unfold denominator actualVertex
  simp only [source_vertexIndex]

/-- Every one of the four alternating choices is used by a test. -/
theorem vertexIndex_surjective : Function.Surjective vertexIndex := by
  intro k
  fin_cases k
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private theorem vertices_separated (k l : Fin 4) :
    (∀ j : Fin 10,
      vertex 1 ((k : ℕ) / 2 == 1) ((k : ℕ) % 2 == 1) j =
        vertex 1 ((l : ℕ) / 2 == 1) ((l : ℕ) % 2 == 1) j) → k = l := by
  revert k l
  decide +kernel

/-- These four vertices are distinct in the actual polynomial box. -/
theorem actualVertex_injective : Function.Injective actualVertex := by
  intro k l h
  apply vertices_separated
  intro j
  have hj := congrArg (fun a : ℝ[X] ↦ a.coeff j) h
  simp only [actualVertex, coeff_monicPoly] at hj
  exact_mod_cast hj

theorem node_pos (i : Fin 12) : 0 < (test i).squaredFrequency := by
  revert i
  decide +kernel

set_option maxRecDepth 8192 in
/-- The twelve tested squared frequencies are pairwise distinct. -/
theorem distinct_nodes : Function.Injective (fun i : Fin 12 ↦ (test i).squaredFrequency) := by
  change ∀ i j : Fin 12, (test i).squaredFrequency = (test j).squaredFrequency → i = j
  decide +kernel

end SPR.N10
