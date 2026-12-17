import RitzPk.Seeds.ReceiverIntersections

/-! A fixed, literal nine-cell enclosing simplex for the nonconvex planar parent.
The first two cells are the ordinary cap, the third fills the missing corner,
and the last six form a homothetic annulus. All certificates hold on 0<u<1/8.
The sign calculation is exact; no positive numerical sample is used as proof. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace RitzPk.PlanarGeometry
open Set RitzMain.Geometry.Collar RitzMain.Analysis.Sobolev
open scoped Classical

def collarCenter (u : ℝ) : Point := (1/3:ℝ) • (parent u 0+parent u 1+parent u 2)

def collarVertex (u : ℝ) : Fin 7 → Point :=
  ![parent u 0,parent u 1,parent u 2,parent u 3,
    4 • parent u 0-3 • collarCenter u,4 • parent u 1-3 • collarCenter u,4 • parent u 2-3 • collarCenter u]

def collarFaces : Fin 9 → Fin 3 → Fin 7 := ![![0, 1, 3], ![1, 2, 3], ![2, 0, 3], ![4, 5, 0], ![5, 1, 0], ![5, 6, 1], ![6, 2, 1], ![6, 4, 2], ![4, 0, 2]]

def collarTriples : Fin 35 → Fin 7 × Fin 7 × Fin 7 := ![(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,3,4), (0,3,5), (0,3,6), (0,4,5), (0,4,6), (0,5,6), (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,3,4), (1,3,5), (1,3,6), (1,4,5), (1,4,6), (1,5,6), (2,3,4), (2,3,5), (2,3,6), (2,4,5), (2,4,6), (2,5,6), (3,4,5), (3,4,6), (3,5,6), (4,5,6)]

def collarSortedCode : Fin 35 → ℤ := ![1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1]

def collarFactors : Fin 35 → ℝ × ℝ := ![(1,0), ((2/3),(-2/3)), (1,0), (1,0), (3,0), ((1/3),(-1/3)), (1,0), (3,0), (1,0), ((1/3),(-1/3)), ((7/3),(-7/3)), ((5/3),(-5/3)), (4,0), (4,0), (8,0), (0,1), (3,0), (1,0), (1,0), (2,-1), ((2/3),(-5/3)), ((2/3),(7/3)), (4,0), (8,0), (4,0), (1,0), ((1/3),(8/3)), ((1/3),(-4/3)), (8,0), (4,0), (4,0), ((20/3),(-8/3)), ((16/3),(-4/3)), (4,4), (16,0)]

def collarCode : Fin 7 → Fin 7 → Fin 7 → ℤ := ![![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, -1, -1, 1], ![0, -1, 0, -1, 1, -1, 1], ![0, -1, 1, 0, 1, -1, 1], ![0, 1, -1, -1, 0, 1, -1], ![0, 1, 1, 1, -1, 0, 1], ![0, -1, -1, -1, 1, -1, 0]], ![![0, 0, -1, -1, 1, 1, -1], ![0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 1, -1, -1], ![1, 0, -1, 0, 1, -1, -1], ![-1, 0, -1, -1, 0, 1, -1], ![-1, 0, 1, 1, -1, 0, 1], ![1, 0, 1, 1, 1, -1, 0]], ![![0, 1, 0, 1, -1, 1, -1], ![-1, 0, 0, -1, -1, 1, 1], ![0, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, -1, 1, 1], ![1, 1, 0, 1, 0, 1, -1], ![-1, -1, 0, -1, -1, 0, 1], ![1, -1, 0, -1, 1, -1, 0]], ![![0, 1, -1, 0, -1, 1, -1], ![-1, 0, 1, 0, -1, 1, 1], ![1, -1, 0, 0, 1, -1, -1], ![0, 0, 0, 0, 0, 0, 0], ![1, 1, -1, 0, 0, 1, -1], ![-1, -1, 1, 0, -1, 0, 1], ![1, -1, 1, 0, 1, -1, 0]], ![![0, -1, 1, 1, 0, -1, 1], ![1, 0, 1, 1, 0, -1, 1], ![-1, -1, 0, -1, 0, -1, 1], ![-1, -1, 1, 0, 0, -1, 1], ![0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 1], ![-1, -1, -1, -1, 0, -1, 0]], ![![0, -1, -1, -1, 1, 0, -1], ![1, 0, -1, -1, 1, 0, -1], ![1, 1, 0, 1, 1, 0, -1], ![1, 1, -1, 0, 1, 0, -1], ![-1, -1, -1, -1, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 1, 0, 0]], ![![0, 1, 1, 1, -1, 1, 0], ![-1, 0, -1, -1, -1, 1, 0], ![-1, 1, 0, 1, -1, 1, 0], ![-1, 1, -1, 0, -1, 1, 0], ![1, 1, 1, 1, 0, 1, 0], ![-1, -1, -1, -1, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0]]]

def collarWitness : Fin 9 → Fin 9 → Fin 7 × Fin 7 := ![![(0, 0), (1, 3), (3, 0), (0, 1), (0, 1), (1, 2), (1, 2), (2, 4), (2, 0)], ![(0, 0), (0, 0), (2, 3), (0, 5), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)], ![(0, 0), (0, 0), (0, 0), (0, 1), (0, 1), (1, 6), (1, 2), (2, 0), (2, 0)], ![(0, 0), (0, 0), (0, 0), (0, 0), (5, 0), (5, 0), (5, 0), (0, 4), (0, 4)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1), (1, 0), (2, 4), (0, 4)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1), (6, 1), (2, 3)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 2), (2, 1)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 2)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]

def collarDet (u : ℝ) (i : Fin 35) : ℝ :=
  let (a,b,c) := collarTriples i
  orient (collarVertex u a) (collarVertex u b) (collarVertex u c)

local macro "reduceCollarRow" : tactic =>
  `(tactic| (norm_num [orient,det,collarCenter,parent_coord0,parent_coord1,
    parent_coord2,parent_coord3,s,smul_eq_mul,nsmul_eq_mul] <;> ring_nf <;> simp))

theorem collarDet_factor (u : ℝ) (i : Fin 35) :
    (collarSortedCode i : ℝ)*collarDet u i = u*((collarFactors i).1+(collarFactors i).2*u) := by
  fin_cases i
  · change ((1 : ℤ) : ℝ) * orient (parent u 0) (parent u 1) (parent u 2) = u * (1 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 0) (parent u 1) (parent u 3) = u * ((2/3) + (-2/3) * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 0) (parent u 1) (4 • parent u 0 - 3 • collarCenter u) = u * (1 + 0 * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 0) (parent u 1) (4 • parent u 1 - 3 • collarCenter u) = u * (1 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 0) (parent u 1) (4 • parent u 2 - 3 • collarCenter u) = u * (3 + 0 * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 0) (parent u 2) (parent u 3) = u * ((1/3) + (-1/3) * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 0) (parent u 2) (4 • parent u 0 - 3 • collarCenter u) = u * (1 + 0 * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 0) (parent u 2) (4 • parent u 1 - 3 • collarCenter u) = u * (3 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 0) (parent u 2) (4 • parent u 2 - 3 • collarCenter u) = u * (1 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 0) (parent u 3) (4 • parent u 0 - 3 • collarCenter u) = u * ((1/3) + (-1/3) * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 0) (parent u 3) (4 • parent u 1 - 3 • collarCenter u) = u * ((7/3) + (-7/3) * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 0) (parent u 3) (4 • parent u 2 - 3 • collarCenter u) = u * ((5/3) + (-5/3) * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 0) (4 • parent u 0 - 3 • collarCenter u) (4 • parent u 1 - 3 • collarCenter u) = u * (4 + 0 * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 0) (4 • parent u 0 - 3 • collarCenter u) (4 • parent u 2 - 3 • collarCenter u) = u * (4 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 0) (4 • parent u 1 - 3 • collarCenter u) (4 • parent u 2 - 3 • collarCenter u) = u * (8 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 1) (parent u 2) (parent u 3) = u * (0 + 1 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 1) (parent u 2) (4 • parent u 0 - 3 • collarCenter u) = u * (3 + 0 * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 1) (parent u 2) (4 • parent u 1 - 3 • collarCenter u) = u * (1 + 0 * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 1) (parent u 2) (4 • parent u 2 - 3 • collarCenter u) = u * (1 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 1) (parent u 3) (4 • parent u 0 - 3 • collarCenter u) = u * (2 + -1 * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 1) (parent u 3) (4 • parent u 1 - 3 • collarCenter u) = u * ((2/3) + (-5/3) * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 1) (parent u 3) (4 • parent u 2 - 3 • collarCenter u) = u * ((2/3) + (7/3) * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 1) (4 • parent u 0 - 3 • collarCenter u) (4 • parent u 1 - 3 • collarCenter u) = u * (4 + 0 * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 1) (4 • parent u 0 - 3 • collarCenter u) (4 • parent u 2 - 3 • collarCenter u) = u * (8 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 1) (4 • parent u 1 - 3 • collarCenter u) (4 • parent u 2 - 3 • collarCenter u) = u * (4 + 0 * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 2) (parent u 3) (4 • parent u 0 - 3 • collarCenter u) = u * (1 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 2) (parent u 3) (4 • parent u 1 - 3 • collarCenter u) = u * ((1/3) + (8/3) * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 2) (parent u 3) (4 • parent u 2 - 3 • collarCenter u) = u * ((1/3) + (-4/3) * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 2) (4 • parent u 0 - 3 • collarCenter u) (4 • parent u 1 - 3 • collarCenter u) = u * (8 + 0 * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 2) (4 • parent u 0 - 3 • collarCenter u) (4 • parent u 2 - 3 • collarCenter u) = u * (4 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 2) (4 • parent u 1 - 3 • collarCenter u) (4 • parent u 2 - 3 • collarCenter u) = u * (4 + 0 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 3) (4 • parent u 0 - 3 • collarCenter u) (4 • parent u 1 - 3 • collarCenter u) = u * ((20/3) + (-8/3) * u)
    reduceCollarRow
  · change ((-1 : ℤ) : ℝ) * orient (parent u 3) (4 • parent u 0 - 3 • collarCenter u) (4 • parent u 2 - 3 • collarCenter u) = u * ((16/3) + (-4/3) * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (parent u 3) (4 • parent u 1 - 3 • collarCenter u) (4 • parent u 2 - 3 • collarCenter u) = u * (4 + 4 * u)
    reduceCollarRow
  · change ((1 : ℤ) : ℝ) * orient (4 • parent u 0 - 3 • collarCenter u) (4 • parent u 1 - 3 • collarCenter u) (4 • parent u 2 - 3 • collarCenter u) = u * (16 + 0 * u)
    reduceCollarRow

theorem collarDet_positive (u : ℝ) (hu : 0<u) (hu' : u<1/8) (i : Fin 35) :
    0<(collarSortedCode i : ℝ)*collarDet u i := by
  rw [collarDet_factor]
  apply mul_pos hu
  fin_cases i
  · change 0 < (1 : ℝ) + 0 * u
    linarith
  · change 0 < ((2/3) : ℝ) + (-2/3) * u
    linarith
  · change 0 < (1 : ℝ) + 0 * u
    linarith
  · change 0 < (1 : ℝ) + 0 * u
    linarith
  · change 0 < (3 : ℝ) + 0 * u
    linarith
  · change 0 < ((1/3) : ℝ) + (-1/3) * u
    linarith
  · change 0 < (1 : ℝ) + 0 * u
    linarith
  · change 0 < (3 : ℝ) + 0 * u
    linarith
  · change 0 < (1 : ℝ) + 0 * u
    linarith
  · change 0 < ((1/3) : ℝ) + (-1/3) * u
    linarith
  · change 0 < ((7/3) : ℝ) + (-7/3) * u
    linarith
  · change 0 < ((5/3) : ℝ) + (-5/3) * u
    linarith
  · change 0 < (4 : ℝ) + 0 * u
    linarith
  · change 0 < (4 : ℝ) + 0 * u
    linarith
  · change 0 < (8 : ℝ) + 0 * u
    linarith
  · change 0 < (0 : ℝ) + 1 * u
    linarith
  · change 0 < (3 : ℝ) + 0 * u
    linarith
  · change 0 < (1 : ℝ) + 0 * u
    linarith
  · change 0 < (1 : ℝ) + 0 * u
    linarith
  · change 0 < (2 : ℝ) + -1 * u
    linarith
  · change 0 < ((2/3) : ℝ) + (-5/3) * u
    linarith
  · change 0 < ((2/3) : ℝ) + (7/3) * u
    linarith
  · change 0 < (4 : ℝ) + 0 * u
    linarith
  · change 0 < (8 : ℝ) + 0 * u
    linarith
  · change 0 < (4 : ℝ) + 0 * u
    linarith
  · change 0 < (1 : ℝ) + 0 * u
    linarith
  · change 0 < ((1/3) : ℝ) + (8/3) * u
    linarith
  · change 0 < ((1/3) : ℝ) + (-4/3) * u
    linarith
  · change 0 < (8 : ℝ) + 0 * u
    linarith
  · change 0 < (4 : ℝ) + 0 * u
    linarith
  · change 0 < (4 : ℝ) + 0 * u
    linarith
  · change 0 < ((20/3) : ℝ) + (-8/3) * u
    linarith
  · change 0 < ((16/3) : ℝ) + (-4/3) * u
    linarith
  · change 0 < (4 : ℝ) + 4 * u
    linarith
  · change 0 < (16 : ℝ) + 0 * u
    linarith

def collarCycle (a b c : Fin 7) (i : Fin 35) : Prop :=
  let (x,y,z):=collarTriples i
  (a,b,c)=(x,y,z) ∨ (a,b,c)=(y,z,x) ∨ (a,b,c)=(z,x,y)
instance (a b c : Fin 7) (i : Fin 35) : Decidable (collarCycle a b c i) := by
  unfold collarCycle; infer_instance

def collarCodeCase (a b c : Fin 7) : Prop :=
  ((a=b ∨ b=c ∨ a=c) ∧ collarCode a b c=0) ∨
  ∃ i : Fin 35, (collarCycle a b c i ∧ collarCode a b c=collarSortedCode i) ∨
    (collarCycle b a c i ∧ collarCode a b c= -collarSortedCode i)
instance (a b c : Fin 7) : Decidable (collarCodeCase a b c) := by
  unfold collarCodeCase; infer_instance

theorem collarCode_cases : ∀ a b c, collarCodeCase a b c := by decide +kernel

theorem collarSorted_unit : ∀ i, collarSortedCode i=1 ∨ collarSortedCode i= -1 := by decide +kernel

theorem collarOrient_cycle (v : Fin 7 → Point) {a b c : Fin 7} {i : Fin 35}
    (h : collarCycle a b c i) : orient (v a) (v b) (v c) =
      orient (v (collarTriples i).1) (v (collarTriples i).2.1) (v (collarTriples i).2.2) := by
  rcases hs : collarTriples i with ⟨x,y,z⟩
  simp [collarCycle,hs] at h ⊢
  rcases h with h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩
  · rfl
  · exact orient_cyclic _ _ _
  · rw [orient_cyclic,orient_cyclic]

theorem collar_realizes_code (u : ℝ) (hu : 0<u) (hu' : u<1/8) (a b c : Fin 7) :
    realizesSign (collarCode a b c) (orient (collarVertex u a) (collarVertex u b) (collarVertex u c)) := by
  let v:=collarVertex u
  have hsort (i : Fin 35) : realizesSign (collarSortedCode i) (collarDet u i) := by
    have h:=collarDet_positive u hu hu' i
    rcases collarSorted_unit i with he|he <;> rw [he] at h ⊢ <;>
      unfold realizesSign <;> norm_num at h ⊢ <;> linarith
  rcases collarCode_cases a b c with ⟨hr,h0⟩|⟨i,hi|hi⟩
  · left; refine ⟨h0,?_⟩
    rcases hr with rfl|rfl|rfl <;> simp [orient,det] <;> ring
  · rw [hi.2,collarOrient_cycle v hi.1]; exact hsort i
  · rw [hi.2,orient_swap (v b) (v a) (v c),collarOrient_cycle v hi.1]
    exact realizesSign_neg (hsort i)

def collarLabels (i : Fin 9) : Finset (Fin 7) := Finset.univ.image (collarFaces i)
def collarZeros (a b : Fin 7) (I : Finset (Fin 7)) : Finset (Fin 7) := I.filter (fun q=>collarCode a b q=0)
def collarSeparator (a b : Fin 7) (I J : Finset (Fin 7)) : Prop :=
  (∀ q∈I,0≤collarCode a b q) ∧ (∀ q∈J,collarCode a b q≤0) ∧
    (collarZeros a b I=I∩J ∨ collarZeros a b J=I∩J)
instance (a b : Fin 7) (I J : Finset (Fin 7)) : Decidable (collarSeparator a b I J) := by
  unfold collarSeparator; infer_instance

theorem collar_finite_separators : ∀ i j : Fin 9, i<j →
    collarSeparator (collarWitness i j).1 (collarWitness i j).2 (collarLabels i) (collarLabels j) := by decide +kernel

theorem collar_faces_positive_code : ∀ i : Fin 9,
    collarCode (collarFaces i 0) (collarFaces i 1) (collarFaces i 2)=1 := by decide +kernel

theorem collar_third_label : ∀ a b : Fin 7, a≠b → ∃ c, collarCode a b c=1 ∨ collarCode a b c= -1 := by decide +kernel

theorem collarVertex_injective (u : ℝ) (hu : 0<u) (hu' : u<1/8) : Function.Injective (collarVertex u) := by
  intro a b he; by_contra hab
  obtain ⟨c,hc⟩:=collar_third_label a b hab
  have hs:=collar_realizes_code u hu hu' a b c
  have hz:orient (collarVertex u a) (collarVertex u b) (collarVertex u c)=0:=by rw [he]; simp [orient,det]
  have h0:collarCode a b c=0:=(realizesSign_zero_iff hs).mp hz
  rcases hc with h|h <;> rw [h] at h0 <;> norm_num at h0

def indexedLabelHull {L : Type*} [DecidableEq L] (v : L→Point) (I : Finset L) : Set Point := convexHull ℝ (v '' (I : Set L))

/-- A physical separating line proves precisely the common labeled hull.
One strict-side condition is enough, including disjoint hulls. The
physical proof does not require the vertex map to be injective. -/
theorem indexedLabelHull_inter_of_separator {L : Type*} [DecidableEq L] (v : L→Point) (I J : Finset L)
    (l : Point →L[ℝ] ℝ) (c : ℝ)
    (hi : ∀ j ∈ I,c≤l (v j)) (hj : ∀ j ∈ J,l (v j)≤c)
    (hz : (∀ j ∈ I,l (v j)=c→j∈I∩J) ∨ (∀ j ∈ J,l (v j)=c→j∈I∩J)) :
    indexedLabelHull v I ∩ indexedLabelHull v J = indexedLabelHull v (I∩J) := by
  have hI : indexedLabelHull v I ⊆ {x | c≤l x} := by
    apply convexHull_min
    · rintro x ⟨j,hj,rfl⟩; exact hi j hj
    · exact (convex_Ici c).affine_preimage l.toLinearMap.toAffineMap
  have hJ : indexedLabelHull v J ⊆ {x | l x≤c} := by
    apply convexHull_min
    · rintro x ⟨j,hj',rfl⟩; exact hj j hj'
    · exact (convex_Iic c).affine_preimage l.toLinearMap.toAffineMap
  apply Subset.antisymm
  · rintro x ⟨hx,hy⟩
    have he : l x=c := le_antisymm (hJ hy) (hI hx)
    rcases hz with hz|hz
    · have hcut:=convexHull_inter_supporting_level (v '' (I : Set L)) (-l) (-c)
          (by rintro _ ⟨j,hj,rfl⟩; simpa using hi j hj)
      have hmem : x∈convexHull ℝ (v '' (I : Set L) ∩ {x | (-l) x= -c}) := by
        rw [← hcut]; exact ⟨hx,by simp [he]⟩
      exact convexHull_mono (by rintro _ ⟨⟨j,hj,rfl⟩,hle⟩; exact ⟨j,hz j hj (by simpa using hle),rfl⟩) hmem
    · have hcut:=convexHull_inter_supporting_level (v '' (J : Set L)) l c
          (by rintro _ ⟨j,hj',rfl⟩; exact hj j hj')
      have hmem : x∈convexHull ℝ (v '' (J : Set L) ∩ {x | l x=c}) := by
        rw [← hcut]; exact ⟨hy,he⟩
      exact convexHull_mono (by rintro _ ⟨⟨j,hj,rfl⟩,hle⟩; exact ⟨j,hz j hj hle,rfl⟩) hmem
  · intro x hx
    exact ⟨convexHull_mono (Set.image_mono (by intro j hj; exact (Finset.mem_inter.mp hj).1)) hx,
      convexHull_mono (Set.image_mono (by intro j hj; exact (Finset.mem_inter.mp hj).2)) hx⟩

theorem collar_hulls_inter (u : ℝ) (hu : 0<u) (hu' : u<1/8) (i j : Fin 9) :
    indexedLabelHull (collarVertex u) (collarLabels i) ∩ indexedLabelHull (collarVertex u) (collarLabels j) =
      indexedLabelHull (collarVertex u) (collarLabels i∩collarLabels j) := by
  have directed (i j : Fin 9) (hij : i<j) :
      indexedLabelHull (collarVertex u) (collarLabels i) ∩ indexedLabelHull (collarVertex u) (collarLabels j) =
        indexedLabelHull (collarVertex u) (collarLabels i∩collarLabels j) := by
    let v:=collarVertex u
    let a:=(collarWitness i j).1
    let b:=(collarWitness i j).2
    let l:=lineFunctional (v a) (v b)
    have hsign(q : Fin 7):=collar_realizes_code u hu hu' a b q
    have he(q : Fin 7):l (v q)-l (v a)=orient (v a) (v b) (v q):=lineFunctional_diff _ _ _
    obtain ⟨hi,hj,hz⟩:=collar_finite_separators i j hij
    apply indexedLabelHull_inter_of_separator v _ _ l (l (v a))
    · intro q hq; have h:=realizesSign_nonneg (hsign q) (hi q hq); linarith [he q]
    · intro q hq; have h:=realizesSign_nonpos (hsign q) (hj q hq); linarith [he q]
    rcases hz with hz|hz
    · left; intro q hq hzero; rw [← hz]
      exact Finset.mem_filter.mpr ⟨hq,(realizesSign_zero_iff (hsign q)).mp (by linarith [he q])⟩
    · right; intro q hq hzero; rw [← hz]
      exact Finset.mem_filter.mpr ⟨hq,(realizesSign_zero_iff (hsign q)).mp (by linarith [he q])⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact directed i j h
  · simp
  · simpa only [inter_comm,Finset.inter_comm] using directed j i h

end RitzPk.PlanarGeometry
