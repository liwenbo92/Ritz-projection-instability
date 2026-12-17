import RitzPk.Seeds.PlanarPositiveGeometry

/-! Exact oriented-matroid certificate for the receiver with its two cap
triangles filled. The signs are obtained by two *ordered* finite
polynomial factorizations, first in the gap ζ, then in η. This is a
geometric refinement of the allowed positive parameter intervals; it
makes no claim about the later spectral limits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace RitzPk.PlanarGeometry
open Set Filter
open scoped Topology

def sortedTriples : Fin 56 → Fin 8 × Fin 8 × Fin 8 :=
![
  (0, 1, 2),
  (0, 1, 3),
  (0, 1, 4),
  (0, 1, 5),
  (0, 1, 6),
  (0, 1, 7),
  (0, 2, 3),
  (0, 2, 4),
  (0, 2, 5),
  (0, 2, 6),
  (0, 2, 7),
  (0, 3, 4),
  (0, 3, 5),
  (0, 3, 6),
  (0, 3, 7),
  (0, 4, 5),
  (0, 4, 6),
  (0, 4, 7),
  (0, 5, 6),
  (0, 5, 7),
  (0, 6, 7),
  (1, 2, 3),
  (1, 2, 4),
  (1, 2, 5),
  (1, 2, 6),
  (1, 2, 7),
  (1, 3, 4),
  (1, 3, 5),
  (1, 3, 6),
  (1, 3, 7),
  (1, 4, 5),
  (1, 4, 6),
  (1, 4, 7),
  (1, 5, 6),
  (1, 5, 7),
  (1, 6, 7),
  (2, 3, 4),
  (2, 3, 5),
  (2, 3, 6),
  (2, 3, 7),
  (2, 4, 5),
  (2, 4, 6),
  (2, 4, 7),
  (2, 5, 6),
  (2, 5, 7),
  (2, 6, 7),
  (3, 4, 5),
  (3, 4, 6),
  (3, 4, 7),
  (3, 5, 6),
  (3, 5, 7),
  (3, 6, 7),
  (4, 5, 6),
  (4, 5, 7),
  (4, 6, 7),
  (5, 6, 7)
  ]

def sortedSigns : Fin 56 → ℝ :=
![
  1,
  -1,
  1,
  1,
  -1,
  1,
  1,
  -1,
  1,
  1,
  1,
  1,
  -1,
  -1,
  -1,
  1,
  -1,
  1,
  1,
  1,
  -1,
  1,
  1,
  1,
  1,
  1,
  -1,
  -1,
  -1,
  -1,
  -1,
  1,
  1,
  1,
  1,
  -1,
  1,
  1,
  1,
  1,
  -1,
  -1,
  -1,
  -1,
  1,
  1,
  1,
  1,
  1,
  -1,
  -1,
  -1,
  1,
  1,
  -1,
  1
  ]

def zOrder : Fin 56 → ℕ :=
![
  0,
  0,
  1,
  0,
  0,
  1,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0
  ]

def etaOrder : Fin 56 → ℕ :=
![
  1,
  1,
  1,
  1,
  1,
  1,
  0,
  1,
  0,
  0,
  0,
  1,
  0,
  0,
  0,
  1,
  1,
  0,
  0,
  0,
  0,
  0,
  1,
  0,
  0,
  0,
  1,
  0,
  0,
  0,
  1,
  1,
  0,
  0,
  0,
  0,
  0,
  1,
  1,
  0,
  0,
  0,
  0,
  1,
  0,
  0,
  0,
  0,
  0,
  1,
  0,
  0,
  0,
  0,
  0,
  0
  ]

def tripleDet (u η ζ : ℝ) (i : Fin 56) : ℝ :=
  let (a,b,c) := sortedTriples i
  orient (receiverVertices u η ζ a) (receiverVertices u η ζ b) (receiverVertices u η ζ c)

/-- Explicit polynomial after removing the exact gap power and multiplying
by the required sign. No division by a vanishing parameter. -/
private def gapReducedEntry0 (_u η _ζ : ℝ) : ℝ :=
  η^2 +η

private def gapReducedEntry1 (_u η _ζ : ℝ) : ℝ :=
  ((1:ℝ)/2)*η^2 +((1:ℝ)/2)*η

private def gapReducedEntry2 (u η _ζ : ℝ) : ℝ :=
  -((1:ℝ)/4)*u*η^2 +((1:ℝ)/8)*u*η

private def gapReducedEntry3 (u η ζ : ℝ) : ℝ :=
  ((7:ℝ)/4)*u*η^2*ζ -(2:ℝ)*u*η^2 -((7:ℝ)/8)*u*η*ζ +u*η

private def gapReducedEntry4 (u η ζ : ℝ) : ℝ :=
  ((5:ℝ)/4)*u*η^2*ζ -u*η^2 -((5:ℝ)/8)*u*η*ζ +((1:ℝ)/2)*u*η

private def gapReducedEntry5 (u η _ζ : ℝ) : ℝ :=
  -((1:ℝ)/4)*u*η^2 +((1:ℝ)/8)*u*η

private def gapReducedEntry6 (_u η _ζ : ℝ) : ℝ :=
  -η^2 +(1:ℝ)

private def gapReducedEntry7 (u η ζ : ℝ) : ℝ :=
  -((1:ℝ)/2)*u*η*ζ +((1:ℝ)/4)*u*ζ +η^2*ζ +((1:ℝ)/2)*η^2 +((1:ℝ)/2)*η*ζ +((1:ℝ)/2)*η -((1:ℝ)/2)*ζ

private def gapReducedEntry8 (u η ζ : ℝ) : ℝ :=
  ((8:ℝ)/3)*u*η^2*ζ -((8:ℝ)/3)*u*η^2 -((13:ℝ)/6)*u*η*ζ +((8:ℝ)/3)*u*η +((5:ℝ)/12)*u*ζ -((2:ℝ)/3)*u +((1:ℝ)/3)*η^2*ζ -((11:ℝ)/6)*η^2 +((1:ℝ)/6)*η*ζ -((7:ℝ)/6)*η -((1:ℝ)/6)*ζ +((2:ℝ)/3)

private def gapReducedEntry9 (u η ζ : ℝ) : ℝ :=
  -((4:ℝ)/3)*u*η^2*ζ +((4:ℝ)/3)*u*η^2 +((11:ℝ)/6)*u*η*ζ -((4:ℝ)/3)*u*η -((7:ℝ)/12)*u*ζ +((1:ℝ)/3)*u +((1:ℝ)/3)*η^2*ζ -((11:ℝ)/6)*η^2 +((1:ℝ)/6)*η*ζ -((7:ℝ)/6)*η -((1:ℝ)/6)*ζ +((2:ℝ)/3)

private def gapReducedEntry10 (u η ζ : ℝ) : ℝ :=
  -((4:ℝ)/3)*u*η^2*ζ +((4:ℝ)/3)*u*η^2 -((1:ℝ)/6)*u*η*ζ +((2:ℝ)/3)*u*η +((5:ℝ)/12)*u*ζ -((2:ℝ)/3)*u +((1:ℝ)/3)*η^2*ζ -((11:ℝ)/6)*η^2 +((1:ℝ)/6)*η*ζ -((7:ℝ)/6)*η -((1:ℝ)/6)*ζ +((2:ℝ)/3)

private def gapReducedEntry11 (u η ζ : ℝ) : ℝ :=
  -((1:ℝ)/4)*u*η^2*ζ +((1:ℝ)/8)*u*η*ζ +((1:ℝ)/2)*η^2*ζ +((1:ℝ)/4)*η^2 +((1:ℝ)/4)*η*ζ +((1:ℝ)/4)*η -((1:ℝ)/4)*ζ

private def gapReducedEntry12 (u η ζ : ℝ) : ℝ :=
  -((5:ℝ)/12)*u*η^2*ζ +((2:ℝ)/3)*u*η^2 +((37:ℝ)/24)*u*η*ζ -((5:ℝ)/3)*u*η -((2:ℝ)/3)*u*ζ +((2:ℝ)/3)*u +((1:ℝ)/6)*η^2*ζ -((11:ℝ)/12)*η^2 +((1:ℝ)/12)*η*ζ -((7:ℝ)/12)*η -((1:ℝ)/12)*ζ +((1:ℝ)/3)

private def gapReducedEntry13 (u η ζ : ℝ) : ℝ :=
  ((7:ℝ)/12)*u*η^2*ζ -((1:ℝ)/3)*u*η^2 -((23:ℝ)/24)*u*η*ζ +((5:ℝ)/6)*u*η +((1:ℝ)/3)*u*ζ -((1:ℝ)/3)*u +((1:ℝ)/6)*η^2*ζ -((11:ℝ)/12)*η^2 +((1:ℝ)/12)*η*ζ -((7:ℝ)/12)*η -((1:ℝ)/12)*ζ +((1:ℝ)/3)

private def gapReducedEntry14 (u η ζ : ℝ) : ℝ :=
  -((5:ℝ)/12)*u*η^2*ζ +((2:ℝ)/3)*u*η^2 -((11:ℝ)/24)*u*η*ζ +((1:ℝ)/3)*u*η +((1:ℝ)/3)*u*ζ -((1:ℝ)/3)*u +((1:ℝ)/6)*η^2*ζ -((11:ℝ)/12)*η^2 +((1:ℝ)/12)*η*ζ -((7:ℝ)/12)*η -((1:ℝ)/12)*ζ +((1:ℝ)/3)

private def gapReducedEntry15 (u η ζ : ℝ) : ℝ :=
  -((2:ℝ)/3)*u^2*η^2*ζ^2 +((2:ℝ)/3)*u^2*η^2*ζ +((2:ℝ)/3)*u^2*η*ζ^2 -((2:ℝ)/3)*u^2*η*ζ -((1:ℝ)/6)*u^2*ζ^2 +((1:ℝ)/6)*u^2*ζ +((5:ℝ)/3)*u*η^2*ζ^2 -((2:ℝ)/3)*u*η^2*ζ -u*η^2 -((5:ℝ)/3)*u*η*ζ^2 +((7:ℝ)/6)*u*η*ζ +((1:ℝ)/2)*u*η +((5:ℝ)/12)*u*ζ^2 -((5:ℝ)/12)*u*ζ

private def gapReducedEntry16 (u η ζ : ℝ) : ℝ :=
  -((1:ℝ)/3)*u^2*η^2*ζ^2 +((1:ℝ)/3)*u^2*η^2*ζ +((1:ℝ)/3)*u^2*η*ζ^2 -((1:ℝ)/3)*u^2*η*ζ -((1:ℝ)/12)*u^2*ζ^2 +((1:ℝ)/12)*u^2*ζ +((4:ℝ)/3)*u*η^2*ζ^2 -((5:ℝ)/6)*u*η^2*ζ -((1:ℝ)/2)*u*η^2 -((4:ℝ)/3)*u*η*ζ^2 +((13:ℝ)/12)*u*η*ζ +((1:ℝ)/4)*u*η +((1:ℝ)/3)*u*ζ^2 -((1:ℝ)/3)*u*ζ

private def gapReducedEntry17 (u η ζ : ℝ) : ℝ :=
  ((1:ℝ)/3)*u^2*η^2*ζ -((1:ℝ)/3)*u^2*η^2 -((1:ℝ)/3)*u^2*η*ζ +((1:ℝ)/3)*u^2*η +((1:ℝ)/12)*u^2*ζ -((1:ℝ)/12)*u^2 -((1:ℝ)/3)*u*η^2*ζ +((1:ℝ)/3)*u*η^2 +((1:ℝ)/3)*u*η*ζ -((1:ℝ)/3)*u*η -((1:ℝ)/12)*u*ζ +((1:ℝ)/12)*u

private def gapReducedEntry18 (u η ζ : ℝ) : ℝ :=
  u^2*η^2*ζ^2 -u^2*η^2*ζ -u^2*η*ζ^2 +u^2*η*ζ +((1:ℝ)/4)*u^2*ζ^2 -((1:ℝ)/4)*u^2*ζ +u*η^2*ζ^2 -((13:ℝ)/2)*u*η^2*ζ +((11:ℝ)/2)*u*η^2 -u*η*ζ^2 +((23:ℝ)/4)*u*η*ζ -((19:ℝ)/4)*u*η +((1:ℝ)/4)*u*ζ^2 -((5:ℝ)/4)*u*ζ +u

private def gapReducedEntry19 (u η ζ : ℝ) : ℝ :=
  -((5:ℝ)/3)*u^2*η^2*ζ^2 +((13:ℝ)/3)*u^2*η^2*ζ -((8:ℝ)/3)*u^2*η^2 +((5:ℝ)/3)*u^2*η*ζ^2 -((13:ℝ)/3)*u^2*η*ζ +((8:ℝ)/3)*u^2*η -((5:ℝ)/12)*u^2*ζ^2 +((13:ℝ)/12)*u^2*ζ -((2:ℝ)/3)*u^2 +((2:ℝ)/3)*u*η^2*ζ^2 -((13:ℝ)/3)*u*η^2*ζ +((11:ℝ)/3)*u*η^2 -((2:ℝ)/3)*u*η*ζ^2 +((23:ℝ)/6)*u*η*ζ -((19:ℝ)/6)*u*η +((1:ℝ)/6)*u*ζ^2 -((5:ℝ)/6)*u*ζ +((2:ℝ)/3)*u

private def gapReducedEntry20 (u η ζ : ℝ) : ℝ :=
  -((4:ℝ)/3)*u^2*η^2*ζ^2 +((8:ℝ)/3)*u^2*η^2*ζ -((4:ℝ)/3)*u^2*η^2 +((4:ℝ)/3)*u^2*η*ζ^2 -((8:ℝ)/3)*u^2*η*ζ +((4:ℝ)/3)*u^2*η -((1:ℝ)/3)*u^2*ζ^2 +((2:ℝ)/3)*u^2*ζ -((1:ℝ)/3)*u^2 +((1:ℝ)/3)*u*η^2*ζ^2 -((13:ℝ)/6)*u*η^2*ζ +((11:ℝ)/6)*u*η^2 -((1:ℝ)/3)*u*η*ζ^2 +((23:ℝ)/12)*u*η*ζ -((19:ℝ)/12)*u*η +((1:ℝ)/12)*u*ζ^2 -((5:ℝ)/12)*u*ζ +((1:ℝ)/3)*u

private def gapReducedEntry21 (_u η _ζ : ℝ) : ℝ :=
  ((1:ℝ)/2)*η^2 +((3:ℝ)/2)*η +(1:ℝ)

private def gapReducedEntry22 (u η ζ : ℝ) : ℝ :=
  ((1:ℝ)/4)*u*η^2*ζ +((3:ℝ)/8)*u*η*ζ -((1:ℝ)/4)*u*ζ -η^2*ζ +((1:ℝ)/2)*η^2 -((1:ℝ)/2)*η*ζ +((1:ℝ)/2)*η +((1:ℝ)/2)*ζ

private def gapReducedEntry23 (u η ζ : ℝ) : ℝ :=
  ((11:ℝ)/12)*u*η^2*ζ -((2:ℝ)/3)*u*η^2 -((31:ℝ)/24)*u*η*ζ +((5:ℝ)/3)*u*η +((5:ℝ)/12)*u*ζ -((2:ℝ)/3)*u +((1:ℝ)/3)*η^2*ζ -((5:ℝ)/6)*η^2 +((1:ℝ)/6)*η*ζ -((1:ℝ)/6)*η -((1:ℝ)/6)*ζ +((2:ℝ)/3)

private def gapReducedEntry24 (u η ζ : ℝ) : ℝ :=
  -((1:ℝ)/12)*u*η^2*ζ +((1:ℝ)/3)*u*η^2 +((29:ℝ)/24)*u*η*ζ -((5:ℝ)/6)*u*η -((7:ℝ)/12)*u*ζ +((1:ℝ)/3)*u +((1:ℝ)/3)*η^2*ζ -((5:ℝ)/6)*η^2 +((1:ℝ)/6)*η*ζ -((1:ℝ)/6)*η -((1:ℝ)/6)*ζ +((2:ℝ)/3)

private def gapReducedEntry25 (u η ζ : ℝ) : ℝ :=
  -((13:ℝ)/12)*u*η^2*ζ +((4:ℝ)/3)*u*η^2 -((7:ℝ)/24)*u*η*ζ +((2:ℝ)/3)*u*η +((5:ℝ)/12)*u*ζ -((2:ℝ)/3)*u +((1:ℝ)/3)*η^2*ζ -((5:ℝ)/6)*η^2 +((1:ℝ)/6)*η*ζ -((1:ℝ)/6)*η -((1:ℝ)/6)*ζ +((2:ℝ)/3)

private def gapReducedEntry26 (_u η ζ : ℝ) : ℝ :=
  -((1:ℝ)/2)*η^2*ζ +((1:ℝ)/4)*η^2 -((1:ℝ)/4)*η*ζ +((1:ℝ)/4)*η +((1:ℝ)/4)*ζ

private def gapReducedEntry27 (u η ζ : ℝ) : ℝ :=
  ((4:ℝ)/3)*u*η^2*ζ -((4:ℝ)/3)*u*η^2 +((2:ℝ)/3)*u*η*ζ -((2:ℝ)/3)*u*η -((2:ℝ)/3)*u*ζ +((2:ℝ)/3)*u +((1:ℝ)/6)*η^2*ζ -((5:ℝ)/12)*η^2 +((1:ℝ)/12)*η*ζ -((1:ℝ)/12)*η -((1:ℝ)/12)*ζ +((1:ℝ)/3)

private def gapReducedEntry28 (u η ζ : ℝ) : ℝ :=
  -((2:ℝ)/3)*u*η^2*ζ +((2:ℝ)/3)*u*η^2 -((1:ℝ)/3)*u*η*ζ +((1:ℝ)/3)*u*η +((1:ℝ)/3)*u*ζ -((1:ℝ)/3)*u +((1:ℝ)/6)*η^2*ζ -((5:ℝ)/12)*η^2 +((1:ℝ)/12)*η*ζ -((1:ℝ)/12)*η -((1:ℝ)/12)*ζ +((1:ℝ)/3)

private def gapReducedEntry29 (u η ζ : ℝ) : ℝ :=
  -((2:ℝ)/3)*u*η^2*ζ +((2:ℝ)/3)*u*η^2 -((1:ℝ)/3)*u*η*ζ +((1:ℝ)/3)*u*η +((1:ℝ)/3)*u*ζ -((1:ℝ)/3)*u +((1:ℝ)/6)*η^2*ζ -((5:ℝ)/12)*η^2 +((1:ℝ)/12)*η*ζ -((1:ℝ)/12)*η -((1:ℝ)/12)*ζ +((1:ℝ)/3)

private def gapReducedEntry30 (u η ζ : ℝ) : ℝ :=
  ((2:ℝ)/3)*u^2*η^2*ζ^2 -((2:ℝ)/3)*u^2*η^2*ζ -((2:ℝ)/3)*u^2*η*ζ^2 +((2:ℝ)/3)*u^2*η*ζ +((1:ℝ)/6)*u^2*ζ^2 -((1:ℝ)/6)*u^2*ζ -((5:ℝ)/3)*u*η^2*ζ^2 +((8:ℝ)/3)*u*η^2*ζ -u*η^2 +((5:ℝ)/3)*u*η*ζ^2 -((13:ℝ)/6)*u*η*ζ +((1:ℝ)/2)*u*η -((5:ℝ)/12)*u*ζ^2 +((5:ℝ)/12)*u*ζ

private def gapReducedEntry31 (u η ζ : ℝ) : ℝ :=
  ((1:ℝ)/3)*u^2*η^2*ζ^2 -((1:ℝ)/3)*u^2*η^2*ζ -((1:ℝ)/3)*u^2*η*ζ^2 +((1:ℝ)/3)*u^2*η*ζ +((1:ℝ)/12)*u^2*ζ^2 -((1:ℝ)/12)*u^2*ζ -((4:ℝ)/3)*u*η^2*ζ^2 +((11:ℝ)/6)*u*η^2*ζ -((1:ℝ)/2)*u*η^2 +((4:ℝ)/3)*u*η*ζ^2 -((19:ℝ)/12)*u*η*ζ +((1:ℝ)/4)*u*η -((1:ℝ)/3)*u*ζ^2 +((1:ℝ)/3)*u*ζ

private def gapReducedEntry32 (u η ζ : ℝ) : ℝ :=
  ((1:ℝ)/3)*u^2*η^2*ζ -((1:ℝ)/3)*u^2*η^2 -((1:ℝ)/3)*u^2*η*ζ +((1:ℝ)/3)*u^2*η +((1:ℝ)/12)*u^2*ζ -((1:ℝ)/12)*u^2 -((1:ℝ)/3)*u*η^2*ζ +((1:ℝ)/3)*u*η^2 +((1:ℝ)/3)*u*η*ζ -((1:ℝ)/3)*u*η -((1:ℝ)/12)*u*ζ +((1:ℝ)/12)*u

private def gapReducedEntry33 (u η ζ : ℝ) : ℝ :=
  u^2*η^2*ζ^2 -u^2*η^2*ζ -u^2*η*ζ^2 +u^2*η*ζ +((1:ℝ)/4)*u^2*ζ^2 -((1:ℝ)/4)*u^2*ζ +u*η^2*ζ^2 -((7:ℝ)/2)*u*η^2*ζ +((5:ℝ)/2)*u*η^2 -u*η*ζ^2 +((17:ℝ)/4)*u*η*ζ -((13:ℝ)/4)*u*η +((1:ℝ)/4)*u*ζ^2 -((5:ℝ)/4)*u*ζ +u

private def gapReducedEntry34 (u η ζ : ℝ) : ℝ :=
  -((5:ℝ)/3)*u^2*η^2*ζ^2 +((13:ℝ)/3)*u^2*η^2*ζ -((8:ℝ)/3)*u^2*η^2 +((5:ℝ)/3)*u^2*η*ζ^2 -((13:ℝ)/3)*u^2*η*ζ +((8:ℝ)/3)*u^2*η -((5:ℝ)/12)*u^2*ζ^2 +((13:ℝ)/12)*u^2*ζ -((2:ℝ)/3)*u^2 +((2:ℝ)/3)*u*η^2*ζ^2 -((7:ℝ)/3)*u*η^2*ζ +((5:ℝ)/3)*u*η^2 -((2:ℝ)/3)*u*η*ζ^2 +((17:ℝ)/6)*u*η*ζ -((13:ℝ)/6)*u*η +((1:ℝ)/6)*u*ζ^2 -((5:ℝ)/6)*u*ζ +((2:ℝ)/3)*u

private def gapReducedEntry35 (u η ζ : ℝ) : ℝ :=
  -((4:ℝ)/3)*u^2*η^2*ζ^2 +((8:ℝ)/3)*u^2*η^2*ζ -((4:ℝ)/3)*u^2*η^2 +((4:ℝ)/3)*u^2*η*ζ^2 -((8:ℝ)/3)*u^2*η*ζ +((4:ℝ)/3)*u^2*η -((1:ℝ)/3)*u^2*ζ^2 +((2:ℝ)/3)*u^2*ζ -((1:ℝ)/3)*u^2 +((1:ℝ)/3)*u*η^2*ζ^2 -((7:ℝ)/6)*u*η^2*ζ +((5:ℝ)/6)*u*η^2 -((1:ℝ)/3)*u*η*ζ^2 +((17:ℝ)/12)*u*η*ζ -((13:ℝ)/12)*u*η +((1:ℝ)/12)*u*ζ^2 -((5:ℝ)/12)*u*ζ +((1:ℝ)/3)*u

private def gapReducedEntry36 (u η ζ : ℝ) : ℝ :=
  -((1:ℝ)/4)*u*η^2*ζ -((3:ℝ)/8)*u*η*ζ +((1:ℝ)/4)*u*ζ +((3:ℝ)/2)*η^2*ζ -((1:ℝ)/4)*η^2 +((3:ℝ)/4)*η*ζ +((3:ℝ)/4)*η -((3:ℝ)/4)*ζ +(1:ℝ)

private def gapReducedEntry37 (u η ζ : ℝ) : ℝ :=
  -((9:ℝ)/4)*u*η^2*ζ +(2:ℝ)*u*η^2 +((5:ℝ)/8)*u*η*ζ -u*η +((1:ℝ)/4)*u*ζ -((1:ℝ)/2)*η^2*ζ +((7:ℝ)/4)*η^2 -((1:ℝ)/4)*η*ζ +((7:ℝ)/4)*η +((1:ℝ)/4)*ζ

private def gapReducedEntry38 (u η ζ : ℝ) : ℝ :=
  ((3:ℝ)/4)*u*η^2*ζ -u*η^2 -((7:ℝ)/8)*u*η*ζ +((1:ℝ)/2)*u*η +((1:ℝ)/4)*u*ζ -((1:ℝ)/2)*η^2*ζ +((7:ℝ)/4)*η^2 -((1:ℝ)/4)*η*ζ +((7:ℝ)/4)*η +((1:ℝ)/4)*ζ

private def gapReducedEntry39 (u η ζ : ℝ) : ℝ :=
  ((7:ℝ)/4)*u*η^2*ζ -(2:ℝ)*u*η^2 +((5:ℝ)/8)*u*η*ζ -u*η -((3:ℝ)/4)*u*ζ +u -((1:ℝ)/2)*η^2*ζ +((7:ℝ)/4)*η^2 -((1:ℝ)/4)*η*ζ +((7:ℝ)/4)*η +((1:ℝ)/4)*ζ

private def gapReducedEntry40 (u η ζ : ℝ) : ℝ :=
  ((2:ℝ)/3)*u^2*η^2*ζ^2 -((2:ℝ)/3)*u^2*η^2*ζ -((2:ℝ)/3)*u^2*η*ζ^2 +((2:ℝ)/3)*u^2*η*ζ +((1:ℝ)/6)*u^2*ζ^2 -((1:ℝ)/6)*u^2*ζ -((5:ℝ)/3)*u*η^2*ζ^2 +((10:ℝ)/3)*u*η^2*ζ -((5:ℝ)/3)*u*η^2 +((5:ℝ)/3)*u*η*ζ^2 -((23:ℝ)/6)*u*η*ζ +((13:ℝ)/6)*u*η -((5:ℝ)/12)*u*ζ^2 +((13:ℝ)/12)*u*ζ -((2:ℝ)/3)*u +((4:ℝ)/3)*η^2*ζ -((4:ℝ)/3)*η^2 +((2:ℝ)/3)*η*ζ -((2:ℝ)/3)*η -((2:ℝ)/3)*ζ +((2:ℝ)/3)

private def gapReducedEntry41 (u η ζ : ℝ) : ℝ :=
  -((1:ℝ)/3)*u^2*η^2*ζ^2 +((1:ℝ)/3)*u^2*η^2*ζ +((1:ℝ)/3)*u^2*η*ζ^2 -((1:ℝ)/3)*u^2*η*ζ -((1:ℝ)/12)*u^2*ζ^2 +((1:ℝ)/12)*u^2*ζ +((4:ℝ)/3)*u*η^2*ζ^2 -((13:ℝ)/6)*u*η^2*ζ +((5:ℝ)/6)*u*η^2 -((4:ℝ)/3)*u*η*ζ^2 +((29:ℝ)/12)*u*η*ζ -((13:ℝ)/12)*u*η +((1:ℝ)/3)*u*ζ^2 -((2:ℝ)/3)*u*ζ +((1:ℝ)/3)*u +((4:ℝ)/3)*η^2*ζ -((4:ℝ)/3)*η^2 +((2:ℝ)/3)*η*ζ -((2:ℝ)/3)*η -((2:ℝ)/3)*ζ +((2:ℝ)/3)

private def gapReducedEntry42 (u η ζ : ℝ) : ℝ :=
  -((1:ℝ)/3)*u^2*η^2*ζ^2 +((1:ℝ)/3)*u^2*η^2*ζ +((1:ℝ)/3)*u^2*η*ζ^2 -((1:ℝ)/3)*u^2*η*ζ -((1:ℝ)/12)*u^2*ζ^2 +((1:ℝ)/12)*u^2*ζ +((1:ℝ)/3)*u*η^2*ζ^2 -((5:ℝ)/3)*u*η^2*ζ +((4:ℝ)/3)*u*η^2 -((1:ℝ)/3)*u*η*ζ^2 -((1:ℝ)/3)*u*η*ζ +((2:ℝ)/3)*u*η +((1:ℝ)/12)*u*ζ^2 +((7:ℝ)/12)*u*ζ -((2:ℝ)/3)*u +((4:ℝ)/3)*η^2*ζ -((4:ℝ)/3)*η^2 +((2:ℝ)/3)*η*ζ -((2:ℝ)/3)*η -((2:ℝ)/3)*ζ +((2:ℝ)/3)

private def gapReducedEntry43 (u η ζ : ℝ) : ℝ :=
  -u^2*η^2*ζ^2 +u^2*η^2*ζ +u^2*η*ζ^2 -u^2*η*ζ -((1:ℝ)/4)*u^2*ζ^2 +((1:ℝ)/4)*u^2*ζ -u*η^2*ζ^2 +((5:ℝ)/2)*u*η^2*ζ -((3:ℝ)/2)*u*η^2 +u*η*ζ^2 -((7:ℝ)/4)*u*η*ζ +((3:ℝ)/4)*u*η -((1:ℝ)/4)*u*ζ^2 +((1:ℝ)/4)*u*ζ

private def gapReducedEntry44 (u η ζ : ℝ) : ℝ :=
  -((5:ℝ)/3)*u^2*η^2*ζ^2 +((13:ℝ)/3)*u^2*η^2*ζ -((8:ℝ)/3)*u^2*η^2 +((5:ℝ)/3)*u^2*η*ζ^2 -((13:ℝ)/3)*u^2*η*ζ +((8:ℝ)/3)*u^2*η -((5:ℝ)/12)*u^2*ζ^2 +((13:ℝ)/12)*u^2*ζ -((2:ℝ)/3)*u^2 +((2:ℝ)/3)*u*η^2*ζ^2 -((1:ℝ)/3)*u*η^2*ζ -((1:ℝ)/3)*u*η^2 -((2:ℝ)/3)*u*η*ζ^2 +((11:ℝ)/6)*u*η*ζ -((7:ℝ)/6)*u*η +((1:ℝ)/6)*u*ζ^2 -((5:ℝ)/6)*u*ζ +((2:ℝ)/3)*u

private def gapReducedEntry45 (u η ζ : ℝ) : ℝ :=
  ((4:ℝ)/3)*u^2*η^2*ζ^2 -((8:ℝ)/3)*u^2*η^2*ζ +((4:ℝ)/3)*u^2*η^2 -((4:ℝ)/3)*u^2*η*ζ^2 +((8:ℝ)/3)*u^2*η*ζ -((4:ℝ)/3)*u^2*η +((1:ℝ)/3)*u^2*ζ^2 -((2:ℝ)/3)*u^2*ζ +((1:ℝ)/3)*u^2 -((1:ℝ)/3)*u*η^2*ζ^2 +((13:ℝ)/6)*u*η^2*ζ -((11:ℝ)/6)*u*η^2 +((1:ℝ)/3)*u*η*ζ^2 +((1:ℝ)/12)*u*η*ζ -((5:ℝ)/12)*u*η -((1:ℝ)/12)*u*ζ^2 -((7:ℝ)/12)*u*ζ +((2:ℝ)/3)*u

private def gapReducedEntry46 (u η ζ : ℝ) : ℝ :=
  -((2:ℝ)/3)*u^2*η^2*ζ^2 +((2:ℝ)/3)*u^2*η^2*ζ +((2:ℝ)/3)*u^2*η*ζ^2 -((2:ℝ)/3)*u^2*η*ζ -((1:ℝ)/6)*u^2*ζ^2 +((1:ℝ)/6)*u^2*ζ +((5:ℝ)/3)*u*η^2*ζ^2 -((4:ℝ)/3)*u*η^2*ζ -((1:ℝ)/3)*u*η^2 -((5:ℝ)/3)*u*η*ζ^2 +((17:ℝ)/6)*u*η*ζ -((7:ℝ)/6)*u*η +((5:ℝ)/12)*u*ζ^2 -((13:ℝ)/12)*u*ζ +((2:ℝ)/3)*u +((2:ℝ)/3)*η^2*ζ -((2:ℝ)/3)*η^2 +((1:ℝ)/3)*η*ζ -((1:ℝ)/3)*η -((1:ℝ)/3)*ζ +((1:ℝ)/3)

private def gapReducedEntry47 (u η ζ : ℝ) : ℝ :=
  ((1:ℝ)/3)*u^2*η^2*ζ^2 -((1:ℝ)/3)*u^2*η^2*ζ -((1:ℝ)/3)*u^2*η*ζ^2 +((1:ℝ)/3)*u^2*η*ζ +((1:ℝ)/12)*u^2*ζ^2 -((1:ℝ)/12)*u^2*ζ -((4:ℝ)/3)*u*η^2*ζ^2 +((7:ℝ)/6)*u*η^2*ζ +((1:ℝ)/6)*u*η^2 +((4:ℝ)/3)*u*η*ζ^2 -((23:ℝ)/12)*u*η*ζ +((7:ℝ)/12)*u*η -((1:ℝ)/3)*u*ζ^2 +((2:ℝ)/3)*u*ζ -((1:ℝ)/3)*u +((2:ℝ)/3)*η^2*ζ -((2:ℝ)/3)*η^2 +((1:ℝ)/3)*η*ζ -((1:ℝ)/3)*η -((1:ℝ)/3)*ζ +((1:ℝ)/3)

private def gapReducedEntry48 (u η ζ : ℝ) : ℝ :=
  ((1:ℝ)/3)*u^2*η^2*ζ^2 -((1:ℝ)/3)*u^2*η^2*ζ -((1:ℝ)/3)*u^2*η*ζ^2 +((1:ℝ)/3)*u^2*η*ζ +((1:ℝ)/12)*u^2*ζ^2 -((1:ℝ)/12)*u^2*ζ -((1:ℝ)/3)*u*η^2*ζ^2 -((1:ℝ)/3)*u*η^2*ζ +((2:ℝ)/3)*u*η^2 +((1:ℝ)/3)*u*η*ζ^2 -((2:ℝ)/3)*u*η*ζ +((1:ℝ)/3)*u*η -((1:ℝ)/12)*u*ζ^2 +((5:ℝ)/12)*u*ζ -((1:ℝ)/3)*u +((2:ℝ)/3)*η^2*ζ -((2:ℝ)/3)*η^2 +((1:ℝ)/3)*η*ζ -((1:ℝ)/3)*η -((1:ℝ)/3)*ζ +((1:ℝ)/3)

private def gapReducedEntry49 (u η ζ : ℝ) : ℝ :=
  -u^2*η^2*ζ^2 +u^2*η^2*ζ +u^2*η*ζ^2 -u^2*η*ζ -((1:ℝ)/4)*u^2*ζ^2 +((1:ℝ)/4)*u^2*ζ -u*η^2*ζ^2 +((11:ℝ)/2)*u*η^2*ζ -((9:ℝ)/2)*u*η^2 +u*η*ζ^2 -((13:ℝ)/4)*u*η*ζ +((9:ℝ)/4)*u*η -((1:ℝ)/4)*u*ζ^2 +((1:ℝ)/4)*u*ζ

private def gapReducedEntry50 (u η ζ : ℝ) : ℝ :=
  ((5:ℝ)/3)*u^2*η^2*ζ^2 -((13:ℝ)/3)*u^2*η^2*ζ +((8:ℝ)/3)*u^2*η^2 -((5:ℝ)/3)*u^2*η*ζ^2 +((13:ℝ)/3)*u^2*η*ζ -((8:ℝ)/3)*u^2*η +((5:ℝ)/12)*u^2*ζ^2 -((13:ℝ)/12)*u^2*ζ +((2:ℝ)/3)*u^2 -((2:ℝ)/3)*u*η^2*ζ^2 +((13:ℝ)/3)*u*η^2*ζ -((11:ℝ)/3)*u*η^2 +((2:ℝ)/3)*u*η*ζ^2 -((11:ℝ)/6)*u*η*ζ +((7:ℝ)/6)*u*η -((1:ℝ)/6)*u*ζ^2 -((1:ℝ)/6)*u*ζ +((1:ℝ)/3)*u

private def gapReducedEntry51 (u η ζ : ℝ) : ℝ :=
  -((4:ℝ)/3)*u^2*η^2*ζ^2 +((8:ℝ)/3)*u^2*η^2*ζ -((4:ℝ)/3)*u^2*η^2 +((4:ℝ)/3)*u^2*η*ζ^2 -((8:ℝ)/3)*u^2*η*ζ +((4:ℝ)/3)*u^2*η -((1:ℝ)/3)*u^2*ζ^2 +((2:ℝ)/3)*u^2*ζ -((1:ℝ)/3)*u^2 +((1:ℝ)/3)*u*η^2*ζ^2 -((7:ℝ)/6)*u*η^2*ζ +((5:ℝ)/6)*u*η^2 -((1:ℝ)/3)*u*η*ζ^2 +((17:ℝ)/12)*u*η*ζ -((13:ℝ)/12)*u*η +((1:ℝ)/12)*u*ζ^2 -((5:ℝ)/12)*u*ζ +((1:ℝ)/3)*u

private def gapReducedEntry52 (u η ζ : ℝ) : ℝ :=
  (4:ℝ)*u*η^2*ζ^2 -(8:ℝ)*u*η^2*ζ +(4:ℝ)*u*η^2 -(4:ℝ)*u*η*ζ^2 +(8:ℝ)*u*η*ζ -(4:ℝ)*u*η +u*ζ^2 -(2:ℝ)*u*ζ +u

private def gapReducedEntry53 (u η ζ : ℝ) : ℝ :=
  -((8:ℝ)/3)*u^2*η^2*ζ^2 +((16:ℝ)/3)*u^2*η^2*ζ -((8:ℝ)/3)*u^2*η^2 +((8:ℝ)/3)*u^2*η*ζ^2 -((16:ℝ)/3)*u^2*η*ζ +((8:ℝ)/3)*u^2*η -((2:ℝ)/3)*u^2*ζ^2 +((4:ℝ)/3)*u^2*ζ -((2:ℝ)/3)*u^2 +((8:ℝ)/3)*u*η^2*ζ^2 -((16:ℝ)/3)*u*η^2*ζ +((8:ℝ)/3)*u*η^2 -((8:ℝ)/3)*u*η*ζ^2 +((16:ℝ)/3)*u*η*ζ -((8:ℝ)/3)*u*η +((2:ℝ)/3)*u*ζ^2 -((4:ℝ)/3)*u*ζ +((2:ℝ)/3)*u

private def gapReducedEntry54 (u η ζ : ℝ) : ℝ :=
  -((4:ℝ)/3)*u^2*η^2*ζ^2 +((8:ℝ)/3)*u^2*η^2*ζ -((4:ℝ)/3)*u^2*η^2 +((4:ℝ)/3)*u^2*η*ζ^2 -((8:ℝ)/3)*u^2*η*ζ +((4:ℝ)/3)*u^2*η -((1:ℝ)/3)*u^2*ζ^2 +((2:ℝ)/3)*u^2*ζ -((1:ℝ)/3)*u^2 +((4:ℝ)/3)*u*η^2*ζ^2 -((8:ℝ)/3)*u*η^2*ζ +((4:ℝ)/3)*u*η^2 -((4:ℝ)/3)*u*η*ζ^2 +((8:ℝ)/3)*u*η*ζ -((4:ℝ)/3)*u*η +((1:ℝ)/3)*u*ζ^2 -((2:ℝ)/3)*u*ζ +((1:ℝ)/3)*u

private def gapReducedEntry55 (u η ζ : ℝ) : ℝ :=
  (4:ℝ)*u^2*η^2*ζ^2 -(8:ℝ)*u^2*η^2*ζ +(4:ℝ)*u^2*η^2 -(4:ℝ)*u^2*η*ζ^2 +(8:ℝ)*u^2*η*ζ -(4:ℝ)*u^2*η +u^2*ζ^2 -(2:ℝ)*u^2*ζ +u^2

def gapReduced (u η ζ : ℝ) : Fin 56 → ℝ :=
  ![gapReducedEntry0 u η ζ, gapReducedEntry1 u η ζ, gapReducedEntry2 u η ζ,
    gapReducedEntry3 u η ζ, gapReducedEntry4 u η ζ, gapReducedEntry5 u η ζ,
    gapReducedEntry6 u η ζ, gapReducedEntry7 u η ζ, gapReducedEntry8 u η ζ,
    gapReducedEntry9 u η ζ, gapReducedEntry10 u η ζ, gapReducedEntry11 u η ζ,
    gapReducedEntry12 u η ζ, gapReducedEntry13 u η ζ, gapReducedEntry14 u η ζ,
    gapReducedEntry15 u η ζ, gapReducedEntry16 u η ζ, gapReducedEntry17 u η ζ,
    gapReducedEntry18 u η ζ, gapReducedEntry19 u η ζ, gapReducedEntry20 u η ζ,
    gapReducedEntry21 u η ζ, gapReducedEntry22 u η ζ, gapReducedEntry23 u η ζ,
    gapReducedEntry24 u η ζ, gapReducedEntry25 u η ζ, gapReducedEntry26 u η ζ,
    gapReducedEntry27 u η ζ, gapReducedEntry28 u η ζ, gapReducedEntry29 u η ζ,
    gapReducedEntry30 u η ζ, gapReducedEntry31 u η ζ, gapReducedEntry32 u η ζ,
    gapReducedEntry33 u η ζ, gapReducedEntry34 u η ζ, gapReducedEntry35 u η ζ,
    gapReducedEntry36 u η ζ, gapReducedEntry37 u η ζ, gapReducedEntry38 u η ζ,
    gapReducedEntry39 u η ζ, gapReducedEntry40 u η ζ, gapReducedEntry41 u η ζ,
    gapReducedEntry42 u η ζ, gapReducedEntry43 u η ζ, gapReducedEntry44 u η ζ,
    gapReducedEntry45 u η ζ, gapReducedEntry46 u η ζ, gapReducedEntry47 u η ζ,
    gapReducedEntry48 u η ζ, gapReducedEntry49 u η ζ, gapReducedEntry50 u η ζ,
    gapReducedEntry51 u η ζ, gapReducedEntry52 u η ζ, gapReducedEntry53 u η ζ,
    gapReducedEntry54 u η ζ, gapReducedEntry55 u η ζ]

private def etaReducedEntry0 (_u η : ℝ) : ℝ :=
  η +(1:ℝ)

private def etaReducedEntry1 (_u η : ℝ) : ℝ :=
  ((1:ℝ)/2)*η +((1:ℝ)/2)

private def etaReducedEntry2 (u η : ℝ) : ℝ :=
  -((1:ℝ)/4)*u*η +((1:ℝ)/8)*u

private def etaReducedEntry3 (u η : ℝ) : ℝ :=
  -(2:ℝ)*u*η +u

private def etaReducedEntry4 (u η : ℝ) : ℝ :=
  -u*η +((1:ℝ)/2)*u

private def etaReducedEntry5 (u η : ℝ) : ℝ :=
  -((1:ℝ)/4)*u*η +((1:ℝ)/8)*u

private def etaReducedEntry6 (_u η : ℝ) : ℝ :=
  -η^2 +(1:ℝ)

private def etaReducedEntry7 (_u η : ℝ) : ℝ :=
  ((1:ℝ)/2)*η +((1:ℝ)/2)

private def etaReducedEntry8 (u η : ℝ) : ℝ :=
  -((8:ℝ)/3)*u*η^2 +((8:ℝ)/3)*u*η -((2:ℝ)/3)*u -((11:ℝ)/6)*η^2 -((7:ℝ)/6)*η +((2:ℝ)/3)

private def etaReducedEntry9 (u η : ℝ) : ℝ :=
  ((4:ℝ)/3)*u*η^2 -((4:ℝ)/3)*u*η +((1:ℝ)/3)*u -((11:ℝ)/6)*η^2 -((7:ℝ)/6)*η +((2:ℝ)/3)

private def etaReducedEntry10 (u η : ℝ) : ℝ :=
  ((4:ℝ)/3)*u*η^2 +((2:ℝ)/3)*u*η -((2:ℝ)/3)*u -((11:ℝ)/6)*η^2 -((7:ℝ)/6)*η +((2:ℝ)/3)

private def etaReducedEntry11 (_u η : ℝ) : ℝ :=
  ((1:ℝ)/4)*η +((1:ℝ)/4)

private def etaReducedEntry12 (u η : ℝ) : ℝ :=
  ((2:ℝ)/3)*u*η^2 -((5:ℝ)/3)*u*η +((2:ℝ)/3)*u -((11:ℝ)/12)*η^2 -((7:ℝ)/12)*η +((1:ℝ)/3)

private def etaReducedEntry13 (u η : ℝ) : ℝ :=
  -((1:ℝ)/3)*u*η^2 +((5:ℝ)/6)*u*η -((1:ℝ)/3)*u -((11:ℝ)/12)*η^2 -((7:ℝ)/12)*η +((1:ℝ)/3)

private def etaReducedEntry14 (u η : ℝ) : ℝ :=
  ((2:ℝ)/3)*u*η^2 +((1:ℝ)/3)*u*η -((1:ℝ)/3)*u -((11:ℝ)/12)*η^2 -((7:ℝ)/12)*η +((1:ℝ)/3)

private def etaReducedEntry15 (u η : ℝ) : ℝ :=
  -u*η +((1:ℝ)/2)*u

private def etaReducedEntry16 (u η : ℝ) : ℝ :=
  -((1:ℝ)/2)*u*η +((1:ℝ)/4)*u

private def etaReducedEntry17 (u η : ℝ) : ℝ :=
  -((1:ℝ)/3)*u^2*η^2 +((1:ℝ)/3)*u^2*η -((1:ℝ)/12)*u^2 +((1:ℝ)/3)*u*η^2 -((1:ℝ)/3)*u*η +((1:ℝ)/12)*u

private def etaReducedEntry18 (u η : ℝ) : ℝ :=
  ((11:ℝ)/2)*u*η^2 -((19:ℝ)/4)*u*η +u

private def etaReducedEntry19 (u η : ℝ) : ℝ :=
  -((8:ℝ)/3)*u^2*η^2 +((8:ℝ)/3)*u^2*η -((2:ℝ)/3)*u^2 +((11:ℝ)/3)*u*η^2 -((19:ℝ)/6)*u*η +((2:ℝ)/3)*u

private def etaReducedEntry20 (u η : ℝ) : ℝ :=
  -((4:ℝ)/3)*u^2*η^2 +((4:ℝ)/3)*u^2*η -((1:ℝ)/3)*u^2 +((11:ℝ)/6)*u*η^2 -((19:ℝ)/12)*u*η +((1:ℝ)/3)*u

private def etaReducedEntry21 (_u η : ℝ) : ℝ :=
  ((1:ℝ)/2)*η^2 +((3:ℝ)/2)*η +(1:ℝ)

private def etaReducedEntry22 (_u η : ℝ) : ℝ :=
  ((1:ℝ)/2)*η +((1:ℝ)/2)

private def etaReducedEntry23 (u η : ℝ) : ℝ :=
  -((2:ℝ)/3)*u*η^2 +((5:ℝ)/3)*u*η -((2:ℝ)/3)*u -((5:ℝ)/6)*η^2 -((1:ℝ)/6)*η +((2:ℝ)/3)

private def etaReducedEntry24 (u η : ℝ) : ℝ :=
  ((1:ℝ)/3)*u*η^2 -((5:ℝ)/6)*u*η +((1:ℝ)/3)*u -((5:ℝ)/6)*η^2 -((1:ℝ)/6)*η +((2:ℝ)/3)

private def etaReducedEntry25 (u η : ℝ) : ℝ :=
  ((4:ℝ)/3)*u*η^2 +((2:ℝ)/3)*u*η -((2:ℝ)/3)*u -((5:ℝ)/6)*η^2 -((1:ℝ)/6)*η +((2:ℝ)/3)

private def etaReducedEntry26 (_u η : ℝ) : ℝ :=
  ((1:ℝ)/4)*η +((1:ℝ)/4)

private def etaReducedEntry27 (u η : ℝ) : ℝ :=
  -((4:ℝ)/3)*u*η^2 -((2:ℝ)/3)*u*η +((2:ℝ)/3)*u -((5:ℝ)/12)*η^2 -((1:ℝ)/12)*η +((1:ℝ)/3)

private def etaReducedEntry28 (u η : ℝ) : ℝ :=
  ((2:ℝ)/3)*u*η^2 +((1:ℝ)/3)*u*η -((1:ℝ)/3)*u -((5:ℝ)/12)*η^2 -((1:ℝ)/12)*η +((1:ℝ)/3)

private def etaReducedEntry29 (u η : ℝ) : ℝ :=
  ((2:ℝ)/3)*u*η^2 +((1:ℝ)/3)*u*η -((1:ℝ)/3)*u -((5:ℝ)/12)*η^2 -((1:ℝ)/12)*η +((1:ℝ)/3)

private def etaReducedEntry30 (u η : ℝ) : ℝ :=
  -u*η +((1:ℝ)/2)*u

private def etaReducedEntry31 (u η : ℝ) : ℝ :=
  -((1:ℝ)/2)*u*η +((1:ℝ)/4)*u

private def etaReducedEntry32 (u η : ℝ) : ℝ :=
  -((1:ℝ)/3)*u^2*η^2 +((1:ℝ)/3)*u^2*η -((1:ℝ)/12)*u^2 +((1:ℝ)/3)*u*η^2 -((1:ℝ)/3)*u*η +((1:ℝ)/12)*u

private def etaReducedEntry33 (u η : ℝ) : ℝ :=
  ((5:ℝ)/2)*u*η^2 -((13:ℝ)/4)*u*η +u

private def etaReducedEntry34 (u η : ℝ) : ℝ :=
  -((8:ℝ)/3)*u^2*η^2 +((8:ℝ)/3)*u^2*η -((2:ℝ)/3)*u^2 +((5:ℝ)/3)*u*η^2 -((13:ℝ)/6)*u*η +((2:ℝ)/3)*u

private def etaReducedEntry35 (u η : ℝ) : ℝ :=
  -((4:ℝ)/3)*u^2*η^2 +((4:ℝ)/3)*u^2*η -((1:ℝ)/3)*u^2 +((5:ℝ)/6)*u*η^2 -((13:ℝ)/12)*u*η +((1:ℝ)/3)*u

private def etaReducedEntry36 (_u η : ℝ) : ℝ :=
  -((1:ℝ)/4)*η^2 +((3:ℝ)/4)*η +(1:ℝ)

private def etaReducedEntry37 (u η : ℝ) : ℝ :=
  (2:ℝ)*u*η -u +((7:ℝ)/4)*η +((7:ℝ)/4)

private def etaReducedEntry38 (u η : ℝ) : ℝ :=
  -u*η +((1:ℝ)/2)*u +((7:ℝ)/4)*η +((7:ℝ)/4)

private def etaReducedEntry39 (u η : ℝ) : ℝ :=
  -(2:ℝ)*u*η^2 -u*η +u +((7:ℝ)/4)*η^2 +((7:ℝ)/4)*η

private def etaReducedEntry40 (u η : ℝ) : ℝ :=
  -((5:ℝ)/3)*u*η^2 +((13:ℝ)/6)*u*η -((2:ℝ)/3)*u -((4:ℝ)/3)*η^2 -((2:ℝ)/3)*η +((2:ℝ)/3)

private def etaReducedEntry41 (u η : ℝ) : ℝ :=
  ((5:ℝ)/6)*u*η^2 -((13:ℝ)/12)*u*η +((1:ℝ)/3)*u -((4:ℝ)/3)*η^2 -((2:ℝ)/3)*η +((2:ℝ)/3)

private def etaReducedEntry42 (u η : ℝ) : ℝ :=
  ((4:ℝ)/3)*u*η^2 +((2:ℝ)/3)*u*η -((2:ℝ)/3)*u -((4:ℝ)/3)*η^2 -((2:ℝ)/3)*η +((2:ℝ)/3)

private def etaReducedEntry43 (u η : ℝ) : ℝ :=
  -((3:ℝ)/2)*u*η +((3:ℝ)/4)*u

private def etaReducedEntry44 (u η : ℝ) : ℝ :=
  -((8:ℝ)/3)*u^2*η^2 +((8:ℝ)/3)*u^2*η -((2:ℝ)/3)*u^2 -((1:ℝ)/3)*u*η^2 -((7:ℝ)/6)*u*η +((2:ℝ)/3)*u

private def etaReducedEntry45 (u η : ℝ) : ℝ :=
  ((4:ℝ)/3)*u^2*η^2 -((4:ℝ)/3)*u^2*η +((1:ℝ)/3)*u^2 -((11:ℝ)/6)*u*η^2 -((5:ℝ)/12)*u*η +((2:ℝ)/3)*u

private def etaReducedEntry46 (u η : ℝ) : ℝ :=
  -((1:ℝ)/3)*u*η^2 -((7:ℝ)/6)*u*η +((2:ℝ)/3)*u -((2:ℝ)/3)*η^2 -((1:ℝ)/3)*η +((1:ℝ)/3)

private def etaReducedEntry47 (u η : ℝ) : ℝ :=
  ((1:ℝ)/6)*u*η^2 +((7:ℝ)/12)*u*η -((1:ℝ)/3)*u -((2:ℝ)/3)*η^2 -((1:ℝ)/3)*η +((1:ℝ)/3)

private def etaReducedEntry48 (u η : ℝ) : ℝ :=
  ((2:ℝ)/3)*u*η^2 +((1:ℝ)/3)*u*η -((1:ℝ)/3)*u -((2:ℝ)/3)*η^2 -((1:ℝ)/3)*η +((1:ℝ)/3)

private def etaReducedEntry49 (u η : ℝ) : ℝ :=
  -((9:ℝ)/2)*u*η +((9:ℝ)/4)*u

private def etaReducedEntry50 (u η : ℝ) : ℝ :=
  ((8:ℝ)/3)*u^2*η^2 -((8:ℝ)/3)*u^2*η +((2:ℝ)/3)*u^2 -((11:ℝ)/3)*u*η^2 +((7:ℝ)/6)*u*η +((1:ℝ)/3)*u

private def etaReducedEntry51 (u η : ℝ) : ℝ :=
  -((4:ℝ)/3)*u^2*η^2 +((4:ℝ)/3)*u^2*η -((1:ℝ)/3)*u^2 +((5:ℝ)/6)*u*η^2 -((13:ℝ)/12)*u*η +((1:ℝ)/3)*u

private def etaReducedEntry52 (u η : ℝ) : ℝ :=
  (4:ℝ)*u*η^2 -(4:ℝ)*u*η +u

private def etaReducedEntry53 (u η : ℝ) : ℝ :=
  -((8:ℝ)/3)*u^2*η^2 +((8:ℝ)/3)*u^2*η -((2:ℝ)/3)*u^2 +((8:ℝ)/3)*u*η^2 -((8:ℝ)/3)*u*η +((2:ℝ)/3)*u

private def etaReducedEntry54 (u η : ℝ) : ℝ :=
  -((4:ℝ)/3)*u^2*η^2 +((4:ℝ)/3)*u^2*η -((1:ℝ)/3)*u^2 +((4:ℝ)/3)*u*η^2 -((4:ℝ)/3)*u*η +((1:ℝ)/3)*u

private def etaReducedEntry55 (u η : ℝ) : ℝ :=
  (4:ℝ)*u^2*η^2 -(4:ℝ)*u^2*η +u^2

def etaReduced (u η : ℝ) : Fin 56 → ℝ :=
  ![etaReducedEntry0 u η, etaReducedEntry1 u η, etaReducedEntry2 u η,
    etaReducedEntry3 u η, etaReducedEntry4 u η, etaReducedEntry5 u η,
    etaReducedEntry6 u η, etaReducedEntry7 u η, etaReducedEntry8 u η,
    etaReducedEntry9 u η, etaReducedEntry10 u η, etaReducedEntry11 u η,
    etaReducedEntry12 u η, etaReducedEntry13 u η, etaReducedEntry14 u η,
    etaReducedEntry15 u η, etaReducedEntry16 u η, etaReducedEntry17 u η,
    etaReducedEntry18 u η, etaReducedEntry19 u η, etaReducedEntry20 u η,
    etaReducedEntry21 u η, etaReducedEntry22 u η, etaReducedEntry23 u η,
    etaReducedEntry24 u η, etaReducedEntry25 u η, etaReducedEntry26 u η,
    etaReducedEntry27 u η, etaReducedEntry28 u η, etaReducedEntry29 u η,
    etaReducedEntry30 u η, etaReducedEntry31 u η, etaReducedEntry32 u η,
    etaReducedEntry33 u η, etaReducedEntry34 u η, etaReducedEntry35 u η,
    etaReducedEntry36 u η, etaReducedEntry37 u η, etaReducedEntry38 u η,
    etaReducedEntry39 u η, etaReducedEntry40 u η, etaReducedEntry41 u η,
    etaReducedEntry42 u η, etaReducedEntry43 u η, etaReducedEntry44 u η,
    etaReducedEntry45 u η, etaReducedEntry46 u η, etaReducedEntry47 u η,
    etaReducedEntry48 u η, etaReducedEntry49 u η, etaReducedEntry50 u η,
    etaReducedEntry51 u η, etaReducedEntry52 u η, etaReducedEntry53 u η,
    etaReducedEntry54 u η, etaReducedEntry55 u η]

/- Each row is checked against the literal table by definitional equality.
The entries are kept separate so that polynomial normalization never
traverses unrelated rows. -/
local macro "reduceReceiverPoint" : tactic =>
  `(tactic| simp only [orient, det, receiverChild, receiverCentroid_formula, receiverUnshrunk,
      outer_coord0, outer_coord1, outer_coord2, outer_coord3,
      parent_coord0, parent_coord1, parent_coord2, parent_coord3, s,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, point_smul_fst, point_smul_snd])

private theorem triple_factorEntry0 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 1) (receiverOuter η 2) =
      ζ^(0:ℕ) * gapReducedEntry0 u η ζ := by
  unfold gapReducedEntry0
  reduceReceiverPoint
  ring

private theorem triple_factorEntry1 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 1) (receiverOuter η 3) =
      ζ^(0:ℕ) * gapReducedEntry1 u η ζ := by
  unfold gapReducedEntry1
  reduceReceiverPoint
  ring

private theorem triple_factorEntry2 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 1) (receiverChild u η ζ 0) =
      ζ^(1:ℕ) * gapReducedEntry2 u η ζ := by
  unfold gapReducedEntry2
  reduceReceiverPoint
  ring

private theorem triple_factorEntry3 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 1) (receiverChild u η ζ 1) =
      ζ^(0:ℕ) * gapReducedEntry3 u η ζ := by
  unfold gapReducedEntry3
  reduceReceiverPoint
  ring

private theorem triple_factorEntry4 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 1) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry4 u η ζ := by
  unfold gapReducedEntry4
  reduceReceiverPoint
  ring

private theorem triple_factorEntry5 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 1) (receiverChild u η ζ 3) =
      ζ^(1:ℕ) * gapReducedEntry5 u η ζ := by
  unfold gapReducedEntry5
  reduceReceiverPoint
  ring

private theorem triple_factorEntry6 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 2) (receiverOuter η 3) =
      ζ^(0:ℕ) * gapReducedEntry6 u η ζ := by
  unfold gapReducedEntry6
  reduceReceiverPoint
  ring

private theorem triple_factorEntry7 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 2) (receiverChild u η ζ 0) =
      ζ^(0:ℕ) * gapReducedEntry7 u η ζ := by
  unfold gapReducedEntry7
  reduceReceiverPoint
  ring

private theorem triple_factorEntry8 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 2) (receiverChild u η ζ 1) =
      ζ^(0:ℕ) * gapReducedEntry8 u η ζ := by
  unfold gapReducedEntry8
  reduceReceiverPoint
  ring

private theorem triple_factorEntry9 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 2) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry9 u η ζ := by
  unfold gapReducedEntry9
  reduceReceiverPoint
  ring

private theorem triple_factorEntry10 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 2) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry10 u η ζ := by
  unfold gapReducedEntry10
  reduceReceiverPoint
  ring

private theorem triple_factorEntry11 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 3) (receiverChild u η ζ 0) =
      ζ^(0:ℕ) * gapReducedEntry11 u η ζ := by
  unfold gapReducedEntry11
  reduceReceiverPoint
  ring

private theorem triple_factorEntry12 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 3) (receiverChild u η ζ 1) =
      ζ^(0:ℕ) * gapReducedEntry12 u η ζ := by
  unfold gapReducedEntry12
  reduceReceiverPoint
  ring

private theorem triple_factorEntry13 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 3) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry13 u η ζ := by
  unfold gapReducedEntry13
  reduceReceiverPoint
  ring

private theorem triple_factorEntry14 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 0) (receiverOuter η 3) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry14 u η ζ := by
  unfold gapReducedEntry14
  reduceReceiverPoint
  ring

private theorem triple_factorEntry15 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverChild u η ζ 0) (receiverChild u η ζ 1) =
      ζ^(0:ℕ) * gapReducedEntry15 u η ζ := by
  unfold gapReducedEntry15
  reduceReceiverPoint
  ring

private theorem triple_factorEntry16 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 0) (receiverChild u η ζ 0) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry16 u η ζ := by
  unfold gapReducedEntry16
  reduceReceiverPoint
  ring

private theorem triple_factorEntry17 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverChild u η ζ 0) (receiverChild u η ζ 3) =
      ζ^(1:ℕ) * gapReducedEntry17 u η ζ := by
  unfold gapReducedEntry17
  reduceReceiverPoint
  ring

private theorem triple_factorEntry18 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverChild u η ζ 1) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry18 u η ζ := by
  unfold gapReducedEntry18
  reduceReceiverPoint
  ring

private theorem triple_factorEntry19 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 0) (receiverChild u η ζ 1) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry19 u η ζ := by
  unfold gapReducedEntry19
  reduceReceiverPoint
  ring

private theorem triple_factorEntry20 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 0) (receiverChild u η ζ 2) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry20 u η ζ := by
  unfold gapReducedEntry20
  reduceReceiverPoint
  ring

private theorem triple_factorEntry21 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 1) (receiverOuter η 2) (receiverOuter η 3) =
      ζ^(0:ℕ) * gapReducedEntry21 u η ζ := by
  unfold gapReducedEntry21
  reduceReceiverPoint
  ring

private theorem triple_factorEntry22 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 1) (receiverOuter η 2) (receiverChild u η ζ 0) =
      ζ^(0:ℕ) * gapReducedEntry22 u η ζ := by
  unfold gapReducedEntry22
  reduceReceiverPoint
  ring

private theorem triple_factorEntry23 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 1) (receiverOuter η 2) (receiverChild u η ζ 1) =
      ζ^(0:ℕ) * gapReducedEntry23 u η ζ := by
  unfold gapReducedEntry23
  reduceReceiverPoint
  ring

private theorem triple_factorEntry24 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 1) (receiverOuter η 2) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry24 u η ζ := by
  unfold gapReducedEntry24
  reduceReceiverPoint
  ring

private theorem triple_factorEntry25 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 1) (receiverOuter η 2) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry25 u η ζ := by
  unfold gapReducedEntry25
  reduceReceiverPoint
  ring

private theorem triple_factorEntry26 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 1) (receiverOuter η 3) (receiverChild u η ζ 0) =
      ζ^(0:ℕ) * gapReducedEntry26 u η ζ := by
  unfold gapReducedEntry26
  reduceReceiverPoint
  ring

private theorem triple_factorEntry27 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 1) (receiverOuter η 3) (receiverChild u η ζ 1) =
      ζ^(0:ℕ) * gapReducedEntry27 u η ζ := by
  unfold gapReducedEntry27
  reduceReceiverPoint
  ring

private theorem triple_factorEntry28 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 1) (receiverOuter η 3) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry28 u η ζ := by
  unfold gapReducedEntry28
  reduceReceiverPoint
  ring

private theorem triple_factorEntry29 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 1) (receiverOuter η 3) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry29 u η ζ := by
  unfold gapReducedEntry29
  reduceReceiverPoint
  ring

private theorem triple_factorEntry30 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 1) (receiverChild u η ζ 0) (receiverChild u η ζ 1) =
      ζ^(0:ℕ) * gapReducedEntry30 u η ζ := by
  unfold gapReducedEntry30
  reduceReceiverPoint
  ring

private theorem triple_factorEntry31 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 1) (receiverChild u η ζ 0) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry31 u η ζ := by
  unfold gapReducedEntry31
  reduceReceiverPoint
  ring

private theorem triple_factorEntry32 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 1) (receiverChild u η ζ 0) (receiverChild u η ζ 3) =
      ζ^(1:ℕ) * gapReducedEntry32 u η ζ := by
  unfold gapReducedEntry32
  reduceReceiverPoint
  ring

private theorem triple_factorEntry33 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 1) (receiverChild u η ζ 1) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry33 u η ζ := by
  unfold gapReducedEntry33
  reduceReceiverPoint
  ring

private theorem triple_factorEntry34 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 1) (receiverChild u η ζ 1) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry34 u η ζ := by
  unfold gapReducedEntry34
  reduceReceiverPoint
  ring

private theorem triple_factorEntry35 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 1) (receiverChild u η ζ 2) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry35 u η ζ := by
  unfold gapReducedEntry35
  reduceReceiverPoint
  ring

private theorem triple_factorEntry36 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 2) (receiverOuter η 3) (receiverChild u η ζ 0) =
      ζ^(0:ℕ) * gapReducedEntry36 u η ζ := by
  unfold gapReducedEntry36
  reduceReceiverPoint
  ring

private theorem triple_factorEntry37 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 2) (receiverOuter η 3) (receiverChild u η ζ 1) =
      ζ^(0:ℕ) * gapReducedEntry37 u η ζ := by
  unfold gapReducedEntry37
  reduceReceiverPoint
  ring

private theorem triple_factorEntry38 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 2) (receiverOuter η 3) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry38 u η ζ := by
  unfold gapReducedEntry38
  reduceReceiverPoint
  ring

private theorem triple_factorEntry39 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 2) (receiverOuter η 3) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry39 u η ζ := by
  unfold gapReducedEntry39
  reduceReceiverPoint
  ring

private theorem triple_factorEntry40 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 2) (receiverChild u η ζ 0) (receiverChild u η ζ 1) =
      ζ^(0:ℕ) * gapReducedEntry40 u η ζ := by
  unfold gapReducedEntry40
  reduceReceiverPoint
  ring

private theorem triple_factorEntry41 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 2) (receiverChild u η ζ 0) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry41 u η ζ := by
  unfold gapReducedEntry41
  reduceReceiverPoint
  ring

private theorem triple_factorEntry42 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 2) (receiverChild u η ζ 0) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry42 u η ζ := by
  unfold gapReducedEntry42
  reduceReceiverPoint
  ring

private theorem triple_factorEntry43 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 2) (receiverChild u η ζ 1) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry43 u η ζ := by
  unfold gapReducedEntry43
  reduceReceiverPoint
  ring

private theorem triple_factorEntry44 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 2) (receiverChild u η ζ 1) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry44 u η ζ := by
  unfold gapReducedEntry44
  reduceReceiverPoint
  ring

private theorem triple_factorEntry45 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 2) (receiverChild u η ζ 2) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry45 u η ζ := by
  unfold gapReducedEntry45
  reduceReceiverPoint
  ring

private theorem triple_factorEntry46 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 3) (receiverChild u η ζ 0) (receiverChild u η ζ 1) =
      ζ^(0:ℕ) * gapReducedEntry46 u η ζ := by
  unfold gapReducedEntry46
  reduceReceiverPoint
  ring

private theorem triple_factorEntry47 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 3) (receiverChild u η ζ 0) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry47 u η ζ := by
  unfold gapReducedEntry47
  reduceReceiverPoint
  ring

private theorem triple_factorEntry48 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverOuter η 3) (receiverChild u η ζ 0) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry48 u η ζ := by
  unfold gapReducedEntry48
  reduceReceiverPoint
  ring

private theorem triple_factorEntry49 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 3) (receiverChild u η ζ 1) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry49 u η ζ := by
  unfold gapReducedEntry49
  reduceReceiverPoint
  ring

private theorem triple_factorEntry50 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 3) (receiverChild u η ζ 1) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry50 u η ζ := by
  unfold gapReducedEntry50
  reduceReceiverPoint
  ring

private theorem triple_factorEntry51 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverOuter η 3) (receiverChild u η ζ 2) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry51 u η ζ := by
  unfold gapReducedEntry51
  reduceReceiverPoint
  ring

private theorem triple_factorEntry52 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverChild u η ζ 0) (receiverChild u η ζ 1) (receiverChild u η ζ 2) =
      ζ^(0:ℕ) * gapReducedEntry52 u η ζ := by
  unfold gapReducedEntry52
  reduceReceiverPoint
  ring

private theorem triple_factorEntry53 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverChild u η ζ 0) (receiverChild u η ζ 1) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry53 u η ζ := by
  unfold gapReducedEntry53
  reduceReceiverPoint
  ring

private theorem triple_factorEntry54 (u η ζ : ℝ) :
    (-1 : ℝ) *
      orient (receiverChild u η ζ 0) (receiverChild u η ζ 2) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry54 u η ζ := by
  unfold gapReducedEntry54
  reduceReceiverPoint
  ring

private theorem triple_factorEntry55 (u η ζ : ℝ) :
    (1 : ℝ) *
      orient (receiverChild u η ζ 1) (receiverChild u η ζ 2) (receiverChild u η ζ 3) =
      ζ^(0:ℕ) * gapReducedEntry55 u η ζ := by
  unfold gapReducedEntry55
  reduceReceiverPoint
  ring

theorem triple_factor (u η ζ : ℝ) (i : Fin 56) :
    sortedSigns i * tripleDet u η ζ i = ζ^(zOrder i)*gapReduced u η ζ i := by
  fin_cases i
  · exact triple_factorEntry0 u η ζ
  · exact triple_factorEntry1 u η ζ
  · exact triple_factorEntry2 u η ζ
  · exact triple_factorEntry3 u η ζ
  · exact triple_factorEntry4 u η ζ
  · exact triple_factorEntry5 u η ζ
  · exact triple_factorEntry6 u η ζ
  · exact triple_factorEntry7 u η ζ
  · exact triple_factorEntry8 u η ζ
  · exact triple_factorEntry9 u η ζ
  · exact triple_factorEntry10 u η ζ
  · exact triple_factorEntry11 u η ζ
  · exact triple_factorEntry12 u η ζ
  · exact triple_factorEntry13 u η ζ
  · exact triple_factorEntry14 u η ζ
  · exact triple_factorEntry15 u η ζ
  · exact triple_factorEntry16 u η ζ
  · exact triple_factorEntry17 u η ζ
  · exact triple_factorEntry18 u η ζ
  · exact triple_factorEntry19 u η ζ
  · exact triple_factorEntry20 u η ζ
  · exact triple_factorEntry21 u η ζ
  · exact triple_factorEntry22 u η ζ
  · exact triple_factorEntry23 u η ζ
  · exact triple_factorEntry24 u η ζ
  · exact triple_factorEntry25 u η ζ
  · exact triple_factorEntry26 u η ζ
  · exact triple_factorEntry27 u η ζ
  · exact triple_factorEntry28 u η ζ
  · exact triple_factorEntry29 u η ζ
  · exact triple_factorEntry30 u η ζ
  · exact triple_factorEntry31 u η ζ
  · exact triple_factorEntry32 u η ζ
  · exact triple_factorEntry33 u η ζ
  · exact triple_factorEntry34 u η ζ
  · exact triple_factorEntry35 u η ζ
  · exact triple_factorEntry36 u η ζ
  · exact triple_factorEntry37 u η ζ
  · exact triple_factorEntry38 u η ζ
  · exact triple_factorEntry39 u η ζ
  · exact triple_factorEntry40 u η ζ
  · exact triple_factorEntry41 u η ζ
  · exact triple_factorEntry42 u η ζ
  · exact triple_factorEntry43 u η ζ
  · exact triple_factorEntry44 u η ζ
  · exact triple_factorEntry45 u η ζ
  · exact triple_factorEntry46 u η ζ
  · exact triple_factorEntry47 u η ζ
  · exact triple_factorEntry48 u η ζ
  · exact triple_factorEntry49 u η ζ
  · exact triple_factorEntry50 u η ζ
  · exact triple_factorEntry51 u η ζ
  · exact triple_factorEntry52 u η ζ
  · exact triple_factorEntry53 u η ζ
  · exact triple_factorEntry54 u η ζ
  · exact triple_factorEntry55 u η ζ

theorem gapReduced_continuous (u η : ℝ) (i : Fin 56) :
    Continuous (fun ζ => gapReduced u η ζ i) := by
  fin_cases i
  · change Continuous (fun ζ => gapReducedEntry0 u η ζ)
    unfold gapReducedEntry0
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry1 u η ζ)
    unfold gapReducedEntry1
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry2 u η ζ)
    unfold gapReducedEntry2
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry3 u η ζ)
    unfold gapReducedEntry3
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry4 u η ζ)
    unfold gapReducedEntry4
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry5 u η ζ)
    unfold gapReducedEntry5
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry6 u η ζ)
    unfold gapReducedEntry6
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry7 u η ζ)
    unfold gapReducedEntry7
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry8 u η ζ)
    unfold gapReducedEntry8
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry9 u η ζ)
    unfold gapReducedEntry9
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry10 u η ζ)
    unfold gapReducedEntry10
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry11 u η ζ)
    unfold gapReducedEntry11
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry12 u η ζ)
    unfold gapReducedEntry12
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry13 u η ζ)
    unfold gapReducedEntry13
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry14 u η ζ)
    unfold gapReducedEntry14
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry15 u η ζ)
    unfold gapReducedEntry15
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry16 u η ζ)
    unfold gapReducedEntry16
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry17 u η ζ)
    unfold gapReducedEntry17
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry18 u η ζ)
    unfold gapReducedEntry18
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry19 u η ζ)
    unfold gapReducedEntry19
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry20 u η ζ)
    unfold gapReducedEntry20
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry21 u η ζ)
    unfold gapReducedEntry21
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry22 u η ζ)
    unfold gapReducedEntry22
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry23 u η ζ)
    unfold gapReducedEntry23
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry24 u η ζ)
    unfold gapReducedEntry24
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry25 u η ζ)
    unfold gapReducedEntry25
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry26 u η ζ)
    unfold gapReducedEntry26
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry27 u η ζ)
    unfold gapReducedEntry27
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry28 u η ζ)
    unfold gapReducedEntry28
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry29 u η ζ)
    unfold gapReducedEntry29
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry30 u η ζ)
    unfold gapReducedEntry30
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry31 u η ζ)
    unfold gapReducedEntry31
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry32 u η ζ)
    unfold gapReducedEntry32
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry33 u η ζ)
    unfold gapReducedEntry33
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry34 u η ζ)
    unfold gapReducedEntry34
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry35 u η ζ)
    unfold gapReducedEntry35
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry36 u η ζ)
    unfold gapReducedEntry36
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry37 u η ζ)
    unfold gapReducedEntry37
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry38 u η ζ)
    unfold gapReducedEntry38
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry39 u η ζ)
    unfold gapReducedEntry39
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry40 u η ζ)
    unfold gapReducedEntry40
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry41 u η ζ)
    unfold gapReducedEntry41
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry42 u η ζ)
    unfold gapReducedEntry42
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry43 u η ζ)
    unfold gapReducedEntry43
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry44 u η ζ)
    unfold gapReducedEntry44
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry45 u η ζ)
    unfold gapReducedEntry45
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry46 u η ζ)
    unfold gapReducedEntry46
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry47 u η ζ)
    unfold gapReducedEntry47
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry48 u η ζ)
    unfold gapReducedEntry48
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry49 u η ζ)
    unfold gapReducedEntry49
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry50 u η ζ)
    unfold gapReducedEntry50
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry51 u η ζ)
    unfold gapReducedEntry51
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry52 u η ζ)
    unfold gapReducedEntry52
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry53 u η ζ)
    unfold gapReducedEntry53
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry54 u η ζ)
    unfold gapReducedEntry54
    fun_prop
  · change Continuous (fun ζ => gapReducedEntry55 u η ζ)
    unfold gapReducedEntry55
    fun_prop

private theorem gap_factorEntry0 (u η : ℝ) :
    gapReducedEntry0 u η 0 =
      η^(1:ℕ) * etaReducedEntry0 u η := by
  unfold gapReducedEntry0 etaReducedEntry0
  ring

private theorem gap_factorEntry1 (u η : ℝ) :
    gapReducedEntry1 u η 0 =
      η^(1:ℕ) * etaReducedEntry1 u η := by
  unfold gapReducedEntry1 etaReducedEntry1
  ring

private theorem gap_factorEntry2 (u η : ℝ) :
    gapReducedEntry2 u η 0 =
      η^(1:ℕ) * etaReducedEntry2 u η := by
  unfold gapReducedEntry2 etaReducedEntry2
  ring

private theorem gap_factorEntry3 (u η : ℝ) :
    gapReducedEntry3 u η 0 =
      η^(1:ℕ) * etaReducedEntry3 u η := by
  unfold gapReducedEntry3 etaReducedEntry3
  ring

private theorem gap_factorEntry4 (u η : ℝ) :
    gapReducedEntry4 u η 0 =
      η^(1:ℕ) * etaReducedEntry4 u η := by
  unfold gapReducedEntry4 etaReducedEntry4
  ring

private theorem gap_factorEntry5 (u η : ℝ) :
    gapReducedEntry5 u η 0 =
      η^(1:ℕ) * etaReducedEntry5 u η := by
  unfold gapReducedEntry5 etaReducedEntry5
  ring

private theorem gap_factorEntry6 (u η : ℝ) :
    gapReducedEntry6 u η 0 =
      η^(0:ℕ) * etaReducedEntry6 u η := by
  unfold gapReducedEntry6 etaReducedEntry6
  ring

private theorem gap_factorEntry7 (u η : ℝ) :
    gapReducedEntry7 u η 0 =
      η^(1:ℕ) * etaReducedEntry7 u η := by
  unfold gapReducedEntry7 etaReducedEntry7
  ring

private theorem gap_factorEntry8 (u η : ℝ) :
    gapReducedEntry8 u η 0 =
      η^(0:ℕ) * etaReducedEntry8 u η := by
  unfold gapReducedEntry8 etaReducedEntry8
  ring

private theorem gap_factorEntry9 (u η : ℝ) :
    gapReducedEntry9 u η 0 =
      η^(0:ℕ) * etaReducedEntry9 u η := by
  unfold gapReducedEntry9 etaReducedEntry9
  ring

private theorem gap_factorEntry10 (u η : ℝ) :
    gapReducedEntry10 u η 0 =
      η^(0:ℕ) * etaReducedEntry10 u η := by
  unfold gapReducedEntry10 etaReducedEntry10
  ring

private theorem gap_factorEntry11 (u η : ℝ) :
    gapReducedEntry11 u η 0 =
      η^(1:ℕ) * etaReducedEntry11 u η := by
  unfold gapReducedEntry11 etaReducedEntry11
  ring

private theorem gap_factorEntry12 (u η : ℝ) :
    gapReducedEntry12 u η 0 =
      η^(0:ℕ) * etaReducedEntry12 u η := by
  unfold gapReducedEntry12 etaReducedEntry12
  ring

private theorem gap_factorEntry13 (u η : ℝ) :
    gapReducedEntry13 u η 0 =
      η^(0:ℕ) * etaReducedEntry13 u η := by
  unfold gapReducedEntry13 etaReducedEntry13
  ring

private theorem gap_factorEntry14 (u η : ℝ) :
    gapReducedEntry14 u η 0 =
      η^(0:ℕ) * etaReducedEntry14 u η := by
  unfold gapReducedEntry14 etaReducedEntry14
  ring

private theorem gap_factorEntry15 (u η : ℝ) :
    gapReducedEntry15 u η 0 =
      η^(1:ℕ) * etaReducedEntry15 u η := by
  unfold gapReducedEntry15 etaReducedEntry15
  ring

private theorem gap_factorEntry16 (u η : ℝ) :
    gapReducedEntry16 u η 0 =
      η^(1:ℕ) * etaReducedEntry16 u η := by
  unfold gapReducedEntry16 etaReducedEntry16
  ring

private theorem gap_factorEntry17 (u η : ℝ) :
    gapReducedEntry17 u η 0 =
      η^(0:ℕ) * etaReducedEntry17 u η := by
  unfold gapReducedEntry17 etaReducedEntry17
  ring

private theorem gap_factorEntry18 (u η : ℝ) :
    gapReducedEntry18 u η 0 =
      η^(0:ℕ) * etaReducedEntry18 u η := by
  unfold gapReducedEntry18 etaReducedEntry18
  ring

private theorem gap_factorEntry19 (u η : ℝ) :
    gapReducedEntry19 u η 0 =
      η^(0:ℕ) * etaReducedEntry19 u η := by
  unfold gapReducedEntry19 etaReducedEntry19
  ring

private theorem gap_factorEntry20 (u η : ℝ) :
    gapReducedEntry20 u η 0 =
      η^(0:ℕ) * etaReducedEntry20 u η := by
  unfold gapReducedEntry20 etaReducedEntry20
  ring

private theorem gap_factorEntry21 (u η : ℝ) :
    gapReducedEntry21 u η 0 =
      η^(0:ℕ) * etaReducedEntry21 u η := by
  unfold gapReducedEntry21 etaReducedEntry21
  ring

private theorem gap_factorEntry22 (u η : ℝ) :
    gapReducedEntry22 u η 0 =
      η^(1:ℕ) * etaReducedEntry22 u η := by
  unfold gapReducedEntry22 etaReducedEntry22
  ring

private theorem gap_factorEntry23 (u η : ℝ) :
    gapReducedEntry23 u η 0 =
      η^(0:ℕ) * etaReducedEntry23 u η := by
  unfold gapReducedEntry23 etaReducedEntry23
  ring

private theorem gap_factorEntry24 (u η : ℝ) :
    gapReducedEntry24 u η 0 =
      η^(0:ℕ) * etaReducedEntry24 u η := by
  unfold gapReducedEntry24 etaReducedEntry24
  ring

private theorem gap_factorEntry25 (u η : ℝ) :
    gapReducedEntry25 u η 0 =
      η^(0:ℕ) * etaReducedEntry25 u η := by
  unfold gapReducedEntry25 etaReducedEntry25
  ring

private theorem gap_factorEntry26 (u η : ℝ) :
    gapReducedEntry26 u η 0 =
      η^(1:ℕ) * etaReducedEntry26 u η := by
  unfold gapReducedEntry26 etaReducedEntry26
  ring

private theorem gap_factorEntry27 (u η : ℝ) :
    gapReducedEntry27 u η 0 =
      η^(0:ℕ) * etaReducedEntry27 u η := by
  unfold gapReducedEntry27 etaReducedEntry27
  ring

private theorem gap_factorEntry28 (u η : ℝ) :
    gapReducedEntry28 u η 0 =
      η^(0:ℕ) * etaReducedEntry28 u η := by
  unfold gapReducedEntry28 etaReducedEntry28
  ring

private theorem gap_factorEntry29 (u η : ℝ) :
    gapReducedEntry29 u η 0 =
      η^(0:ℕ) * etaReducedEntry29 u η := by
  unfold gapReducedEntry29 etaReducedEntry29
  ring

private theorem gap_factorEntry30 (u η : ℝ) :
    gapReducedEntry30 u η 0 =
      η^(1:ℕ) * etaReducedEntry30 u η := by
  unfold gapReducedEntry30 etaReducedEntry30
  ring

private theorem gap_factorEntry31 (u η : ℝ) :
    gapReducedEntry31 u η 0 =
      η^(1:ℕ) * etaReducedEntry31 u η := by
  unfold gapReducedEntry31 etaReducedEntry31
  ring

private theorem gap_factorEntry32 (u η : ℝ) :
    gapReducedEntry32 u η 0 =
      η^(0:ℕ) * etaReducedEntry32 u η := by
  unfold gapReducedEntry32 etaReducedEntry32
  ring

private theorem gap_factorEntry33 (u η : ℝ) :
    gapReducedEntry33 u η 0 =
      η^(0:ℕ) * etaReducedEntry33 u η := by
  unfold gapReducedEntry33 etaReducedEntry33
  ring

private theorem gap_factorEntry34 (u η : ℝ) :
    gapReducedEntry34 u η 0 =
      η^(0:ℕ) * etaReducedEntry34 u η := by
  unfold gapReducedEntry34 etaReducedEntry34
  ring

private theorem gap_factorEntry35 (u η : ℝ) :
    gapReducedEntry35 u η 0 =
      η^(0:ℕ) * etaReducedEntry35 u η := by
  unfold gapReducedEntry35 etaReducedEntry35
  ring

private theorem gap_factorEntry36 (u η : ℝ) :
    gapReducedEntry36 u η 0 =
      η^(0:ℕ) * etaReducedEntry36 u η := by
  unfold gapReducedEntry36 etaReducedEntry36
  ring

private theorem gap_factorEntry37 (u η : ℝ) :
    gapReducedEntry37 u η 0 =
      η^(1:ℕ) * etaReducedEntry37 u η := by
  unfold gapReducedEntry37 etaReducedEntry37
  ring

private theorem gap_factorEntry38 (u η : ℝ) :
    gapReducedEntry38 u η 0 =
      η^(1:ℕ) * etaReducedEntry38 u η := by
  unfold gapReducedEntry38 etaReducedEntry38
  ring

private theorem gap_factorEntry39 (u η : ℝ) :
    gapReducedEntry39 u η 0 =
      η^(0:ℕ) * etaReducedEntry39 u η := by
  unfold gapReducedEntry39 etaReducedEntry39
  ring

private theorem gap_factorEntry40 (u η : ℝ) :
    gapReducedEntry40 u η 0 =
      η^(0:ℕ) * etaReducedEntry40 u η := by
  unfold gapReducedEntry40 etaReducedEntry40
  ring

private theorem gap_factorEntry41 (u η : ℝ) :
    gapReducedEntry41 u η 0 =
      η^(0:ℕ) * etaReducedEntry41 u η := by
  unfold gapReducedEntry41 etaReducedEntry41
  ring

private theorem gap_factorEntry42 (u η : ℝ) :
    gapReducedEntry42 u η 0 =
      η^(0:ℕ) * etaReducedEntry42 u η := by
  unfold gapReducedEntry42 etaReducedEntry42
  ring

private theorem gap_factorEntry43 (u η : ℝ) :
    gapReducedEntry43 u η 0 =
      η^(1:ℕ) * etaReducedEntry43 u η := by
  unfold gapReducedEntry43 etaReducedEntry43
  ring

private theorem gap_factorEntry44 (u η : ℝ) :
    gapReducedEntry44 u η 0 =
      η^(0:ℕ) * etaReducedEntry44 u η := by
  unfold gapReducedEntry44 etaReducedEntry44
  ring

private theorem gap_factorEntry45 (u η : ℝ) :
    gapReducedEntry45 u η 0 =
      η^(0:ℕ) * etaReducedEntry45 u η := by
  unfold gapReducedEntry45 etaReducedEntry45
  ring

private theorem gap_factorEntry46 (u η : ℝ) :
    gapReducedEntry46 u η 0 =
      η^(0:ℕ) * etaReducedEntry46 u η := by
  unfold gapReducedEntry46 etaReducedEntry46
  ring

private theorem gap_factorEntry47 (u η : ℝ) :
    gapReducedEntry47 u η 0 =
      η^(0:ℕ) * etaReducedEntry47 u η := by
  unfold gapReducedEntry47 etaReducedEntry47
  ring

private theorem gap_factorEntry48 (u η : ℝ) :
    gapReducedEntry48 u η 0 =
      η^(0:ℕ) * etaReducedEntry48 u η := by
  unfold gapReducedEntry48 etaReducedEntry48
  ring

private theorem gap_factorEntry49 (u η : ℝ) :
    gapReducedEntry49 u η 0 =
      η^(1:ℕ) * etaReducedEntry49 u η := by
  unfold gapReducedEntry49 etaReducedEntry49
  ring

private theorem gap_factorEntry50 (u η : ℝ) :
    gapReducedEntry50 u η 0 =
      η^(0:ℕ) * etaReducedEntry50 u η := by
  unfold gapReducedEntry50 etaReducedEntry50
  ring

private theorem gap_factorEntry51 (u η : ℝ) :
    gapReducedEntry51 u η 0 =
      η^(0:ℕ) * etaReducedEntry51 u η := by
  unfold gapReducedEntry51 etaReducedEntry51
  ring

private theorem gap_factorEntry52 (u η : ℝ) :
    gapReducedEntry52 u η 0 =
      η^(0:ℕ) * etaReducedEntry52 u η := by
  unfold gapReducedEntry52 etaReducedEntry52
  ring

private theorem gap_factorEntry53 (u η : ℝ) :
    gapReducedEntry53 u η 0 =
      η^(0:ℕ) * etaReducedEntry53 u η := by
  unfold gapReducedEntry53 etaReducedEntry53
  ring

private theorem gap_factorEntry54 (u η : ℝ) :
    gapReducedEntry54 u η 0 =
      η^(0:ℕ) * etaReducedEntry54 u η := by
  unfold gapReducedEntry54 etaReducedEntry54
  ring

private theorem gap_factorEntry55 (u η : ℝ) :
    gapReducedEntry55 u η 0 =
      η^(0:ℕ) * etaReducedEntry55 u η := by
  unfold gapReducedEntry55 etaReducedEntry55
  ring

theorem gap_factor (u η : ℝ) (i : Fin 56) :
    gapReduced u η 0 i = η^(etaOrder i)*etaReduced u η i := by
  fin_cases i
  · exact gap_factorEntry0 u η
  · exact gap_factorEntry1 u η
  · exact gap_factorEntry2 u η
  · exact gap_factorEntry3 u η
  · exact gap_factorEntry4 u η
  · exact gap_factorEntry5 u η
  · exact gap_factorEntry6 u η
  · exact gap_factorEntry7 u η
  · exact gap_factorEntry8 u η
  · exact gap_factorEntry9 u η
  · exact gap_factorEntry10 u η
  · exact gap_factorEntry11 u η
  · exact gap_factorEntry12 u η
  · exact gap_factorEntry13 u η
  · exact gap_factorEntry14 u η
  · exact gap_factorEntry15 u η
  · exact gap_factorEntry16 u η
  · exact gap_factorEntry17 u η
  · exact gap_factorEntry18 u η
  · exact gap_factorEntry19 u η
  · exact gap_factorEntry20 u η
  · exact gap_factorEntry21 u η
  · exact gap_factorEntry22 u η
  · exact gap_factorEntry23 u η
  · exact gap_factorEntry24 u η
  · exact gap_factorEntry25 u η
  · exact gap_factorEntry26 u η
  · exact gap_factorEntry27 u η
  · exact gap_factorEntry28 u η
  · exact gap_factorEntry29 u η
  · exact gap_factorEntry30 u η
  · exact gap_factorEntry31 u η
  · exact gap_factorEntry32 u η
  · exact gap_factorEntry33 u η
  · exact gap_factorEntry34 u η
  · exact gap_factorEntry35 u η
  · exact gap_factorEntry36 u η
  · exact gap_factorEntry37 u η
  · exact gap_factorEntry38 u η
  · exact gap_factorEntry39 u η
  · exact gap_factorEntry40 u η
  · exact gap_factorEntry41 u η
  · exact gap_factorEntry42 u η
  · exact gap_factorEntry43 u η
  · exact gap_factorEntry44 u η
  · exact gap_factorEntry45 u η
  · exact gap_factorEntry46 u η
  · exact gap_factorEntry47 u η
  · exact gap_factorEntry48 u η
  · exact gap_factorEntry49 u η
  · exact gap_factorEntry50 u η
  · exact gap_factorEntry51 u η
  · exact gap_factorEntry52 u η
  · exact gap_factorEntry53 u η
  · exact gap_factorEntry54 u η
  · exact gap_factorEntry55 u η

theorem etaReduced_continuous (u : ℝ) (i : Fin 56) :
    Continuous (fun η => etaReduced u η i) := by
  fin_cases i
  · change Continuous (fun η => etaReducedEntry0 u η)
    unfold etaReducedEntry0
    fun_prop
  · change Continuous (fun η => etaReducedEntry1 u η)
    unfold etaReducedEntry1
    fun_prop
  · change Continuous (fun η => etaReducedEntry2 u η)
    unfold etaReducedEntry2
    fun_prop
  · change Continuous (fun η => etaReducedEntry3 u η)
    unfold etaReducedEntry3
    fun_prop
  · change Continuous (fun η => etaReducedEntry4 u η)
    unfold etaReducedEntry4
    fun_prop
  · change Continuous (fun η => etaReducedEntry5 u η)
    unfold etaReducedEntry5
    fun_prop
  · change Continuous (fun η => etaReducedEntry6 u η)
    unfold etaReducedEntry6
    fun_prop
  · change Continuous (fun η => etaReducedEntry7 u η)
    unfold etaReducedEntry7
    fun_prop
  · change Continuous (fun η => etaReducedEntry8 u η)
    unfold etaReducedEntry8
    fun_prop
  · change Continuous (fun η => etaReducedEntry9 u η)
    unfold etaReducedEntry9
    fun_prop
  · change Continuous (fun η => etaReducedEntry10 u η)
    unfold etaReducedEntry10
    fun_prop
  · change Continuous (fun η => etaReducedEntry11 u η)
    unfold etaReducedEntry11
    fun_prop
  · change Continuous (fun η => etaReducedEntry12 u η)
    unfold etaReducedEntry12
    fun_prop
  · change Continuous (fun η => etaReducedEntry13 u η)
    unfold etaReducedEntry13
    fun_prop
  · change Continuous (fun η => etaReducedEntry14 u η)
    unfold etaReducedEntry14
    fun_prop
  · change Continuous (fun η => etaReducedEntry15 u η)
    unfold etaReducedEntry15
    fun_prop
  · change Continuous (fun η => etaReducedEntry16 u η)
    unfold etaReducedEntry16
    fun_prop
  · change Continuous (fun η => etaReducedEntry17 u η)
    unfold etaReducedEntry17
    fun_prop
  · change Continuous (fun η => etaReducedEntry18 u η)
    unfold etaReducedEntry18
    fun_prop
  · change Continuous (fun η => etaReducedEntry19 u η)
    unfold etaReducedEntry19
    fun_prop
  · change Continuous (fun η => etaReducedEntry20 u η)
    unfold etaReducedEntry20
    fun_prop
  · change Continuous (fun η => etaReducedEntry21 u η)
    unfold etaReducedEntry21
    fun_prop
  · change Continuous (fun η => etaReducedEntry22 u η)
    unfold etaReducedEntry22
    fun_prop
  · change Continuous (fun η => etaReducedEntry23 u η)
    unfold etaReducedEntry23
    fun_prop
  · change Continuous (fun η => etaReducedEntry24 u η)
    unfold etaReducedEntry24
    fun_prop
  · change Continuous (fun η => etaReducedEntry25 u η)
    unfold etaReducedEntry25
    fun_prop
  · change Continuous (fun η => etaReducedEntry26 u η)
    unfold etaReducedEntry26
    fun_prop
  · change Continuous (fun η => etaReducedEntry27 u η)
    unfold etaReducedEntry27
    fun_prop
  · change Continuous (fun η => etaReducedEntry28 u η)
    unfold etaReducedEntry28
    fun_prop
  · change Continuous (fun η => etaReducedEntry29 u η)
    unfold etaReducedEntry29
    fun_prop
  · change Continuous (fun η => etaReducedEntry30 u η)
    unfold etaReducedEntry30
    fun_prop
  · change Continuous (fun η => etaReducedEntry31 u η)
    unfold etaReducedEntry31
    fun_prop
  · change Continuous (fun η => etaReducedEntry32 u η)
    unfold etaReducedEntry32
    fun_prop
  · change Continuous (fun η => etaReducedEntry33 u η)
    unfold etaReducedEntry33
    fun_prop
  · change Continuous (fun η => etaReducedEntry34 u η)
    unfold etaReducedEntry34
    fun_prop
  · change Continuous (fun η => etaReducedEntry35 u η)
    unfold etaReducedEntry35
    fun_prop
  · change Continuous (fun η => etaReducedEntry36 u η)
    unfold etaReducedEntry36
    fun_prop
  · change Continuous (fun η => etaReducedEntry37 u η)
    unfold etaReducedEntry37
    fun_prop
  · change Continuous (fun η => etaReducedEntry38 u η)
    unfold etaReducedEntry38
    fun_prop
  · change Continuous (fun η => etaReducedEntry39 u η)
    unfold etaReducedEntry39
    fun_prop
  · change Continuous (fun η => etaReducedEntry40 u η)
    unfold etaReducedEntry40
    fun_prop
  · change Continuous (fun η => etaReducedEntry41 u η)
    unfold etaReducedEntry41
    fun_prop
  · change Continuous (fun η => etaReducedEntry42 u η)
    unfold etaReducedEntry42
    fun_prop
  · change Continuous (fun η => etaReducedEntry43 u η)
    unfold etaReducedEntry43
    fun_prop
  · change Continuous (fun η => etaReducedEntry44 u η)
    unfold etaReducedEntry44
    fun_prop
  · change Continuous (fun η => etaReducedEntry45 u η)
    unfold etaReducedEntry45
    fun_prop
  · change Continuous (fun η => etaReducedEntry46 u η)
    unfold etaReducedEntry46
    fun_prop
  · change Continuous (fun η => etaReducedEntry47 u η)
    unfold etaReducedEntry47
    fun_prop
  · change Continuous (fun η => etaReducedEntry48 u η)
    unfold etaReducedEntry48
    fun_prop
  · change Continuous (fun η => etaReducedEntry49 u η)
    unfold etaReducedEntry49
    fun_prop
  · change Continuous (fun η => etaReducedEntry50 u η)
    unfold etaReducedEntry50
    fun_prop
  · change Continuous (fun η => etaReducedEntry51 u η)
    unfold etaReducedEntry51
    fun_prop
  · change Continuous (fun η => etaReducedEntry52 u η)
    unfold etaReducedEntry52
    fun_prop
  · change Continuous (fun η => etaReducedEntry53 u η)
    unfold etaReducedEntry53
    fun_prop
  · change Continuous (fun η => etaReducedEntry54 u η)
    unfold etaReducedEntry54
    fun_prop
  · change Continuous (fun η => etaReducedEntry55 u η)
    unfold etaReducedEntry55
    fun_prop

theorem etaReduced_positive (u : ℝ) (hu : 0<u) (hu' : u<1/8) (i : Fin 56) :
    0<etaReduced u 0 i := by
  have h1 : 0<1-u := by linarith
  have hm := mul_pos hu h1
  have hu2 := mul_pos hu hu
  fin_cases i
  · change 0 < etaReducedEntry0 u 0
    unfold etaReducedEntry0
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry1 u 0
    unfold etaReducedEntry1
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry2 u 0
    unfold etaReducedEntry2
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry3 u 0
    unfold etaReducedEntry3
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry4 u 0
    unfold etaReducedEntry4
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry5 u 0
    unfold etaReducedEntry5
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry6 u 0
    unfold etaReducedEntry6
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry7 u 0
    unfold etaReducedEntry7
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry8 u 0
    unfold etaReducedEntry8
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry9 u 0
    unfold etaReducedEntry9
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry10 u 0
    unfold etaReducedEntry10
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry11 u 0
    unfold etaReducedEntry11
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry12 u 0
    unfold etaReducedEntry12
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry13 u 0
    unfold etaReducedEntry13
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry14 u 0
    unfold etaReducedEntry14
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry15 u 0
    unfold etaReducedEntry15
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry16 u 0
    unfold etaReducedEntry16
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry17 u 0
    unfold etaReducedEntry17
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry18 u 0
    unfold etaReducedEntry18
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry19 u 0
    unfold etaReducedEntry19
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry20 u 0
    unfold etaReducedEntry20
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry21 u 0
    unfold etaReducedEntry21
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry22 u 0
    unfold etaReducedEntry22
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry23 u 0
    unfold etaReducedEntry23
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry24 u 0
    unfold etaReducedEntry24
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry25 u 0
    unfold etaReducedEntry25
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry26 u 0
    unfold etaReducedEntry26
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry27 u 0
    unfold etaReducedEntry27
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry28 u 0
    unfold etaReducedEntry28
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry29 u 0
    unfold etaReducedEntry29
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry30 u 0
    unfold etaReducedEntry30
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry31 u 0
    unfold etaReducedEntry31
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry32 u 0
    unfold etaReducedEntry32
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry33 u 0
    unfold etaReducedEntry33
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry34 u 0
    unfold etaReducedEntry34
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry35 u 0
    unfold etaReducedEntry35
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry36 u 0
    unfold etaReducedEntry36
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry37 u 0
    unfold etaReducedEntry37
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry38 u 0
    unfold etaReducedEntry38
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry39 u 0
    unfold etaReducedEntry39
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry40 u 0
    unfold etaReducedEntry40
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry41 u 0
    unfold etaReducedEntry41
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry42 u 0
    unfold etaReducedEntry42
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry43 u 0
    unfold etaReducedEntry43
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry44 u 0
    unfold etaReducedEntry44
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry45 u 0
    unfold etaReducedEntry45
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry46 u 0
    unfold etaReducedEntry46
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry47 u 0
    unfold etaReducedEntry47
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry48 u 0
    unfold etaReducedEntry48
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry49 u 0
    unfold etaReducedEntry49
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry50 u 0
    unfold etaReducedEntry50
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry51 u 0
    unfold etaReducedEntry51
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry52 u 0
    unfold etaReducedEntry52
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry53 u 0
    unfold etaReducedEntry53
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry54 u 0
    unfold etaReducedEntry54
    nlinarith only [hu, hu', h1, hm, hu2]
  · change 0 < etaReducedEntry55 u 0
    unfold etaReducedEntry55
    nlinarith only [hu, hu', h1, hm, hu2]

theorem finite_positive_near_zero {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hc : ∀ i, Continuous (f i)) (h0 : ∀ i, 0<f i 0) :
    ∃ δ>0, ∀ t, 0<t → t<δ → ∀ i, 0<f i t := by
  let U : Set ℝ := ⋂ i, {t | 0<f i t}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i)
  have hz : (0:ℝ)∈U := mem_iInter.mpr h0
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  refine ⟨δ,hδ,?_⟩
  intro t ht htd i
  have hmem : t∈Metric.ball (0:ℝ) δ := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using htd
  exact mem_iInter.mp (hball hmem) i

theorem all_receiver_triple_signs (u : ℝ) (hu : 0<u) (hu' : u<1/8) :
    ∃ ηmax>0, ∀ η, 0<η → η<ηmax →
      ∃ ζmax>0, ∀ ζ, 0<ζ → ζ<ζmax → ∀ i : Fin 56,
        0<sortedSigns i * tripleDet u η ζ i := by
  obtain ⟨a,ha,hA⟩ := finite_positive_near_zero (fun (i : Fin 56) η=>etaReduced u η i)
    (etaReduced_continuous u) (etaReduced_positive u hu hu')
  refine ⟨a,ha,?_⟩
  intro η he hea
  have h0 (i : Fin 56) : 0<gapReduced u η 0 i := by
    rw [gap_factor]; exact mul_pos (pow_pos he _) (hA η he hea i)
  obtain ⟨b,hb,hB⟩ := finite_positive_near_zero (fun (i : Fin 56) ζ=>gapReduced u η ζ i)
    (gapReduced_continuous u η) h0
  exact ⟨b,hb,fun ζ hz hzb i=>by rw [triple_factor]; exact mul_pos (pow_pos hz _) (hB ζ hz hzb i)⟩

/-- Simultaneously retain the original six-plus-two receiver positivity
and the finite sign certificate, by shrinking the earlier η threshold
before selecting ζ. -/
theorem receiver_ordered_sign_parameters (u : ℝ) (hu : 0<u) (hu' : u<1/8) :
    ∃ a>0, ∀ η, 0<η → η<a → ∃ b>0, ∀ ζ, 0<ζ → ζ<b →
      (∀ i : Fin 8, 0<receiverDet u η ζ i) ∧
      (∀ i : Fin 56, 0<sortedSigns i * tripleDet u η ζ i) := by
  obtain ⟨a,ha,hA⟩ := all_receiver_triple_signs u hu hu'
  refine ⟨min a (1/100),lt_min ha (by norm_num),?_⟩
  intro η he hea
  obtain ⟨b,hb,hB⟩ := hA η he (hea.trans_le (min_le_left _ _))
  obtain ⟨c,hc,hC⟩ := receiver_gap_eventually_positive u η hu hu' he (hea.trans_le (min_le_right _ _))
  exact ⟨min b c,lt_min hb hc,fun ζ hz hζ=>⟨hC ζ hz (hζ.trans_le (min_le_right _ _)),hB ζ hz (hζ.trans_le (min_le_left _ _))⟩⟩

end RitzPk.PlanarGeometry
