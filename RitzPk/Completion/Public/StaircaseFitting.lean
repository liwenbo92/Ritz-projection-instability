import RitzPk.Completion.Public.StaircaseMeet
import RitzPk.Completion.Public.StaircaseFactory

/-!
# From the input flow and surface hierarchy to fitted nodal prisms

Enumerate the finite set of actual carriers. A repeated facet listing
can give more than one model of the same carrier. Choose one such model
per set, before checking seams and all pairwise transition maps.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m : ℕ} {L : ℝ≥0} {u : E d → ℝ}

namespace SurfaceFacet
instance finite (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) :
    Finite (SurfaceFacet (P := P) Q m) := by
  apply Finite.of_injective (fun F : SurfaceFacet (P := P) Q m => (F.i,F.s))
  rintro ⟨i,s,_,_⟩ ⟨j,t,_,_⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

def carriers (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) (u : E d → ℝ) : Set (Set (E d)) :=
  range (fun x : Fin (2^m) × (Σ F : SurfaceFacet (P := P) Q m, F.Idx) =>
    x.2.1.carrier u x.1 x.2.2)

theorem carriers_finite (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) (u : E d → ℝ) :
    (carriers Q m u).Finite := Set.finite_range _

theorem union_carriers (Q : SurfaceP1Hierarchy P.proxy) (hd : 2 ≤ d) (m : ℕ)
    (H : P.ShortHeight u L) : P.closedStrip u = ⋃₀ carriers Q m u := by
  rw [strip_cover Q H hd m]
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨F,hF⟩ := mem_iUnion.mp hj
    obtain ⟨p,hp⟩ := mem_iUnion.mp hF
    exact mem_sUnion.mpr ⟨F.carrier u j p,⟨(j,⟨F,p⟩),rfl⟩,hp⟩
  · intro hx
    obtain ⟨_,⟨⟨j,⟨F,p⟩⟩,rfl⟩,hp⟩ := mem_sUnion.mp hx
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨F,mem_iUnion.mpr ⟨p,hp⟩⟩⟩

theorem assemble (hd : 2 ≤ d) (Q : SurfaceP1Hierarchy P.proxy)
    (B : SplitBounds) (m : ℕ) (H : P.ShortHeight u L)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (build : ∀ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
      ∃ X : Tile d, F.Models u j p b X ∧
        (0 < physicalInradius X.T.cell ∧ diam X.T.cell / physicalInradius X.T.cell ≤ B.shape) ∧
        (B.a * heightScale m ≤ diam X.T.cell ∧ diam X.T.cell ≤ B.b * heightScale m) ∧
        CollarRegular X (prismScale m) B.curvature B.inverseCost) :
    Nonempty (CollarTiles P Q B m u) := by
  let S := carriers Q m u
  letI : Fintype S := (carriers_finite Q m u).fintype
  let e := (Fintype.equivFin S).symm
  have rep (i : Fin (Fintype.card S)) :
      ∃ X : Tile d, X.T.cell = (e i).val ∧
        (∃ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx), F.Models u j p b X) ∧
        (0 < physicalInradius X.T.cell ∧ diam X.T.cell / physicalInradius X.T.cell ≤ B.shape) ∧
        (B.a * heightScale m ≤ diam X.T.cell ∧ diam X.T.cell ≤ B.b * heightScale m) ∧
        CollarRegular X (prismScale m) B.curvature B.inverseCost := by
    obtain ⟨⟨j,⟨F,p⟩⟩,he⟩ := (e i).property
    obtain ⟨X,hX,hr⟩ := build F j p
    exact ⟨X,hX.cell_eq.trans he,⟨F,j,p,hX⟩,hr⟩
  choose X hXspec using rep
  have he := fun i => (hXspec i).1
  have hm := fun i => (hXspec i).2.1
  have hshape := fun i => (hXspec i).2.2.1
  have hsizes := fun i => (hXspec i).2.2.2.1
  have hreg := fun i => (hXspec i).2.2.2.2
  have hc : P.closedStrip u = ⋃ i, (X i).T.cell := by
    rw [union_carriers Q hd m H]
    ext x
    constructor
    · intro hx
      obtain ⟨T,hT,hx⟩ := mem_sUnion.mp hx
      obtain ⟨i,hi⟩ := e.surjective ⟨T,hT⟩
      exact mem_iUnion.mpr ⟨i,by rw [he i,hi]; exact hx⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [he i] at hi
      exact mem_sUnion.mpr ⟨(e i).val,(e i).property,hi⟩
  refine ⟨{
    n := Fintype.card S
    piece := X
    distinct := ?_
    seam := ?_
    meet := ?_
    cover := hc
    top := ?_
    shape := hshape
    sizes := hsizes
    regular := hreg }⟩
  · intro i j hij
    exact e.injective (Subtype.ext ((he i).symm.trans (hij.trans (he j))))
  · intro i
    obtain ⟨_,_,_,hi⟩ := hm i
    exact hi.attached H
  · intro i j _
    obtain ⟨_,_,_,hi⟩ := hm i
    obtain ⟨_,_,_,hj⟩ := hm j
    exact hi.meets hj H
  · intro z hz
    have hmz : P.cap u z ∈ P.closedStrip u :=
      ⟨(z,u z),⟨hz,(H.pos z hz).le,le_rfl⟩,rfl⟩
    rw [hc] at hmz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hmz
    obtain ⟨_,_,_,hX⟩ := hm i
    obtain ⟨s,hs⟩ := hX.cap_face H
    refine ⟨i,s,?_⟩
    rw [hs]
    exact ⟨⟨hi,mem_image_of_mem _ hz⟩,inter_subset_right⟩

end SurfaceFacet

/-- Both input objects are the original ones. No collar subdivision,
surrogate geometry or measured interpolation error is requested. -/
theorem collar_tiles (P : FixedFlowHeight Ω) (hd : 2 ≤ d)
    (Q : SurfaceP1Hierarchy P.proxy) : ∃ B : SplitBounds, HasCollarTiles P Q B := by
  obtain ⟨L,hL⟩ := Q.uniform_shifted_lipschitz hd (P.proxySmooth 2)
    P.height P.heightLipschitz
  let b := CompatibleNodal.referenceBasis (Q.mesh 0) ⟨0,(Q.mesh 0).nPos⟩
  obtain ⟨B,hB⟩ := SurfaceFacet.uniform_tiles Q (by omega) L b
  refine ⟨B,P.lower/2,half_pos P.lower_pos,?_⟩
  intro m shift _ hg
  have H : P.ShortHeight (fun x => Q.nodal m P.height x - shift) L := ⟨hL m shift,hg⟩
  exact SurfaceFacet.assemble hd Q B m H b (hB m shift H)

theorem fitted_prisms (P : FixedFlowHeight Ω) (hd : 2 ≤ d)
    (Q : SurfaceP1Hierarchy P.proxy) : ∃ B : PrismBounds, FitsNodalPrisms P Q B := by
  obtain ⟨B,hB⟩ := P.collar_tiles hd Q
  exact hB.fitted hd

end RitzPk.Completion.Public.FixedFlowHeight
