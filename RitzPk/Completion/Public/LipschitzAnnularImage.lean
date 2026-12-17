import RitzPk.Completion.Public.LipschitzAnnularGrid
import RitzPk.Completion.Geometry.SuppliedFamilyNormalizedHost
import RitzPk.Completion.Geometry.HostNullTransport

/-! One correction on the fixed realization, including its actual rank
function. Reference maps and subcells before and after correction use
the same vertex enumeration. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry PersistentReference
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : FixedFlowHeight Ω}
  {Q : SurfaceP1Hierarchy P.proxy} {m : ℕ} {C : ℝ}

section Image

variable (Z : RegularChange Ω) (hd : 2 ≤ d) (R : FixedRealization Ω)

def moved : MappedMesh Ω where
  n := R.mesh.n
  nPos := R.mesh.nPos
  bounded := R.mesh.bounded
  T i := SuppliedFamily.physicalHomeomorphCell (R.mesh.T i) (Z.home hd)
  vertices := R.mesh.vertices
  independent := R.mesh.independent
  refSimplex := R.mesh.refSimplex
  interiorsFit := by
    intro i
    change interior (Z.home hd '' (R.mesh.T i).cell) ⊆ (Ω : Set (E d))
    rw [← (Z.home hd).image_interior]
    exact (image_mono (R.mesh.interiorsFit i)).trans (Z.image hd).subset
  interiorsNonempty := by
    intro i
    change (interior (Z.home hd '' (R.mesh.T i).cell)).Nonempty
    rw [← (Z.home hd).image_interior]
    exact (R.mesh.interiorsNonempty i).image _
  cover := by
    change closure (Ω : Set (E d)) = ⋃ i, Z.home hd '' (R.mesh.T i).cell
    exact (congrArg closure (Z.image hd)).symm.trans (by
      rw [← (Z.home hd).image_closure,R.mesh.cover,Set.image_iUnion])
  aeDisjoint := by
    intro i j hij
    change volume ((Z.home hd '' (R.mesh.T i).cell) ∩ (Z.home hd '' (R.mesh.T j).cell)) = 0
    rw [← Set.image_inter (Z.home hd).injective]
    exact Host.lipschitzOn_image_null (Z.lipschitz hd).lipschitzOnWith (R.mesh.aeDisjoint hij)

theorem moved_face (i : Fin R.mesh.n) (s : Finset (Fin (d+1))) :
    (moved Z hd R).physicalFace i s = Z.home hd '' R.mesh.physicalFace i s := by
  rw [MappedMesh.physicalFace,MappedMesh.physicalFace,Set.image_image] <;> rfl

def movedRealization : FixedRealization Ω where
  mesh := moved Z hd R
  faceToFace := by
    intro i j hij
    obtain ⟨s,t,hs,ht⟩ := R.faceToFace i j hij
    refine ⟨s,t,?_,?_⟩
    · rw [moved_face,← hs,Set.image_inter (Z.home hd).injective] <;> rfl
    · rw [moved_face,← ht,Set.image_inter (Z.home hd).injective] <;> rfl
  compatible := by
    intro i j hij s t hs ht
    have he : ((moved Z hd R).T i).cell ∩ ((moved Z hd R).T j).cell =
        Z.home hd '' ((R.mesh.T i).cell ∩ (R.mesh.T j).cell) := by
      rw [Set.image_inter (Z.home hd).injective] <;> rfl
    rw [moved_face,he] at hs ht
    obtain ⟨A,hA,hf⟩ := R.compatible i j hij s t
      ((Z.home hd).injective.image_injective hs) ((Z.home hd).injective.image_injective ht)
    exact ⟨A,hA,fun _ hx => congrArg (Z.home hd) (hf hx)⟩
  boundaryFitted := by
    have he : Z.home hd '' frontier (Ω : Set (E d)) = frontier (Ω : Set (E d)) :=
      ((Z.home hd).image_frontier _).trans (congrArg frontier (Z.image hd))
    intro y hy
    rw [← he] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨i,s,hxi,hs⟩ := R.boundaryFitted x hx
    refine ⟨i,s,?_,?_⟩
    · rw [moved_face]
      exact mem_image_of_mem _ hxi
    · rw [moved_face,← he]
      exact image_mono hs
  chartBound := fun i => 2*R.chartBound i
  chartBiLipschitz := by
    intro i
    obtain ⟨hl,hm⟩ := R.chartBiLipschitz i
    refine ⟨mul_pos (by norm_num) hl,?_⟩
    intro x hx y hy
    let u := (R.mesh.T i).forward x
    let v := (R.mesh.T i).forward y
    obtain ⟨ha,hb⟩ := hm x hx y hy
    have h : dist u v ≤ 2*dist (Z.home hd u) (Z.home hd v) := by
      simpa using (Z.inverse_lipschitz hd).dist_le_mul (Z.home hd u) (Z.home hd v)
    constructor
    · rw [mul_comm (2:ℝ),← div_div]
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
        rw [mul_comm]; exact ha.trans h)
    · rw [mul_assoc]
      exact (show dist (Z.home hd u) (Z.home hd v) ≤ 2*dist u v by
        simpa using (Z.lipschitz hd).dist_le_mul u v).trans
          (mul_le_mul_of_nonneg_left hb (by norm_num))

def movedOrder (O : Order R.mesh) : Order (movedRealization Z hd R).mesh where
  rank := O.rank ∘ (Z.home hd).symm
  permutation := O.permutation
  strictMono := by
    intro i a b hab
    change O.rank ((Z.home hd).symm (Z.home hd (FixedChart.physicalVertex R.mesh i (O.permutation i a)))) <
      O.rank ((Z.home hd).symm (Z.home hd (FixedChart.physicalVertex R.mesh i (O.permutation i b))))
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
    exact O.strictMono i hab

end Image

namespace Layout

local instance finiteLabels (N : ℕ) (hN : 0 < N) :
    Fintype (OrderedGridCellLabel d N hN) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

theorem affine_strip (W : Layout P Q m C) (p : Fin W.R.mesh.n)
    (n : ℕ) (hn : 0 < n)
    (q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n)) :
    ∃ A : E d →ᵃ[ℝ] E d,
      EqOn (W.chart n ∘ (W.R.mesh.T p).forward) A
        (affineBasisHull (Grid.bases W.R.mesh W.O p (2^n) (pow_pos (by norm_num) n) q)) := by
  cases n with
  | zero => omega
  | succ n =>
    let N : ℕ := 2^(n+1)
    have hN : 0 < N := pow_pos (by norm_num) _
    let a : Grid.Index W.R.mesh W.O N hN :=
      ⟨p,basisTopIndex (Grid.bases W.R.mesh W.O p N hN)
        (macroGridBases_inter (orderedReferenceBasis W.R.mesh W.O p) N hN) q⟩
    let e := Grid.enumeration W.R.mesh W.O N hN
    have h := ProxyNodal.affine_on_ref (W.M (n+1)) (W.faces (n+1)) (W.compatible (n+1))
      (e a) (W.sample (n+1))
    refine ⟨ProxyNodal.referenceSecant (W.M (n+1)) (W.sample (n+1)) (e a),?_⟩
    change EqOn (W.chart (n+1) ∘ (Grid.cell W.R.mesh W.O N hN (e.symm (e a))).forward)
      (ProxyNodal.referenceSecant (W.M (n+1)) (W.sample (n+1)) (e a))
      (Grid.carrier W.R.mesh W.O N hN (e.symm (e a))) at h
    rw [Equiv.symm_apply_apply] at h
    have href : Grid.carrier W.R.mesh W.O N hN a =
        affineBasisHull (Grid.bases W.R.mesh W.O p N hN q) := by
      change simplicialTopCellHull (Grid.referenceMesh W.R.mesh W.O p N hN).complex
        (basisTopIndex (Grid.bases W.R.mesh W.O p N hN)
          (macroGridBases_inter (orderedReferenceBasis W.R.mesh W.O p) N hN) q) = _
      exact basisTopIndex_hull (Grid.bases W.R.mesh W.O p N hN)
        (macroGridBases_inter (orderedReferenceBasis W.R.mesh W.O p) N hN) q
    rw [href] at h
    exact h

theorem flatten (W : Layout P Q m C) (T : Tail P Q m (budget C)) (hC : 0 < C)
    (hd : 2 ≤ d) :
    ∃ R : FixedRealization Ω, ∃ O : Order R.mesh, AnnularCharts R O := by
  let A := W.prescription T hC
  let Z := A.change
  refine ⟨movedRealization Z hd W.R,movedOrder Z hd W.R W.O,?_⟩
  intro p
  rcases W.alignment p with hb|⟨j,hj,hf⟩
  · left
    refine ⟨ProxyNodal.referenceSecant W.R.mesh (W.sample 0) p,?_⟩
    intro x hx
    exact (A.changes hd (hb ((W.R.mesh.T p).mapsForward hx))).trans
      (ProxyNodal.assembly_on_ref _ W.R.faceToFace W.R.compatible p _ hx)
  right
  refine ⟨j,?_,?_⟩
  · intro x hx hx0
    have hz := hj x hx hx0
    change Z.home hd ((W.R.mesh.T p).forward (macroReferenceMap
      (orderedReferenceBasis W.R.mesh W.O p) x)) ∈ frontier (Ω : Set (E d))
    have hout := hz
    rw [Ω.isOpen.frontier_eq] at hout
    rw [Z.fixed hd hout.2]
    exact hz
  · intro n q hq
    have hn : 0 < n := by
      have hv := (q.val.1 j).isLt
      cases n with
      | zero =>
        change (q.val.1 j).val < 1 at hv
        omega
      | succ => omega
    obtain ⟨B,hB⟩ := W.affine_strip p n hn q
    exact ⟨B,fun _ hx => (A.changes hd (hf n q hq hx)).trans (hB hx)⟩

end Layout

/-- A cofinal collection of unflattened layouts suffices. The hierarchy
is existential because the alignment argument depends on its choice. -/
def HasLayouts (Ω : TopologicalSpace.Opens (E d)) : Prop :=
  ∃ P : FixedFlowHeight Ω, ∃ Q : SurfaceP1Hierarchy P.proxy,
    ∃ C : ℝ, 0 < C ∧ ∀ N, ∃ m, N ≤ m ∧ Nonempty (Layout P Q m C)

theorem from_layouts (hd : 2 ≤ d) (H : HasLayouts Ω) :
    ∃ R : FixedRealization Ω, ∃ O : Order R.mesh, AnnularCharts R O := by
  obtain ⟨P,Q,C,hC,hG⟩ := H
  have hp : 0 < budget C := by unfold budget; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (fine_tail hd P Q (budget C) hp)
  obtain ⟨m,hm,⟨W⟩⟩ := hG N
  exact W.flatten (hN m hm) hC hd

end RitzPk.Completion.Public.Annular
