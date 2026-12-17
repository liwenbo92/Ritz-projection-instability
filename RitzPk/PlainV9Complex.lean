import RitzPk.PlainV9Basis
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Plain
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} [NeZero d]
open Completion.Geometry
open GaugeLevel PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {X : Base Ω} {K : ℝ≥0}
variable {U : FixedRealization (innerDomain X.B)} {Y : Stage U 1}

open RitzMain.Geometry.OrderedRefinement
variable {P : MappedMesh Ω}
structure Charts (P : MappedMesh Ω) where
  e : Fin P.n → E d ≃ᵃ[ℝ] E d
  eq : ∀ i, (P.T i).forward = e i

namespace Charts
section
omit [NeZero d]
variable (h : Charts P)
def basis (h : Charts P) (i : Fin P.n) :=
  Host.lowShellAffineBasis (FixedChart.referenceBasis P i) (h.e i)

theorem hull (i : Fin P.n) :
    (P.T i).cell = basisHull h.basis i := by
  change _ = affineBasisHull (Host.lowShellAffineBasis _ _)
  rw [Host.lowShellAffineBasis_hull,FixedChart.referenceBasis_hull,← h.eq,FixedChart.forward_image]

theorem face (i : Fin P.n) (s : Finset (Fin (d+1))) :
    P.physicalFace i s = convexHull ℝ (h.basis i '' (s : Set (Fin (d+1)))) := by
  rw [MappedMesh.physicalFace,h.eq]
  change (h.e i).toAffineMap '' convexHull ℝ (FixedChart.referenceBasis P i '' _) = _
  rw [AffineMap.image_convexHull,image_image]
  rfl

theorem intersection (hf : P.FaceToFace) (i j : Fin P.n) :
    basisHull (h.basis) i ∩ basisHull (h.basis) j =
      convexHull ℝ (range (h.basis i) ∩ range (h.basis j)) := by
  by_cases e : i = j
  · subst j
    rw [inter_self,inter_self]
    rfl
  let b := h.basis
  apply Subset.antisymm
  · obtain ⟨s,t,hs,ht⟩ := hf i j e
    rw [h.face] at hs ht
    rw [← h.hull,← h.hull,hs]
    apply convexHull_mono
    rintro _ ⟨a,ha,rfl⟩
    have he := AvailableHost.basis_vertex_extreme_in_face (b i) s a ha
    rw [hs.symm.trans ht] at he
    obtain ⟨v,_,hv⟩ := extremePoints_convexHull_subset he
    exact ⟨mem_range_self a,v,hv⟩
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

def fitted (hf : P.FaceToFace) (hb : P.BoundaryFitted) :
    BoundaryFittedMesh Ω where
  complex := (basisUnionMesh (h.basis) (h.intersection hf)).complex
  finite_faces := (basisUnionMesh _ (h.intersection hf)).finite_faces
  carrier_eq := by
    refine (simplicialComplexFromBases_space _ (h.intersection hf)).trans ?_
    rw [P.cover]
    exact iUnion_congr fun i => (h.hull i).symm
  interior_fit := by
    intro s
    obtain ⟨i,rfl⟩ := basisTopIndex_surj _ (h.intersection hf) s
    rw [basisTopIndex_hull,← h.hull]
    exact P.interiorsFit i
  boundary_fit := by
    intro x hx
    obtain ⟨i,s,hi,hs⟩ := hb x hx
    let b := h.basis i
    let T := s.image b
    have he : (T : Set (E d)) = b '' (s : Set (Fin (d+1))) := by ext y; simp [T]
    have heq : convexHull ℝ (T : Set (E d)) = P.physicalFace i s := by rw [he,h.face]
    have hxT := heq.symm ▸ hi
    have hn : T.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hxT
      simp at hxT
    refine ⟨T,(simplicialComplexFromBases_mem_faces _ (h.intersection hf) _).mpr
      ⟨hn,i,?_⟩,hxT,heq.symm ▸ hs⟩
    rw [he]
    exact image_subset_range _ _

theorem cells (hf : P.FaceToFace) (hb : P.BoundaryFitted) :
    SameTopCells P (h.fitted hf hb) := by
  let q := basisTopIndex _ (h.intersection hf)
  have hh (i : Fin P.n) :
      simplicialTopCellHull (h.fitted hf hb).complex (q i) = (P.T i).cell :=
    (basisTopIndex_hull _ (h.intersection hf) i).trans (h.hull i).symm
  apply Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact ⟨q i,hh i⟩
  · rintro _ ⟨s,rfl⟩
    obtain ⟨i,rfl⟩ := basisTopIndex_surj _ (h.intersection hf) s
    exact ⟨i,(hh i).symm⟩
end
end Charts

def charts (Y : Stage U 1) : Charts Y.mesh where
  e i := (is_affine Y i).choose
  eq i := (is_affine Y i).choose_spec

def core (Y : Stage U 1) := (charts Y).fitted Y.conforms.1 Y.conforms.2.2

theorem same (Y : Stage U 1) : SameTopCells Y.mesh (core Y) :=
  (charts Y).cells Y.conforms.1 Y.conforms.2.2

end RitzPk.FitV9.Tube.Plain
end
