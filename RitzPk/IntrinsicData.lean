import RitzPk.Completion.Public.IntrinsicBranches
import RitzPk.Completion.Core.ExceptionalClusterNodalBounds
import RitzPk.Completion.Public.ShrinkingBallApproximation

/-!
# Density on intrinsic partitions with incompatible face coordinates

Only the physical face sets have to form a simplicial partition. The
exceptional-cluster variant will also specify vertex incidence. We do
not require agreement of the two parameterizations on a shared face.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure Frame (Ω : TopologicalSpace.Opens (E d)) where
  mesh : MappedMesh Ω
  faceToFace : mesh.FaceToFace
  chartBound : Fin mesh.n → ℝ
  chartBiLipschitz : ∀ i, ClosedCellBiLipschitz (mesh.T i) (chartBound i)
  dim : 2 ≤ d

def fromPartition (hd : 2 ≤ d) (P : IntrinsicPartition Ω) (h : P.mesh.FaceToFace) : Frame Ω :=
  ⟨P.mesh,h,fun i => (P.chartBiLipschitz i).choose,
    fun i => (P.chartBiLipschitz i).choose_spec,hd⟩

structure Sequence (Ω : TopologicalSpace.Opens (E d)) where
  realization : ℕ → Frame Ω
  shape : ℝ
  shape_pos : 0 < shape
  shapes : ∀ j, (realization j).mesh.ShapeBound shape

/-- Physical vertex incidence is separate from compatibility of charts.
Only incidence at a bad cell is needed. -/
def Vertices (M : MappedMesh Ω) : Prop :=
  ∀ b : BadCell M, ∀ i a, physicalVertex M i a ∈ (M.T b.val).cell →
    ∃ t, physicalVertex M i a = physicalVertex M b.val t

/-- A value prescribed at every physical vertex in a closed bad cell,
even if listed by a different cell. -/
def FlatOnBad (M : MappedMesh Ω) (g : E d → ℝ) : Prop :=
  ∀ b : BadCell M, ∃ c : ℝ, ∀ i a, physicalVertex M i a ∈ (M.T b.val).cell →
    g (physicalVertex M i a) = c

theorem assigned_flat (M : MappedMesh Ω) (hv : Vertices M) (f : E d → ℝ) :
    FlatOnBad M (ExceptionalClusterNodal.assigned M f) := by
  intro b
  refine ⟨f (point M b),?_⟩
  intro i a hx
  obtain ⟨t,he⟩ := hv b i a hx
  rw [he]
  exact ExceptionalClusterNodal.assigned_bad_vertex M f b t

theorem face_value (M : MappedMesh Ω) (f : E d → ℝ)
    (i : Fin M.n) (s : Finset (Fin (d+1))) {c : ℝ}
    (h : ∀ a ∈ s, f (physicalVertex M i a) = c)
    {x : E d} (hx : x ∈ M.physicalFace i s) : piece M f i x = c := by
  have hep : EqOn (referencePiece M f i) (AffineMap.const ℝ (E d) c)
      (M.referenceFace i s) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨a,ha,rfl⟩
    rw [referencePiece_vertex,AffineMap.const_apply,h a ha]
  obtain ⟨z,hz,rfl⟩ := hx
  rw [piece,Function.comp_apply,(M.T i).leftInverse (referenceFace_subset M i s hz)]
  exact hep hz

theorem meets_flat (R : Frame Ω) (f : E d → ℝ) (hb : FlatOnBad R.mesh f)
    (i : Fin R.mesh.n) (b : BadCell R.mesh) (h : i ≠ b.val)
    {x : E d} (hi : x ∈ (R.mesh.T i).cell) (hj : x ∈ (R.mesh.T b.val).cell) :
    piece R.mesh f i x = piece R.mesh f b.val x := by
  obtain ⟨s,t,hs,ht⟩ := R.faceToFace i b.val h
  obtain ⟨c,hc⟩ := hb b
  have hs' : x ∈ R.mesh.physicalFace i s := hs ▸ ⟨hi,hj⟩
  have ht' : x ∈ R.mesh.physicalFace b.val t := ht ▸ ⟨hi,hj⟩
  trans c
  · apply face_value _ _ _ s _ hs'
    intro a ha
    apply hc
    have hz : physicalVertex R.mesh i a ∈ R.mesh.physicalFace i s :=
      ⟨R.mesh.vertices i a,subset_convexHull ℝ _ (mem_image_of_mem _ ha),rfl⟩
    rw [← hs] at hz
    exact hz.2
  · exact (face_value _ _ _ t
      (fun a _ => hc b.val a (physicalVertex_mem _ _ a)) ht').symm

theorem agree (R : Frame Ω) (f : E d → ℝ) (hb : FlatOnBad R.mesh f)
    (i j : Fin R.mesh.n) {x : E d}
    (hi : x ∈ (R.mesh.T i).cell) (hj : x ∈ (R.mesh.T j).cell) :
    piece R.mesh f i x = piece R.mesh f j x := by
  by_cases h : i = j
  · subst j
    rfl
  by_cases hi' : R.mesh.WholeMapAffine i
  · by_cases hj' : R.mesh.WholeMapAffine j
    · rw [piece_eq_physical R.mesh f i hi' hi,piece_eq_physical R.mesh f j hj' hj]
      obtain ⟨s,t,hs,ht⟩ := R.faceToFace i j h
      have hfaces : convexHull ℝ (AvailableHost.physicalBasis R.mesh i hi' ''
            (s : Set (Fin (d+1)))) =
          convexHull ℝ (AvailableHost.physicalBasis R.mesh j hj' ''
            (t : Set (Fin (d+1)))) := by
        rw [AvailableHost.physicalBasis_face,AvailableHost.physicalBasis_face]
        exact hs.symm.trans ht
      rw [IntrinsicNodal.piece_of_affine R.mesh f i hi',IntrinsicNodal.piece_of_affine R.mesh f j hj']
      apply IntrinsicNodal.nodal_eqOn_equal_faces _ _ f s t hfaces
      rw [AvailableHost.physicalBasis_face,← hs]
      exact ⟨hi,hj⟩
    · exact meets_flat R f hb i ⟨j,hj'⟩ h hi hj
  · exact (meets_flat R f hb j ⟨i,hi'⟩ (Ne.symm h) hj hi).symm

theorem on_cell (R : Frame Ω) (f : E d → ℝ) (hb : FlatOnBad R.mesh f)
    (i : Fin R.mesh.n) : EqOn (interpolant R.mesh f) (piece R.mesh f i)
      (R.mesh.T i).cell := by
  intro x hx
  unfold interpolant
  split_ifs with h
  · exact agree R f hb h.choose i h.choose_spec hx
  · exact (h ⟨i,hx⟩).elim

end RitzPk.Completion.IntrinsicApproximation
