import RitzPk.Completion.Core.CompleteNodalFaces
import RitzPk.Completion.Public.IntrinsicNodalGluing
import RitzPk.Completion.Core.PolynomialNodalBounds

/-!
# Geometry for compactly supported physical Lagrange interpolation

Only the cells meeting the given compact neighborhood must have affine
charts and controlled physical shape. A shared physical face is needed
only when the intersection itself meets the neighborhood.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.CompactInterpolation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric Filter Completion Completion.Public
open scoped Classical Topology Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A local shape and face condition. There is no hypothesis on the
parametrizations away from the indicated neighborhood. -/
structure LocalAffine (M : MappedMesh Ω) (K : Set (E d)) (κ : ℝ) : Prop where
  affine : ∀ i, ((M.T i).cell ∩ K).Nonempty → M.WholeMapAffine i
  shape : ∀ i, ((M.T i).cell ∩ K).Nonempty →
    0 < physicalInradius (M.T i).cell ∧ diam (M.T i).cell / physicalInradius (M.T i).cell ≤ κ
  faces : ∀ i j, i ≠ j → ((M.T i).cell ∩ (M.T j).cell ∩ K).Nonempty →
    ∃ s t : Finset (Fin (d+1)), (M.T i).cell ∩ (M.T j).cell = M.physicalFace i s ∧
      (M.T i).cell ∩ (M.T j).cell = M.physicalFace j t

theorem LocalAffine.of_faceToFace {M : MappedMesh Ω} {K : Set (E d)} {κ : ℝ}
    (ha : ∀ i, ((M.T i).cell ∩ K).Nonempty → M.WholeMapAffine i)
    (hs : ∀ i, ((M.T i).cell ∩ K).Nonempty →
      0 < physicalInradius (M.T i).cell ∧ diam (M.T i).cell / physicalInradius (M.T i).cell ≤ κ)
    (hf : M.FaceToFace) : LocalAffine M K κ :=
  ⟨ha, hs, fun i j hij _ => hf i j hij⟩

theorem LocalAffine.of_global {M : MappedMesh Ω} {K : Set (E d)} {κ : ℝ}
    (ha : ∀ i, ((M.T i).cell ∩ K).Nonempty → M.WholeMapAffine i)
    (hs : M.ShapeBound κ) (hf : M.FaceToFace) : LocalAffine M K κ :=
  LocalAffine.of_faceToFace ha (fun i _ => hs i) hf

/-- Every cell carrying a nonzero value is contained in the fixed neighborhood. -/
def Protected (M : MappedMesh Ω) (f : E d → ℝ) (K : Set (E d)) : Prop :=
  ∀ i, ∀ z ∈ (M.T i).cell, f z ≠ 0 → (M.T i).cell ⊆ K

theorem eventually_protected (f : E d → ℝ) (hf : HasCompactSupport f) (K : Set (E d))
    (hs : tsupport f ⊆ interior K) (M : ℕ → MappedMesh Ω)
    (hH : Tendsto (fun j => (M j).maxDiameter) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, Protected (M j) f K := by
  obtain ⟨δ,hδ,hδK⟩ := hf.isCompact.exists_cthickening_subset_open isOpen_interior hs
  filter_upwards [hH.eventually (ge_mem_nhds hδ)] with j hj
  intro i z hz hne x hx
  apply interior_subset
  apply hδK
  apply mem_cthickening_of_dist_le x z δ (tsupport f) (subset_closure hne)
  exact (dist_le_diam_of_mem ((M j).T i).compactCell.isBounded hx hz).trans
    ((IntrinsicHost.cell_diameter_le_maximum (M j) i).trans hj)

/-- Use the full physical degree-k barycentric lattice. -/
def lift (b : AffineBasis (Fin (d+1)) ℝ (E d)) (k : ℕ) (f : E d → ℝ) :
    totalDegreeSpace d k :=
  latticeLift b (fun a => f (latticeNode b a))

theorem lift_face (b c : AffineBasis (Fin (d+1)) ℝ (E d)) {k : ℕ} (hk : 1 ≤ k)
    (s t : Finset (Fin (d+1))) (f : E d → ℝ)
    (hface : convexHull ℝ (b '' (s : Set (Fin (d+1)))) =
      convexHull ℝ (c '' (t : Set (Fin (d+1))))) :
    EqOn (lift b k f).val (lift c k f).val (convexHull ℝ (b '' (s : Set (Fin (d+1))))) := by
  have hid : BijOn (AffineMap.id ℝ (E d))
      (convexHull ℝ (b '' (s : Set (Fin (d+1)))))
      (convexHull ℝ (c '' (t : Set (Fin (d+1))))) := by
    rw [← hface]
    exact ⟨fun _ hx => hx, fun _ _ _ _ h => h, fun x hx => ⟨x,hx,rfl⟩⟩
  exact FullMappedNodal.latticeLift_eqOn_affine_face b c hk s t
    (AffineMap.id ℝ (E d)) hid f f (fun _ _ => rfl)

/-- The polynomial is in physical coordinates. Off-reference values of
the original chart never enter this definition. -/
def piece (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ) (i : Fin M.n) : totalDegreeSpace d k :=
  if ha : M.WholeMapAffine i then lift (AvailableHost.physicalBasis M i ha) k f else 0

theorem piece_affine (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ) (i : Fin M.n)
    (ha : M.WholeMapAffine i) :
    piece M k f i = lift (AvailableHost.physicalBasis M i ha) k f := by
  simp only [piece,dif_pos ha]

theorem piece_nonaffine (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ) (i : Fin M.n)
    (ha : ¬ M.WholeMapAffine i) : piece M k f i = 0 := by
  simp only [piece,dif_neg ha]

variable {M : MappedMesh Ω} {k : ℕ} {f : E d → ℝ} {K : Set (E d)} {κ : ℝ}

theorem piece_zero_outside (hk : 1 ≤ k) (hs : Protected M f K)
    (i : Fin M.n) {x : E d} (hx : x ∈ (M.T i).cell) (hxK : x ∉ K) :
    (piece M k f i).val x = 0 := by
  by_cases ha : M.WholeMapAffine i
  · let b := AvailableHost.physicalBasis M i ha
    have hz : (fun a : BaryIndex d k => f (latticeNode b a)) = 0 := by
      funext a
      change f (latticeNode b a) = 0
      by_contra hne
      have hmem : latticeNode b a ∈ (M.T i).cell := by
        rw [← AvailableHost.physicalBasis_hull M i ha]
        exact latticeNode_mem b hk a
      exact hxK (hs i _ hmem hne hx)
    rw [piece_affine M k f i ha]
    change (latticeLift b (fun a : BaryIndex d k => f (latticeNode b a))).val x = 0
    rw [hz,map_zero]
    rfl
  · rw [piece_nonaffine M k f i ha]
    rfl

theorem pieces_agree (hk : 1 ≤ k) (hl : LocalAffine M K κ) (hs : Protected M f K)
    (i j : Fin M.n) {x : E d} (hi : x ∈ (M.T i).cell) (hj : x ∈ (M.T j).cell) :
    (piece M k f i).val x = (piece M k f j).val x := by
  by_cases hxK : x ∈ K
  · by_cases hij : i = j
    · subst j
      rfl
    obtain ⟨s,t,hsi,htj⟩ := hl.faces i j hij ⟨x,⟨hi,hj⟩,hxK⟩
    have hai := hl.affine i ⟨x,hi,hxK⟩
    have haj := hl.affine j ⟨x,hj,hxK⟩
    rw [piece_affine M k f i hai,piece_affine M k f j haj]
    apply lift_face _ _ hk s t f
    · rw [AvailableHost.physicalBasis_face,AvailableHost.physicalBasis_face]
      exact hsi.symm.trans htj
    · rw [AvailableHost.physicalBasis_face,← hsi]
      exact ⟨hi,hj⟩
  · rw [piece_zero_outside hk hs i hi hxK,piece_zero_outside hk hs j hj hxK]

end RitzPk.CompactInterpolation
