import RitzPk.StationaryNormalPoint

/-! Assemble the actual outward field from stationary piece normals on the
complement of an arbitrary designated closed set of the ambient space. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.StationaryNormal
open Set RitzMain.Analysis.Sobolev Completion Completion.Geometry
open scoped Classical

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- On the relative complement of the prescribed set, a finite closed cover
allows the agreeing normals to define a continuous field. Nothing is imposed
on its values on the selected set or away from the frontier. -/
theorem data_of_agreement (P : BoundaryPresentation Ω q) (N : ClosedOriginalPieceNormals P)
    (S : Set (E d)) (hclosed : IsClosed S)
    (hagree : ∀ i j x, x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i) →
      x ∈ P.realization.mesh.physicalFace (P.cell j) (P.face j) →
      x ∉ S → N.normal i x = N.normal j x) :
    ∃ H : MixedJoinNormalData P, H.selected = S ∧ H.piece = N := by
  let B := fun i => P.realization.mesh.physicalFace (P.cell i) (P.face i)
  let n : E d → E d := fun x =>
    if h : ∃ i, x ∈ B i then N.normal h.choose x else 0
  have heq : ∀ i x, x ∈ B i → x ∉ S → N.normal i x = n x := by
    intro i x hxi hxS
    have h : ∃ j, x ∈ B j := ⟨i,hxi⟩
    rw [show n x = N.normal h.choose x by unfold n; rw [dif_pos h]]
    exact hagree i _ x hxi h.choose_spec hxS
  let A := frontier (Ω : Set (E d)) \ S
  let C := fun i => (Subtype.val : A → E d) ⁻¹' B i
  have hcov : ⋃ i, C i = univ := by
    refine eq_univ_of_forall ?_
    intro x
    have hx := x.property.1
    rw [← P.cover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi⟩
  have hc : ContinuousOn n A := by
    rw [continuousOn_iff_continuous_restrict]
    apply (locallyFinite_of_finite C).continuous hcov
    · intro i
      exact (MixedJoinNormalData.originalFace_isCompact (P := P) i).isClosed.preimage
        continuous_subtype_val
    · intro i
      have hn : ContinuousOn (fun z : A => N.normal i z) (C i) :=
        (N.continuous i).comp continuous_subtype_val.continuousOn (fun _ h => h)
      exact hn.congr fun z hz => (heq i z hz z.property.2).symm
  exact ⟨⟨S,hclosed,N,n,heq,hc⟩,rfl,rfl⟩

/-- Frontier stationarity forces the oriented normals of all incident pieces
to coincide. The supplied piece fields and the prescribed set are retained. -/
theorem exists_data (P : BoundaryPresentation Ω q) (N : ClosedOriginalPieceNormals P)
    (S : Set (E d)) (hclosed : IsClosed S)
    (hstat : ∀ i x, x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i) →
      x ∉ S → HasFDerivWithinAt (fun y => inner ℝ (N.normal i x) y)
        (0 : E d →L[ℝ] ℝ) (frontier (Ω : Set (E d))) x) :
    ∃ H : MixedJoinNormalData P, H.selected = S ∧ H.piece = N := by
  apply data_of_agreement P N S hclosed
  intro i j x hxi hxj hxS
  exact agree_at P N i j x hxi hxj (hstat i x hxi hxS) (hstat j x hxj hxS)

/-- The assembled field is a classical outward normal in the actual
local defining-function sense at every unselected boundary point. -/
theorem exists_outward (hd : 2 ≤ d) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (N : ClosedOriginalPieceNormals P)
    (S : Set (E d)) (hclosed : IsClosed S)
    (hstat : ∀ i x, x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i) →
      x ∉ S → HasFDerivWithinAt (fun y => inner ℝ (N.normal i x) y)
        (0 : E d →L[ℝ] ℝ) (frontier (Ω : Set (E d))) x) :
    ∃ n : E d → E d, ContinuousOn n (frontier (Ω : Set (E d)) \ S) ∧
      (∀ x ∈ frontier (Ω : Set (E d)) \ S, IsOutwardNormal Ω x (n x)) ∧
      ∀ i x, x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i) →
        x ∉ S → N.normal i x = n x := by
  obtain ⟨H,rfl,rfl⟩ := exists_data P N S hclosed hstat
  exact ⟨H.normal,H.normalContinuous,H.normalValid hd hq,H.agrees⟩

end RitzPk.StationaryNormal
