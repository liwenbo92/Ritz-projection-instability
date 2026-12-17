import RitzPk.Completion.HighDim.PacketRoutingData
import RitzPk.Completion.Core.SkeletonThickening

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set Metric MeasureTheory RitzMain.Analysis.Sobolev
open RitzPk.Completion.RoutingNeighborhoods
open scoped Topology

section TopologicalTransport
variable {X : Type*} [TopologicalSpace X]

/-- Fixing every point of a boundary carrier preserves the entire contact,
including edges and lower-dimensional corners. -/
theorem image_inter_fixed_set (F : X ≃ₜ X) (A B : Set X)
    (hfix : ∀ x ∈ B, F x=x) : (F '' A) ∩ B=A ∩ B := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,hyx⟩,hxB⟩
    have hy_eq : y=x := F.injective (hyx.trans (hfix x hxB).symm)
    exact ⟨by simpa only [hy_eq] using hy,hxB⟩
  · rintro ⟨hxA,hxB⟩
    exact ⟨⟨x,hxA,hfix x hxB⟩,hxB⟩

theorem closure_image_contact_fixed (F : X ≃ₜ X) (U B : Set X)
    (hfix : ∀ x ∈ B, F x=x) :
    closure (F '' U) ∩ B=closure U ∩ B := by
  rw [← F.image_closure]
  exact image_inter_fixed_set F (closure U) B hfix

theorem image_set_eq_of_fixed_complement (F : X ≃ₜ X) (U : Set X)
    (hfix : ∀ x, x ∉ U → F x=x) : F '' U=U := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_contra hFx
    have he : x=F x := F.injective (hfix (F x) hFx).symm
    exact hFx (he ▸ hx)
  · intro hy
    refine ⟨F.symm y,?_,F.apply_symm_apply y⟩
    by_contra hx
    have he : F.symm y=y := (hfix (F.symm y) hx).symm.trans (F.apply_symm_apply y)
    exact hx (he.symm ▸ hy)

/-- A homeomorphism preserves regular openness of the same actual region. -/
theorem regularOpen_image (F : X ≃ₜ X) (U : Set X)
    (hU : interior (closure U)=U) :
    interior (closure (F '' U))=F '' U := by
  rw [← F.image_closure,← F.image_interior,hU]

/-- The regular-closed carrier is transported together with its open set. -/
theorem carrier_image_of_closure (F : X ≃ₜ X) (U C : Set X)
    (hC : closure U=C) : closure (F '' U)=F '' C := by
  rw [← F.image_closure,hC]

end TopologicalTransport

namespace RoutedNetworks
variable {d k : ℕ} {p : PacketParameters d k} {P : PacketGeometry p}
  (R : RoutedNetworks p P)

/-- Compactness follows from the actual bounded parent; no finite mesh is
needed for the small-shear separation budget. -/
theorem region_closure_compact (a : Fin 3) :
    IsCompact (closure (R.region a : Set (E d))) := by
  have hsub : (R.region a : Set (E d)) ⊆ (P.parent : Set (E d)) := by
    intro x hx
    have hf : x ∈ (P.frame : Set (E d)) := R.regionSubset a hx
    rw [P.frame_eq] at hf
    exact hf.1
  exact (P.parentBounded.subset hsub).isCompact_closure

private theorem packet_projection_continuous : Continuous p.tangentialProjection := by
  let L : E d →ₗ[ℝ] E (d-1) :=
    { toFun := p.tangentialProjection
      map_add' x y := by ext i; rfl
      map_smul' c x := by ext i; rfl }
  exact L.toContinuousLinearMap.continuous

def projectedClosure (a : Fin 3) : Set (E (d-1)) :=
  p.tangentialProjection '' closure (R.region a : Set (E d))

theorem projectedClosure_compact (a : Fin 3) : IsCompact (R.projectedClosure a) :=
  (R.region_closure_compact a).image (packet_projection_continuous (p := p))

/-- One positive radius protects all three closed projected carriers.
The radius is selected before the deformation vector is chosen. -/
theorem projection_separation_budget :
    ∃ δ > 0, Pairwise (fun a b : Fin 3 =>
      Disjoint (cthickening δ (R.projectedClosure a))
        (cthickening δ (R.projectedClosure b))) :=
  finite_common_cthickening R.projectedClosure R.projectedClosure_compact R.projectedDisjoint

/-- A bound on every point of the original closure gives containment of
the complete transported projected closure in the selected thickening. -/
theorem projected_closure_image_subset (F : E d ≃ₜ E d) (δ : ℝ)
    (hmotion : ∀ a x, x ∈ closure (R.region a : Set (E d)) →
      dist (p.tangentialProjection (F x)) (p.tangentialProjection x) ≤ δ)
    (a : Fin 3) :
    p.tangentialProjection '' closure (F '' (R.region a : Set (E d))) ⊆
      cthickening δ (R.projectedClosure a) := by
  rw [← F.image_closure]
  rintro z ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact mem_cthickening_of_dist_le (p.tangentialProjection (F x))
    (p.tangentialProjection x) δ (R.projectedClosure a) ⟨x,hx,rfl⟩ (hmotion a x hx)

/-- The complete original routed-network record is rebuilt on image
regions. This theorem does not assume the image regions already satisfy
any of its fields. Boundary fixation is pointwise on the whole root and
child boundaries, not merely on vertices or selected ports. -/
def transport (F : E d ≃ₜ E d) (δ : ℝ)
    (hsep : Pairwise (fun a b : Fin 3 =>
      Disjoint (cthickening δ (R.projectedClosure a))
        (cthickening δ (R.projectedClosure b))))
    (hmotion : ∀ a x, x ∈ closure (R.region a : Set (E d)) →
      dist (p.tangentialProjection (F x)) (p.tangentialProjection x) ≤ δ)
    (hframe : MapsTo F (P.frame : Set (E d)) (P.frame : Set (E d)))
    (hnormal : ∀ x, p.normalCoordinate (F x)=p.normalCoordinate x)
    (hboundary : ∀ x,
      x ∈ frontier (P.parent : Set (E d)) ∪
        ⋃ j, (P.child j).apply '' frontier (P.parent : Set (E d)) → F x=x) :
    RoutedNetworks p P := by
  let U : Fin 3 → TopologicalSpace.Opens (E d) := fun a =>
    ⟨F '' (R.region a : Set (E d)),F.isOpenMap _ (R.region a).isOpen⟩
  have hconn (a : Fin 3) : IsConnected (U a : Set (E d)) :=
    (R.connected a).image F F.continuous.continuousOn
  refine {
    slabWidth := R.slabWidth
    slabWidth_pos := R.slabWidth_pos
    slabWidth_small := R.slabWidth_small
    region := U
    regionSubset := ?_
    connected := hconn
    positiveVolume := fun a => (U a).isOpen.measure_pos volume (hconn a).1
    projectedDisjoint := ?_
    slab := ?_
    rootContacts := ?_
    childContacts := ?_ }
  · intro a x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact hframe (R.regionSubset a hy)
  · intro a b hab
    exact (hsep hab).mono (R.projected_closure_image_subset F δ hmotion a)
      (R.projected_closure_image_subset F δ hmotion b)
  · intro a x hx
    change x ∈ closure (F '' (R.region a : Set (E d))) at hx
    rw [← F.image_closure] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [hnormal]
    exact R.slab a y hy
  · intro a
    change closure (F '' (R.region a : Set (E d))) ∩ frontier (P.parent : Set (E d))=_
    rw [closure_image_contact_fixed F _ _ (fun x hx => hboundary x (Or.inl hx))]
    exact R.rootContacts a
  · intro a j
    change closure (F '' (R.region a : Set (E d))) ∩
      ((P.child j).apply '' frontier (P.parent : Set (E d)))=_
    rw [closure_image_contact_fixed F _ _
      (fun x hx => hboundary x (Or.inr (mem_iUnion.mpr ⟨j,hx⟩)))]
    exact R.childContacts a j

/-- The strengthened constructor retains the actual image identity and
same slab width; later meshing can use precisely this chosen witness. -/
theorem transport_exists_with_regions :
    ∃ δ > 0, ∀ (F : E d ≃ₜ E d),
      (∀ a x, x ∈ closure (R.region a : Set (E d)) →
        dist (p.tangentialProjection (F x)) (p.tangentialProjection x) ≤ δ) →
      MapsTo F (P.frame : Set (E d)) (P.frame : Set (E d)) →
      (∀ x, p.normalCoordinate (F x)=p.normalCoordinate x) →
      (∀ x, x ∈ frontier (P.parent : Set (E d)) ∪
        ⋃ j, (P.child j).apply '' frontier (P.parent : Set (E d)) → F x=x) →
      ∃ S : RoutedNetworks p P, S.slabWidth=R.slabWidth ∧
        ∀ a, (S.region a : Set (E d))=F '' (R.region a : Set (E d)) := by
  obtain ⟨δ,hδ,hsep⟩ := R.projection_separation_budget
  refine ⟨δ,hδ,?_⟩
  intro F hmotion hframe hnormal hboundary
  exact ⟨R.transport F δ hsep hmotion hframe hnormal hboundary,rfl,fun _ => rfl⟩

/-- Regular openness survives on the exact selected image witness. -/
theorem transport_regularOpen (F : E d ≃ₜ E d) (S : RoutedNetworks p P)
    (himage : ∀ a, (S.region a : Set (E d))=F '' (R.region a : Set (E d)))
    (hregular : ∀ a, interior (closure (R.region a : Set (E d)))=
      (R.region a : Set (E d))) (a : Fin 3) :
    interior (closure (S.region a : Set (E d)))=(S.region a : Set (E d)) := by
  rw [himage a]
  exact regularOpen_image F _ (hregular a)

/-- Every genuine open entrance junction remains a positive-volume open
junction under this map. No volume preservation is assumed. -/
theorem transported_junction_positive (F : E d ≃ₜ E d) (a : Fin 3)
    (U : Set (E d)) (hU : IsOpen U)
    (hmeet : ((R.region a : Set (E d)) ∩ U).Nonempty) :
    0 < volume ((F '' (R.region a : Set (E d))) ∩ (F '' U)) := by
  have hopen := (F.isOpenMap _ (R.region a).isOpen).inter (F.isOpenMap _ hU)
  apply hopen.measure_pos volume
  obtain ⟨x,hx,hU⟩ := hmeet
  exact ⟨F x,⟨x,hx,rfl⟩,⟨x,hU,rfl⟩⟩

end RoutedNetworks
end RitzPk.Completion.HighDim
