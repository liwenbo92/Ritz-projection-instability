import RitzPk.Completion.Geometry.ReturnTransport
import RitzPk.Completion.Geometry.ReturnOrder
import RitzPk.Completion.Geometry.HybridConformity

/-! Return from the local complexes to the literal indices of a global
subdivision. The parent and the insertion slots are located on this mesh. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PersistentReference.ReturnTransport
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set
open scoped Classical
local instance (priority := high) returnIndicesDecEq {d : ℕ} : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

variable {d N : ℕ} {hN : 0 < N} {D : TopologicalSpace.Opens (E d)}
  {R : FixedRealization D} {O : PersistentReference.Order R.mesh}
  (G : Hybrid.Filling R.mesh O N hN)
  {i : Fin R.mesh.n} {K : Transition.Mesh d}
  (he : G.complex i = push (orderedReferenceBasis R.mesh O i) K)

abbrev subgrid (R : FixedRealization D) {O : PersistentReference.Order R.mesh}
    (G : Hybrid.Filling R.mesh O N hN) := Hybrid.rawFixedSubdivision R G

def index (t : Finset (Transition.Point d)) (ht : t ∈ K.faces) (hc : t.card = d+1)
    (h : G.complex i = push (orderedReferenceBasis R.mesh O i) K) :
    Fin (subgrid R G).mesh.n :=
  Hybrid.enumeration G (Hybrid.indexOf G i h
    ⟨t.image (macroReferenceMap (orderedReferenceBasis R.mesh O i)),
     simplicialComplexAffineImage_image_face K _ (macroReferenceMap_injective _) ht,
     (Finset.card_image_of_injective _ (macroReferenceMap_injective _)).trans hc⟩)

variable {t : Finset (Transition.Point d)} (ht : t ∈ K.faces) (hc : t.card = d+1)

theorem index_parent :
    (subgrid R G).parent (index (R := R) G t ht hc he) = i := by
  unfold index
  unfold subgrid
  rw [Hybrid.rawFixedSubdivision_parent] <;> rfl

theorem index_range :
    range ((subgrid R G).mesh.vertices (index (R := R) G t ht hc he)) =
      macroReferenceMap (orderedReferenceBasis R.mesh O i) '' (t : Set (Transition.Point d)) := by
  unfold index
  change range ((Hybrid.rawMesh R G).vertices (Hybrid.enumeration G _)) = _
  rw [Hybrid.raw_range]
  change (↑(t.image (macroReferenceMap (orderedReferenceBasis R.mesh O i))) : Set (E d)) = _
  rw [Finset.coe_image]

theorem index_ne {u : Finset (Transition.Point d)} (hu : u ∈ K.faces)
    (hcu : u.card = d+1) (hne : t ≠ u) :
    index (R := R) G t ht hc he ≠ index (R := R) G u hu hcu he := by
  intro h
  have hr := index_range (R := R) G he ht hc
  rw [h,index_range (R := R) G he hu hcu] at hr
  have hi := macroReferenceMap_injective (orderedReferenceBasis R.mesh O i)
  apply hne
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := hr.symm.subset (mem_image_of_mem _ hx)
    exact hi eq ▸ hy
  · intro hx
    obtain ⟨y,hy,eq⟩ := hr.subset (mem_image_of_mem _ hx)
    exact hi eq ▸ hy

/-- Any particular protected simplex has its intended ordered basis. -/
theorem slot_chain {a : ℕ} (v : Transition.Addr d a) (σ : Transition.Order d)
    (hs : t = basisCellVertices (Transition.basis v σ)) :
    orderedReferenceBasis (subgrid R G).mesh (ReturnOrder.order O (subgrid R G))
        (index (R := R) G t ht hc he) =
      macroGridCellBasis (orderedReferenceBasis R.mesh O i) (2^a)
        (Transition.count_pos a) v σ := by
  have h := index_range (R := R) G he ht hc
  have ht' : (t : Set (Transition.Point d)) = range (Transition.basis v σ) := by
    rw [hs,coe_basisCellVertices]
  rw [ht'] at h
  have hr : range ((subgrid R G).mesh.vertices (index (R := R) G t ht hc he)) =
      range (macroGridCellBasis (orderedReferenceBasis R.mesh O
        ((subgrid R G).parent (index (R := R) G t ht hc he))) (2^a) (Transition.count_pos a) v σ) := by
    rw [index_parent,macroGridCellBasis_range]
    exact h
  have hchain := ReturnOrder.chain O (subgrid R G) (index (R := R) G t ht hc he) (2^a)
    (Transition.count_pos a) v σ hr
  rw [index_parent] at hchain
  exact hchain

include he in
/-- Every actual local cell is the affine image of a full face of K. -/
theorem active_cell (j : Fin (subgrid R G).mesh.n)
    (hj : (subgrid R G).parent j = i) :
    ∃ u ∈ K.faces, u.card = d+1 ∧ ((subgrid R G).mesh.T j).refCell =
      macroReferenceMap (orderedReferenceBasis R.mesh O i) '' convexHull ℝ (u : Set _) := by
  obtain ⟨p,rfl⟩ := (Hybrid.enumeration G).surjective j
  change Hybrid.rawParent R G (Hybrid.enumeration G p) = i at hj
  rw [Hybrid.raw_parent] at hj
  subst i
  have hfaces := congrArg
    (fun C : _root_.Geometry.SimplicialComplex ℝ (E d) => C.faces) he
  have ht := hfaces.subset p.2.property.1
  obtain ⟨u,hu,eq⟩ := (simplicialComplexAffineImage_mem_faces K _
    (macroReferenceMap_injective (orderedReferenceBasis R.mesh O p.1)) p.2.val).mp ht
  have hc := p.2.property.2
  rw [eq,Finset.card_image_of_injective _ (macroReferenceMap_injective _)] at hc
  refine ⟨u,hu,hc,?_⟩
  change ((Hybrid.rawMesh R G).T (Hybrid.enumeration G p)).refCell = _
  rw [Hybrid.raw_carrier]
  change convexHull ℝ (p.2.val : Set (E d)) = _
  rw [eq,convexHull_finset_affineImage]

theorem exterior_basis (j : Fin (subgrid R G).mesh.n)
    (hj : G.complex ((subgrid R G).parent j) =
      macroGridComplex (orderedReferenceBasis R.mesh O ((subgrid R G).parent j)) N hN) :
    ∃ (v : Fin d → Fin N) (σ : Equiv.Perm (Fin d)),
      orderedReferenceBasis (subgrid R G).mesh (ReturnOrder.order O (subgrid R G)) j =
        macroGridCellBasis (orderedReferenceBasis R.mesh O ((subgrid R G).parent j)) N hN v σ := by
  obtain ⟨p,rfl⟩ := (Hybrid.enumeration G).surjective j
  have hp : (subgrid R G).parent (Hybrid.enumeration G p) = p.1 :=
    Hybrid.raw_parent R G p
  rw [hp] at hj
  obtain ⟨q,hq⟩ := Hybrid.exterior_label G p hj
  refine ⟨q.val.1,q.val.2,ReturnOrder.chain O (subgrid R G) _ N hN _ _ ?_⟩
  rw [hp]
  exact (Hybrid.raw_range R G p).trans ((Hybrid.fineBasis_range G p).symm.trans hq)

end RitzPk.Completion.Geometry.PersistentReference.ReturnTransport
