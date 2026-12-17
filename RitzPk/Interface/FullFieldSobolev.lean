import RitzPk.Interface.BoundaryH01
import RitzPk.Interface.PatchEnergy

/-!
An actual Dirichlet-space equivalence on an explicit convex open patch.

The open domain is literally the interior of the finite compact convex
cell union. Each cell has nonempty ambient interior. The target consists
of every matched polynomial tuple whose values vanish on the whole actual
frontier, including all face and interior polynomial modes.

The reverse welding argument supplies zero values first on the open
exterior. Continuity then extends those zero values to its closure; the
actual convex-interior domain hypothesis identifies the needed frontier
points. The assembly direction constructs H01 membership in BoundaryH01
from its polynomial tuple; it does not take that membership as a premise.
The requested equivalence is constructed from these two directions.
The exact energy identity additionally requires actual AE disjoint cells.
This does not identify the free local space with a zero-boundary space.

Source-written continuation; not kernel checked in this environment.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal BigOperators

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Only actual geometry is stored. In particular, no representation,
boundary-value, energy, or equivalence conclusion is a structure field. -/
structure ConvexCellCover (Ω : TopologicalSpace.Opens (E d))
    (cells : ι → Set (E d)) where
  cellCompact : ∀ i, IsCompact (cells i)
  cellConvex : ∀ i, Convex ℝ (cells i)
  cellInterior : ∀ i, (interior (cells i)).Nonempty
  unionConvex : Convex ℝ (⋃ i, cells i)
  unionInterior : (interior (⋃ i, cells i)).Nonempty
  domain_eq : (Ω : Set (E d)) = interior (⋃ i, cells i)

/-- The entire actual whole-frontier-zero subspace, with no interpolation
nodes or selected polynomial generators used in its definition. -/
def boundaryZeroMatchedPk (Ω : TopologicalSpace.Opens (E d))
    (degree : ι → ℕ) (cells : ι → Set (E d)) :
    Submodule ℝ (matchedLocalPk degree cells) where
  carrier := {p | ∀ i x, x ∈ cells i → x ∈ frontier (Ω : Set (E d)) → (p.val i).val x = 0}
  zero_mem' := by simp
  add_mem' hp hq := by
    intro i x hi hx
    rename_i a b
    change (a.val i).val x + (b.val i).val x = 0
    rw [hp i x hi hx,hq i x hi hx,add_zero]
  smul_mem' a p hp := by
    intro i x hi hx
    change a*(p.val i).val x = 0
    rw [hp i x hi hx,mul_zero]

namespace ConvexCellCover

variable {Ω : TopologicalSpace.Opens (E d)} {cells : ι → Set (E d)}
variable (G : ConvexCellCover Ω cells)

def ofBody (K : Set (E d))
    (hcompact : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
    (hcellInt : ∀ i, (interior (cells i)).Nonempty)
    (hKconv : Convex ℝ K) (hKInt : (interior K).Nonempty)
    (hUnion : (⋃ i, cells i) = K) (hΩ : (Ω : Set (E d)) = interior K) :
    ConvexCellCover Ω cells where
  cellCompact := hcompact
  cellConvex := hconv
  cellInterior := hcellInt
  unionConvex := by rw [hUnion]; exact hKconv
  unionInterior := by rw [hUnion]; exact hKInt
  domain_eq := by rw [hUnion]; exact hΩ

include G in
theorem unionCompact : IsCompact (⋃ i, cells i) := isCompact_iUnion G.cellCompact

include G in
theorem cell_subset_closure_interior (i : ι) :
    cells i ⊆ closure (interior (cells i)) := by
  intro x hx
  simpa only [(G.cellConvex i).closure_interior_eq_closure_of_nonempty_interior
    (G.cellInterior i),(G.cellCompact i).isClosed.closure_eq] using hx

include G in
theorem closure_domain : closure (Ω : Set (E d)) = ⋃ i, cells i := by
  rw [G.domain_eq,G.unionConvex.closure_interior_eq_closure_of_nonempty_interior
    G.unionInterior,G.unionCompact.isClosed.closure_eq]

include G in
theorem domain_subset_union : (Ω : Set (E d)) ⊆ ⋃ i, cells i := by
  rw [G.domain_eq]
  exact interior_subset

include G in
theorem ae_cover : ∀ᵐ x : E d ∂volume,
    x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i :=
  Eventually.of_forall (fun _ hx => mem_iUnion.mp (G.domain_subset_union hx))

include G in
/-- The actual frontier is reached by the closure of the open exterior.
The proof uses the explicit open-domain identity, not closed carriers
alone. This statement need not hold for a domain with internal cracks. -/
theorem frontier_mem_closure_exterior {x : E d}
    (hx : x ∈ frontier (Ω : Set (E d))) :
    x ∈ closure ((closure (Ω : Set (E d)))ᶜ) := by
  rw [G.closure_domain,closure_compl,← G.domain_eq]
  simpa only [Ω.isOpen.interior_eq] using! hx.2

abbrev fullSpace (degree : ι → ℕ) :=
  fullAffineP Ω degree cells (fun i => (G.cellCompact i).measurableSet)
    (fun i => (G.cellCompact i).isBounded)

include G in
/-- Cellwise representation determines the entire ambient value class:
the actual H01 member vanishes a.e. outside the actual domain. -/
theorem globalRep_of_cellRep (degree : ι → ℕ) (u : H01 Ω)
    (p : matchedLocalPk degree cells)
    (hp : ∀ i, H01_value Ω u =ᵐ[volume.restrict (cells i)] (p.val i).val) :
    (H01_value Ω u : E d → ℝ) =ᵐ[volume] gluedPk p := by
  have hall : ∀ᵐ x : E d ∂volume, ∀ i, x ∈ cells i → H01_value Ω u x = (p.val i).val x :=
    ae_all_iff.mpr (fun i => (ae_restrict_iff' (G.cellCompact i).measurableSet).mp (hp i))
  filter_upwards [hall,(H01_zero_outside Ω u.property).1] with x hx hz
  by_cases hmem : x ∈ ⋃ i, cells i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
    exact (hx i hi).trans (gluedPk_on_cell p i hi).symm
  · exact (hz (fun hxΩ => hmem (G.domain_subset_union hxΩ))).trans (gluedPk_zero_outside_union p hmem).symm

/-- Reverse assembly for every member of the actual full FE space. The
boundary conclusion is derived from the welded global Lipschitz field. -/
theorem exists_boundaryField (degree : ι → ℕ) (u : G.fullSpace degree) :
    ∃ p : boundaryZeroMatchedPk Ω degree cells, ∀ i,
      H01_value Ω (u : H01 Ω) =ᵐ[volume.restrict (cells i)]
        ((p : matchedLocalPk degree cells).val i).val := by
  obtain ⟨p,hp⟩ := exists_matchedLocalPk_of_fullAffineP Ω degree cells
    G.cellCompact G.cellConvex G.cell_subset_closure_interior G.ae_cover u
  obtain ⟨C,g,hLip,hg,hmatch,hzero⟩ := H01_polynomial_mesh_weld Ω (u : H01 Ω)
    degree cells G.cellCompact G.cellConvex G.cell_subset_closure_interior G.ae_cover p.val hp
  have hzeroClosure : closure ((closure (Ω : Set (E d)))ᶜ) ⊆ {x | g x = 0} :=
    closure_minimal hzero (isClosed_eq hLip.continuous continuous_const)
  have hb : p ∈ boundaryZeroMatchedPk Ω degree cells := by
    intro i x hi hx
    exact (hmatch i hi).symm.trans (hzeroClosure (G.frontier_mem_closure_exterior hx))
  exact ⟨⟨p,hb⟩,hp⟩

def restrict (degree : ι → ℕ) (u : G.fullSpace degree) :
    boundaryZeroMatchedPk Ω degree cells := (G.exists_boundaryField degree u).choose

theorem restrict_cellRep (degree : ι → ℕ) (u : G.fullSpace degree) (i : ι) :
    H01_value Ω (u : H01 Ω) =ᵐ[volume.restrict (cells i)]
      (((G.restrict degree u : boundaryZeroMatchedPk Ω degree cells) :
        matchedLocalPk degree cells).val i).val :=
  (G.exists_boundaryField degree u).choose_spec i

theorem restrict_value (degree : ι → ℕ) (u : G.fullSpace degree) :
    (H01_value Ω (u : H01 Ω) : E d → ℝ) =ᵐ[volume]
      gluedPk (G.restrict degree u : matchedLocalPk degree cells) :=
  G.globalRep_of_cellRep degree (u : H01 Ω) _ (G.restrict_cellRep degree u)

theorem exists_fullField (degree : ι → ℕ) (p : boundaryZeroMatchedPk Ω degree cells) :
    ∃ u : G.fullSpace degree,
      (H01_value Ω (u : H01 Ω) : E d → ℝ) =ᵐ[volume]
        gluedPk (p : matchedLocalPk degree cells) ∧
      (H01_gradient Ω (u : H01 Ω) : E d → E d) =ᵐ[volume]
        gradient (gluedPk (p : matchedLocalPk degree cells)) :=
  exists_fullAffineP_of_matchedPk_zero_on_frontier_convex G.cellCompact G.cellConvex
    Ω (⋃ i, cells i) G.unionCompact G.unionConvex G.unionInterior rfl G.domain_eq
    (p : matchedLocalPk degree cells) p.property

def assemble (degree : ι → ℕ) (p : boundaryZeroMatchedPk Ω degree cells) :
    G.fullSpace degree := (G.exists_fullField degree p).choose

theorem assemble_value (degree : ι → ℕ) (p : boundaryZeroMatchedPk Ω degree cells) :
    (H01_value Ω (G.assemble degree p : H01 Ω) : E d → ℝ) =ᵐ[volume]
      gluedPk (p : matchedLocalPk degree cells) :=
  (G.exists_fullField degree p).choose_spec.1

theorem assemble_gradient (degree : ι → ℕ) (p : boundaryZeroMatchedPk Ω degree cells) :
    (H01_gradient Ω (G.assemble degree p : H01 Ω) : E d → E d) =ᵐ[volume]
      gradient (gluedPk (p : matchedLocalPk degree cells)) :=
  (G.exists_fullField degree p).choose_spec.2

theorem assemble_cellRep (degree : ι → ℕ)
    (p : boundaryZeroMatchedPk Ω degree cells) (i : ι) :
    H01_value Ω (G.assemble degree p : H01 Ω) =ᵐ[volume.restrict (cells i)]
      ((p : matchedLocalPk degree cells).val i).val := by
  filter_upwards [ae_restrict_of_ae (G.assemble_value degree p),
    ae_restrict_mem (G.cellCompact i).measurableSet] with x hx hxi
  exact hx.trans (gluedPk_on_cell (p : matchedLocalPk degree cells) i hxi)

theorem assemble_restrict (degree : ι → ℕ) (u : G.fullSpace degree) :
    G.assemble degree (G.restrict degree u) = u := by
  apply Subtype.ext
  apply H01_value_injective Ω
  apply Lp.ext
  exact (G.assemble_value degree (G.restrict degree u)).trans (G.restrict_value degree u).symm

theorem restrict_assemble (degree : ι → ℕ) (p : boundaryZeroMatchedPk Ω degree cells) :
    G.restrict degree (G.assemble degree p) = p := by
  apply Subtype.ext
  exact matchedLocalPk_unique Ω (G.assemble degree p : H01 Ω) degree cells
    (fun i => (G.cellCompact i).measurableSet) G.cellInterior _ _
    (G.restrict_cellRep degree (G.assemble degree p)) (G.assemble_cellRep degree p)

theorem restrict_add (degree : ι → ℕ) (u v : G.fullSpace degree) :
    G.restrict degree (u+v) = G.restrict degree u+G.restrict degree v := by
  apply Subtype.ext
  apply matchedLocalPk_unique Ω ((u+v : G.fullSpace degree) : H01 Ω) degree cells
    (fun i => (G.cellCompact i).measurableSet) G.cellInterior _ _
    (G.restrict_cellRep degree (u+v))
  intro i
  change H01_value Ω ((u : H01 Ω)+(v : H01 Ω)) =ᵐ[volume.restrict (cells i)]
    (fun x => (((G.restrict degree u : boundaryZeroMatchedPk Ω degree cells) :
      matchedLocalPk degree cells).val i).val x+
      (((G.restrict degree v : boundaryZeroMatchedPk Ω degree cells) :
      matchedLocalPk degree cells).val i).val x)
  rw [map_add]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (H01_value Ω (u : H01 Ω))
    (H01_value Ω (v : H01 Ω))),G.restrict_cellRep degree u i,G.restrict_cellRep degree v i]
    with x hx hu hv
  rw [hx,Pi.add_apply,hu,hv]

theorem restrict_smul (degree : ι → ℕ) (a : ℝ) (u : G.fullSpace degree) :
    G.restrict degree (a • u) = a • G.restrict degree u := by
  apply Subtype.ext
  apply matchedLocalPk_unique Ω ((a • u : G.fullSpace degree) : H01 Ω) degree cells
    (fun i => (G.cellCompact i).measurableSet) G.cellInterior _ _
    (G.restrict_cellRep degree (a • u))
  intro i
  change H01_value Ω (a • (u : H01 Ω)) =ᵐ[volume.restrict (cells i)]
    (fun x => a • (((G.restrict degree u : boundaryZeroMatchedPk Ω degree cells) :
      matchedLocalPk degree cells).val i).val x)
  rw [map_smul]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul a (H01_value Ω (u : H01 Ω))),
    G.restrict_cellRep degree u i] with x hx hu
  rw [hx,Pi.smul_apply,hu]

/-- Actual full Dirichlet trial space equals the entire whole-boundary
zero matched polynomial space, by proved restriction and assembly. -/
def fullBoundaryEquiv (degree : ι → ℕ) :
    G.fullSpace degree ≃ₗ[ℝ] boundaryZeroMatchedPk Ω degree cells where
  toFun := G.restrict degree
  invFun := G.assemble degree
  left_inv := G.assemble_restrict degree
  right_inv := G.restrict_assemble degree
  map_add' := G.restrict_add degree
  map_smul' := G.restrict_smul degree

theorem fullBoundaryEquiv_cellRep (degree : ι → ℕ) (u : G.fullSpace degree) (i : ι) :
    H01_value Ω (u : H01 Ω) =ᵐ[volume.restrict (cells i)]
      (((G.fullBoundaryEquiv degree u : boundaryZeroMatchedPk Ω degree cells) :
        matchedLocalPk degree cells).val i).val := G.restrict_cellRep degree u i

theorem fullBoundaryEquiv_symm_value (degree : ι → ℕ)
    (p : boundaryZeroMatchedPk Ω degree cells) :
    (H01_value Ω ((G.fullBoundaryEquiv degree).symm p : H01 Ω) : E d → ℝ) =ᵐ[volume]
      gluedPk (p : matchedLocalPk degree cells) := G.assemble_value degree p

theorem fullBoundaryEquiv_symm_gradient (degree : ι → ℕ)
    (p : boundaryZeroMatchedPk Ω degree cells) :
    (H01_gradient Ω ((G.fullBoundaryEquiv degree).symm p : H01 Ω) : E d → E d) =ᵐ[volume]
      gradient (gluedPk (p : matchedLocalPk degree cells)) := G.assemble_gradient degree p

/-- An actual finite partition is required for sum-of-cells energy.
The equivalence itself does not secretly assume this separate fact. -/
theorem fullBoundaryEquiv_energy (degree : ι → ℕ)
    (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (u v : G.fullSpace degree) :
    H01_dirichlet Ω (u : H01 Ω) (v : H01 Ω) =
      matchedEnergy (G.fullBoundaryEquiv degree u : matchedLocalPk degree cells)
        (G.fullBoundaryEquiv degree v : matchedLocalPk degree cells) := by
  symm
  apply matchedEnergy_eq_dirichlet_of_supported Ω (u : H01 Ω) (v : H01 Ω)
    G.cellCompact G.cellConvex hdisjoint _ _
    (G.fullBoundaryEquiv_cellRep degree u) (G.fullBoundaryEquiv_cellRep degree v)
  filter_upwards [(H01_zero_outside Ω (v : H01 Ω).property).2] with x hx hnot
  exact hx (fun hxΩ => hnot (G.domain_subset_union hxΩ))

theorem fullBoundaryEquiv_symm_energy (degree : ι → ℕ)
    (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (p q : boundaryZeroMatchedPk Ω degree cells) :
    H01_dirichlet Ω ((G.fullBoundaryEquiv degree).symm p : H01 Ω)
      ((G.fullBoundaryEquiv degree).symm q : H01 Ω) =
      matchedEnergy (p : matchedLocalPk degree cells) (q : matchedLocalPk degree cells) := by
  rw [G.fullBoundaryEquiv_energy degree hdisjoint,
    (G.fullBoundaryEquiv degree).apply_symm_apply,(G.fullBoundaryEquiv degree).apply_symm_apply]

end ConvexCellCover
end RitzPk
