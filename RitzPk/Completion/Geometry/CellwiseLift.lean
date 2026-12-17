import RitzPk.Completion.Geometry.CellwiseDerivative
import RitzPk.Completion.Geometry.FaithfulLiftMesh

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.CellwiseLift
open RitzMain.Analysis.Sobolev Set
open scoped NNReal Classical Topology

variable {d m : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

/-- The geometric input on one closed simplex. -/
structure Chart (m : ℕ) (F : E d → E d) (S : Set (E d)) where
  g : E d → E d
  U : Set (E d)
  isOpen : IsOpen U
  contains : S ⊆ U
  regular : ContDiffOn ℝ m g U
  agrees : EqOn g F S

/-- Restrict the ambient homeomorphism to the actual closed carriers. -/
def closureMap (F : E d ≃ₜ E d) (hF : F '' (D : Set (E d)) = (Ω : Set (E d))) :
    closure (D : Set (E d)) ≃ₜ closure (Ω : Set (E d)) := by
  have hf : MapsTo F (closure (D : Set (E d))) (closure (Ω : Set (E d))) := by
    rw [← hF,← F.image_closure]
    exact fun x hx => ⟨x,hx,rfl⟩
  have hi : MapsTo F.symm (closure (Ω : Set (E d))) (closure (D : Set (E d))) := by
    rw [← FaithfulLift.image_symm F hF,← F.symm.image_closure]
    exact fun x hx => ⟨x,hx,rfl⟩
  exact {
    toFun := fun x => ⟨F x.val,hf x.property⟩
    invFun := fun x => ⟨F.symm x.val,hi x.property⟩
    left_inv := fun x => Subtype.ext (F.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (F.apply_symm_apply x.val)
    continuous_toFun := (F.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => hf x.property)
    continuous_invFun := (F.symm.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => hi x.property) }

theorem closureMap_interior (F : E d ≃ₜ E d)
    (hF : F '' (D : Set (E d)) = (Ω : Set (E d))) :
    closureMap F hF '' {x | (x : E d) ∈ (D : Set (E d))} =
      {y | (y : E d) ∈ (Ω : Set (E d))} := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change F x.val ∈ (Ω : Set (E d))
    rw [← hF]
    exact ⟨x.val,hx,rfl⟩
  · intro hy
    change y ∈ (Ω : Set (E d)) at hy
    rw [← hF] at hy
    obtain ⟨x,hx,he⟩ := hy
    exact ⟨_,⟨⟨x,subset_closure hx⟩,hx,rfl⟩,he⟩

theorem regular_image (F : E d ≃ₜ E d) (hF : F '' (D : Set (E d)) = (Ω : Set (E d)))
    (hr : (D : Set (E d)) = interior (closure (D : Set (E d)))) :
    (Ω : Set (E d)) = interior (closure (Ω : Set (E d))) := by
  rw [← hF,← F.image_closure,← F.image_interior,← hr]

/-- The actual finite mesh proves target boundedness, even without
a bound on the diameter supplied by the caller. -/
theorem bounded_image (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hF : F '' (D : Set (E d)) = (Ω : Set (E d))) :
    Bornology.IsBounded (Ω : Set (E d)) := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  have hc : IsCompact (closure (D : Set (E d))) := by
    rw [← boundaryFittedTopCellUnion_eq_closure M]
    exact isCompact_iUnion (simplicialTopCellHull_isCompact M.complex)
  rw [← hF]
  exact (hc.image F.continuous).isBounded.subset (image_mono subset_closure)

def enumeration (M : BoundaryFittedMesh D) :
    Σ n : ℕ, Fin n ≃ simplicialTopCells M.complex := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  exact ⟨_,(Fintype.equivFin _).symm⟩

theorem count_pos (M : BoundaryFittedMesh D) (hne : (D : Set (E d)).Nonempty) :
    0 < (enumeration M).1 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨s,_⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover D M.complex M.finite_faces M.carrier_eq hx)
  exact Nat.zero_lt_of_lt ((enumeration M).2.symm s).isLt

section Construct

variable (M : BoundaryFittedMesh D) (hne : (D : Set (E d)).Nonempty)
  (F : E d ≃ₜ E d) (hF : F '' (D : Set (E d)) = (Ω : Set (E d)))
  {K J : ℝ≥0} (hK : LipschitzWith K F) (hJ : LipschitzWith J F.symm)
  (P : ∀ s : simplicialTopCells M.complex, Chart m F (simplicialTopCellHull M.complex s))

/-- The reference top cell is unchanged. Off this cell the chart uses
its own extension. The inverse remains the global inverse. -/
def tile (s : simplicialTopCells M.complex) : MappedCell d where
  cell := F '' simplicialTopCellHull M.complex s
  compactCell := (simplicialTopCellHull_isCompact M.complex s).image F.continuous
  refCell := simplicialTopCellHull M.complex s
  boundedRef := simplicialTopCellHull_isBounded M.complex s
  forward := (P s).g
  inverse := F.symm
  mapsForward := fun x hx => ⟨x,hx,((P s).agrees hx).symm⟩
  mapsInverse := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [F.symm_apply_apply] using hx
  leftInverse := by
    intro x hx
    rw [(P s).agrees hx,F.symm_apply_apply]
  rightInverse := by
    rintro _ ⟨x,hx,rfl⟩
    rw [F.symm_apply_apply,(P s).agrees hx]
  forwardCont := (P s).regular.continuousOn.mono (P s).contains
  inverseCont := F.symm.continuous.continuousOn
  inverseMeasurable := F.symm.continuous.measurable

/-- The previous lift supplies topological, covering and measure facts.
Its chart is F, so its carriers are definitionally the new ones. -/
def base : MappedMesh Ω :=
  FaithfulLift.mesh M (enumeration M).2 (count_pos M hne) (bounded_image M F hF)
    F.symm (FaithfulLift.image_symm F hF) hK

def mesh : MappedMesh Ω where
  n := (enumeration M).1
  nPos := count_pos M hne
  bounded := bounded_image M F hF
  T i := tile M F P ((enumeration M).2 i)
  vertices := (base M hne F hF hK).vertices
  independent := (base M hne F hF hK).independent
  refSimplex := (base M hne F hF hK).refSimplex
  interiorsFit := (base M hne F hF hK).interiorsFit
  interiorsNonempty := (base M hne F hF hK).interiorsNonempty
  cover := (base M hne F hF hK).cover
  aeDisjoint := (base M hne F hF hK).aeDisjoint

theorem agrees (i : Fin (enumeration M).1) :
    EqOn ((mesh M hne F hF hK P).T i).forward F ((mesh M hne F hF hK P).T i).refCell :=
  (P ((enumeration M).2 i)).agrees

theorem physical_face (i : Fin (enumeration M).1) (s : Finset (Fin (d+1))) :
    (mesh M hne F hF hK P).physicalFace i s = (base M hne F hF hK).physicalFace i s := by
  let N := mesh M hne F hF hK P
  change (N.T i).forward '' N.referenceFace i s = F '' N.referenceFace i s
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(agrees M hne F hF hK P i (FixedChart.referenceFace_subset N i s hx)).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,agrees M hne F hF hK P i (FixedChart.referenceFace_subset N i s hx)⟩

theorem faces : (mesh M hne F hF hK P).FaceToFace := by
  intro i j hij
  obtain ⟨s,t,hs,ht⟩ := FaithfulLift.face_to_face M (enumeration M).2 (count_pos M hne)
    (bounded_image M F hF) F.symm (FaithfulLift.image_symm F hF) hK i j hij
  exact ⟨s,t,hs.trans (physical_face M hne F hF hK P i s).symm,
    ht.trans (physical_face M hne F hF hK P j t).symm⟩

theorem fitted : (mesh M hne F hF hK P).BoundaryFitted := by
  intro x hx
  obtain ⟨i,s,hi,hs⟩ := FaithfulLift.boundary_fitted M (enumeration M).2 (count_pos M hne)
    (bounded_image M F hF) F.symm (FaithfulLift.image_symm F hF) hK x hx
  refine ⟨i,s,?_⟩
  rw [physical_face]
  exact ⟨hi,hs⟩

/-- Since the reference is one embedded complex, the affine transition
between any two representatives of a shared face is literally identity. -/
theorem compatible : (mesh M hne F hF hK P).CompatibleMaps := by
  intro i j _ s t hs ht
  let N := mesh M hne F hF hK P
  rw [physical_face] at hs ht
  have href : N.referenceFace i s = N.referenceFace j t :=
    F.injective.image_injective (hs.trans ht.symm)
  refine ⟨AffineMap.id ℝ (E d),?_,?_⟩
  · exact ⟨fun _ hx => href ▸ hx,fun _ _ _ _ hh => hh,
      fun x hx => ⟨x,href.symm ▸ hx,rfl⟩⟩
  · intro x hx
    have hx' : x ∈ N.referenceFace j t := href ▸ hx
    exact (agrees M hne F hF hK P j (FixedChart.referenceFace_subset N j t hx')).trans
      (agrees M hne F hF hK P i (FixedChart.referenceFace_subset N i s hx)).symm

def fixed : FixedRealization Ω where
  mesh := mesh M hne F hF hK P
  faceToFace := faces M hne F hF hK P
  compatible := compatible M hne F hF hK P
  boundaryFitted := fitted M hne F hF hK P
  chartBound _ := 1 + (K : ℝ) + (J : ℝ)
  chartBiLipschitz := by
    intro i
    have hl : 0 < 1 + (K : ℝ) + (J : ℝ) := by positivity
    refine ⟨hl,?_⟩
    intro x hx y hy
    rw [agrees M hne F hF hK P i hx,agrees M hne F hF hK P i hy]
    have hb := hJ.dist_le_mul (F x) (F y)
    rw [F.symm_apply_apply,F.symm_apply_apply] at hb
    constructor
    · apply (div_le_iff₀ hl).mpr
      rw [mul_comm]
      exact hb.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) dist_nonneg)
    · exact (hK.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
        (by linarith [J.coe_nonneg]) dist_nonneg)

/-- Full volume regularity is retained as a separate output. -/
def volume (hm : 1 ≤ m) : RegularRealization Ω m where
  toFixedRealization := fixed M hne F hF hK hJ P
  regularCell i := regularCell (fixed M hne F hF hK hJ P) i hm
    (P ((enumeration M).2 i)).U (P ((enumeration M).2 i)).isOpen
    (P ((enumeration M).2 i)).contains (P ((enumeration M).2 i)).regular

/-- A construction on the original mesh, for the exact image open set.
Only the volume field in this interface is downgraded to order one. -/
def build (hm : 1 ≤ m) (hr : (Ω : Set (E d)) = interior (closure (Ω : Set (E d)))) :
    BoundaryRegularRealization Ω m where
  toRegularRealization := {
    toFixedRealization := fixed M hne F hF hK hJ P
    regularCell := fun i => regularCell (fixed M hne F hF hK hJ P) i (m := 1) le_rfl
      (P ((enumeration M).2 i)).U (P ((enumeration M).2 i)).isOpen
      (P ((enumeration M).2 i)).contains
      ((P ((enumeration M).2 i)).regular.of_le (by exact_mod_cast hm)) }
  referenceDomain := D
  referenceMesh := M
  referenceCells := (enumeration M).2
  sameReferenceCells := fun _ => rfl
  gluedMap := closureMap F hF
  gluedOnCell := fun i _ hx => (agrees M hne F hF hK P i hx).symm
  interiorImage := closureMap_interior F hF
  regularOpen := hr
  boundaryRegular := fun i s _ => {
    map := (P ((enumeration M).2 i)).g
    neighborhood := (P ((enumeration M).2 i)).U
    neighborhood_open := (P ((enumeration M).2 i)).isOpen
    contains := (FixedChart.referenceFace_subset (mesh M hne F hF hK P) i s).trans
      (P ((enumeration M).2 i)).contains
    regular := (P ((enumeration M).2 i)).regular
    agrees := fun _ _ => rfl }

end Construct

/-- No assumption on separate mesh charts, their Jacobians, reference
numbering, finiteness of a chart bound or fitted-face transitions. -/
theorem boundary_realization_of_regular_image (M : BoundaryFittedMesh D)
    (hne : (D : Set (E d)).Nonempty)
    (hreg : (Ω : Set (E d)) = interior (closure (Ω : Set (E d))))
    (F : E d ≃ₜ E d) (hF : F '' (D : Set (E d)) = (Ω : Set (E d)))
    {K J : ℝ≥0} (hK : LipschitzWith K F) (hJ : LipschitzWith J F.symm)
    (hm : 1 ≤ m)
    (hext : ∀ s : simplicialTopCells M.complex, ∃ (g : E d → E d) (U : Set (E d)),
      IsOpen U ∧ simplicialTopCellHull M.complex s ⊆ U ∧
      ContDiffOn ℝ m g U ∧ EqOn g F (simplicialTopCellHull M.complex s)) :
    Nonempty (BoundaryRegularRealization Ω m) := by
  choose g U ho hu hg he using hext
  let P : ∀ s : simplicialTopCells M.complex, Chart m F (simplicialTopCellHull M.complex s) :=
    fun s => ⟨g s,U s,ho s,hu s,hg s,he s⟩
  exact ⟨build M hne F hF hK hJ P hm hreg⟩

theorem boundary_realization (M : BoundaryFittedMesh D)
    (hne : (D : Set (E d)).Nonempty)
    (hreg : (D : Set (E d)) = interior (closure (D : Set (E d))))
    (F : E d ≃ₜ E d) (hF : F '' (D : Set (E d)) = (Ω : Set (E d)))
    {K J : ℝ≥0} (hK : LipschitzWith K F) (hJ : LipschitzWith J F.symm)
    (hm : 1 ≤ m)
    (hext : ∀ s : simplicialTopCells M.complex, ∃ (g : E d → E d) (U : Set (E d)),
      IsOpen U ∧ simplicialTopCellHull M.complex s ⊆ U ∧
      ContDiffOn ℝ m g U ∧ EqOn g F (simplicialTopCellHull M.complex s)) :
    Nonempty (BoundaryRegularRealization Ω m) :=
  boundary_realization_of_regular_image M hne (regular_image F hF hreg) F hF hK hJ hm hext

end RitzPk.Completion.Geometry.CellwiseLift
