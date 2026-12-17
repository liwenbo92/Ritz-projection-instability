import RitzPk.Completion.Geometry.CellwiseLiftC2
import RitzPk.Completion.Geometry.PrismAffineMesh

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.CellwiseLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzMain.Geometry.AffineInterpolation CompatibleNodal
open scoped NNReal Classical Topology

variable {d : ℕ} {U : TopologicalSpace.Opens (E d)} {C H : ℝ} {L : ℝ≥0}

theorem secant_equiv (M : MappedMesh U) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (X : SecantAmbient.Extension (closure (U : Set (E d))) (Prism.assembled M) C H L)
    (i : Fin M.n) :
    ∃ e : E d ≃ᵃ[ℝ] E d, ∀ u ∈ (M.T i).refCell, X.map ((M.T i).forward u) = e u := by
  let a := Prism.referenceSecant M i
  have ha (u : E d) (hu : u ∈ (M.T i).refCell) : X.map ((M.T i).forward u) = a u :=
    (X.agrees (Prism.tile_subset M i ((M.T i).mapsForward hu))).trans
      (Prism.assembly_on_ref M hf hc i hu)
  have hai : Function.Injective a := by
    apply Public.AvailableHost.affine_injective_of_injOn (U := (M.T i).refCell)
    · rw [← Public.AvailableHost.referenceBasis_hull M i]
      exact affineBasisHull_interior_nonempty _
    · intro x hx y hy h
      have he := X.map.injective ((ha x hx).trans (h.trans (ha y hy).symm))
      exact ((M.T i).leftInverse hx).symm.trans
        ((congrArg (M.T i).inverse he).trans ((M.T i).leftInverse hy))
  have hli : Function.Injective a.linear := a.linear_injective_iff.mpr hai
  have hls : Function.Surjective a.linear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hli
  have has : Function.Surjective a := by
    intro y
    obtain ⟨x,hx⟩ := hls (y-a 0)
    refine ⟨x,?_⟩
    simpa only [vadd_eq_add,add_zero,hx,sub_add_cancel] using a.map_vadd (0 : E d) x
  exact ⟨AffineEquiv.ofBijective (φ := a) ⟨hai,has⟩,ha⟩

theorem secant_chart (M : MappedMesh U) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (X : SecantAmbient.Extension (closure (U : Set (E d))) (Prism.assembled M) C H L)
    (i : Fin M.n) (hreg : Chart2 (M.T i)) :
    ∃ (f : E d → E d) (V : Set (E d)), IsOpen V ∧ X.map '' (M.T i).cell ⊆ V ∧
      ContDiffOn ℝ 2 f V ∧ EqOn f X.map.symm (X.map '' (M.T i).cell) := by
  obtain ⟨e,he⟩ := secant_equiv M hf hc X i
  have inv : ∀ y ∈ X.map '' (M.T i).cell, e.symm y ∈ (M.T i).refCell ∧
      (M.T i).forward (e.symm y) = X.map.symm y := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' := (M.T i).mapsInverse hx
    have he' : X.map x = e ((M.T i).inverse x) := by
      simpa only [(M.T i).rightInverse hx] using he _ hx'
    rw [X.map.symm_apply_apply,he',e.symm_apply_apply]
    exact ⟨hx',(M.T i).rightInverse hx⟩
  obtain ⟨g,hg,hg'⟩ := hreg
  let A := e.symm.toAffineMap
  have hpoint : ∀ y ∈ X.map '' (M.T i).cell, ContDiffAt ℝ 2 (g ∘ A) y :=
    fun y hy => (hg _ (inv y hy).1).comp y (affine_C2 A).contDiffAt
  obtain ⟨V,hV,hs,hf'⟩ := open_C2 hpoint
  exact ⟨g ∘ A,V,hV,hs,hf',fun y hy => (hg' (inv y hy).1).trans (inv y hy).2⟩

/-- Nodal affine reproduction gives literal identity on a protected
physical simplex, including shared points. -/
theorem fixed_on_affine (M : MappedMesh U) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (X : SecantAmbient.Extension (closure (U : Set (E d))) (Prism.assembled M) C H L)
    (i : Fin M.n) (ha : M.WholeMapAffine i) :
    EqOn X.map id (M.T i).cell := by
  obtain ⟨a,ha⟩ := ha
  have hvert : physicalVertex M i = a ∘ referenceBasis M i := by
    funext j
    exact ha (reference_vertex_mem M i j)
  intro y hy
  have hu := (M.T i).mapsInverse hy
  have he := Prism.assembly_on_ref M hf hc i hu
  rw [(M.T i).rightInverse hy,hvert,nodal_affine_exact,← ha hu,(M.T i).rightInverse hy] at he
  exact (X.agrees (Prism.tile_subset M i hy)).trans he

/-- This stronger conclusion includes a genuine full-dimensional affine
host of the same realized mesh, before any degree or grading choice. -/
def HasIdentityHost (R : BoundaryRegularRealization U 2) : Prop :=
  ∃ i, EqOn (R.mesh.T i).forward id (R.mesh.T i).refCell

theorem of_secant (M : MappedMesh U) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (hb : M.BoundaryFitted) (hne : (U : Set (E d)).Nonempty)
    (hr : (U : Set (E d)) = interior (closure (U : Set (E d))))
    (hreg : ∀ i, Chart2 (M.T i))
    (hspot : ∃ x ∈ (U : Set (E d)), ∀ i, x ∈ (M.T i).cell → M.WholeMapAffine i)
    (X : SecantAmbient.Extension (closure (U : Set (E d))) (Prism.assembled M) C H L) :
    ∃ R : BoundaryRegularRealization U 2, Volume2 R ∧ HasIdentityHost R := by
  let D : TopologicalSpace.Opens (E d) :=
    ⟨X.map '' (U : Set (E d)),X.map.isOpenMap _ U.isOpen⟩
  have him : X.map '' (U : Set (E d)) = (D : Set (E d)) := rfl
  obtain ⟨N,htop⟩ := Prism.affine_mesh M hf hc hb X D him
  have h2 : 0 < (2 : ℝ) := by norm_num
  have hfwd : LipschitzWith ⟨2,h2.le⟩ X.map := LipschitzWith.of_dist_le_mul X.forward
  have hinv : LipschitzWith ⟨2,h2.le⟩ X.map.symm := LipschitzWith.of_dist_le_mul X.backward
  have hs : ∃ R : BoundaryRegularRealization U 2, RealizedBy R N X.map.symm := by
    refine boundary_realization_C2 N (hne.image X.map) (regular_image X.map him hr)
      X.map.symm (FaithfulLift.image_symm X.map him) hinv hfwd ?_
    intro s
    obtain ⟨i,hi⟩ := htop s
    rw [hi]
    exact secant_chart M hf hc X i (hreg i)
  obtain ⟨R,hR⟩ := hs
  obtain ⟨x,hx,hcell⟩ := hspot
  have hx' : X.map x ∈ (D : Set (E d)) := ⟨x,hx,rfl⟩
  obtain ⟨s,hs⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover D N.complex N.finite_faces N.carrier_eq hx')
  obtain ⟨i,hi⟩ := htop s
  obtain ⟨j,hj⟩ := hR.hits s
  rw [hi] at hs
  obtain ⟨y,hy,he⟩ := hs
  have hyx : y = x := X.map.injective he
  have hxcell : x ∈ (M.T i).cell := hyx ▸ hy
  have hfix := fixed_on_affine M hf hc X i (hcell i hxcell)
  refine ⟨R,hR.volume2,j,?_⟩
  intro w hw
  refine (hR.forward j hw).trans ?_
  rw [hj,hi] at hw
  obtain ⟨u,hu,rfl⟩ := hw
  rw [X.map.symm_apply_apply]
  exact (hfix hu).symm

end RitzPk.Completion.Geometry.CellwiseLift
