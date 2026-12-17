import RitzPk.Completion.Core.AffineInsertionSupply
import RitzPk.Completion.Core.CanonicalProduction
import RitzPk.Geometry.MappedMeshes

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.AvailableHost
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The original reference vertices form a full ambient affine basis. -/
def referenceBasis (M : MappedMesh D) (i : Fin M.n) :
    AffineBasis (Fin (d+1)) ℝ (E d) :=
  ⟨M.vertices i, M.independent i,
    (M.independent i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩

theorem referenceBasis_hull (M : MappedMesh D) (i : Fin M.n) :
    affineBasisHull (referenceBasis M i) = (M.T i).refCell :=
  (M.refSimplex i).symm

/-- Injectivity on one nonempty open subset already forces an affine
self-map to be globally injective. The source map need only be injective
on the specified reference cell, not on its arbitrary ambient extension. -/
theorem affine_injective_of_injOn {a : E d →ᵃ[ℝ] E d} {U : Set (E d)}
    (hU : (interior U).Nonempty) (hinj : Set.InjOn a U) : Function.Injective a := by
  obtain ⟨c,hc⟩ := hU
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  rw [← a.linear_injective_iff, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hv0 : a.linear v = 0 := LinearMap.mem_ker.mp hv
  let t := r / (‖v‖+1)
  have hden : 0 < ‖v‖+1 := by positivity
  have ht : 0 < t := div_pos hr hden
  have hc' : t • v+c ∈ U := by
    apply hball
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    change r/(‖v‖+1)*‖v‖ < r
    rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
    nlinarith
  have hsame : a (t • v+c)=a c := by
    simpa only [vadd_eq_add,map_smul,hv0,smul_zero,zero_add] using a.map_vadd c (t • v)
  have he := hinj hc' (interior_subset hc) hsame
  have hz : t • v=0 := by
    simpa only [add_sub_cancel_right,sub_self] using congrArg (fun x => x-c) he
  exact (smul_eq_zero.mp hz).resolve_left ht.ne'

/-- The original whole affine chart has an actual ambient affine inverse.
Only its values on the original reference simplex are identified. -/
theorem wholeMapAffine_equivalence (M : MappedMesh D) (i : Fin M.n)
    (haffine : M.WholeMapAffine i) :
    ∃ e : E d ≃ᵃ[ℝ] E d, EqOn (M.T i).forward e (M.T i).refCell := by
  obtain ⟨a,ha⟩ := haffine
  have hRef : (interior (M.T i).refCell).Nonempty := by
    rw [← referenceBasis_hull M i]
    exact affineBasisHull_interior_nonempty (referenceBasis M i)
  have hai : Function.Injective a := affine_injective_of_injOn hRef (by
    intro x hx y hy hxy
    have hf : (M.T i).forward x=(M.T i).forward y := (ha hx).trans (hxy.trans (ha hy).symm)
    simpa only [(M.T i).leftInverse hx,(M.T i).leftInverse hy] using
      congrArg (M.T i).inverse hf)
  have hli : Function.Injective a.linear := a.linear_injective_iff.mpr hai
  have hls : Function.Surjective a.linear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hli
  have has : Function.Surjective a := by
    intro y
    obtain ⟨x,hx⟩ := hls (y-a 0)
    refine ⟨x,?_⟩
    simpa only [vadd_eq_add,add_zero,hx,sub_add_cancel] using a.map_vadd (0 : E d) x
  exact ⟨AffineEquiv.ofBijective (φ := a) ⟨hai,has⟩,ha⟩

def chartEquiv (M : MappedMesh D) (i : Fin M.n) (haffine : M.WholeMapAffine i) :
    E d ≃ᵃ[ℝ] E d := Classical.choose (wholeMapAffine_equivalence M i haffine)

theorem chartEquiv_forward (M : MappedMesh D) (i : Fin M.n)
    (haffine : M.WholeMapAffine i) :
    EqOn (M.T i).forward (chartEquiv M i haffine) (M.T i).refCell :=
  Classical.choose_spec (wholeMapAffine_equivalence M i haffine)

theorem chartEquiv_image (M : MappedMesh D) (i : Fin M.n)
    (haffine : M.WholeMapAffine i) :
    chartEquiv M i haffine '' (M.T i).refCell = (M.T i).cell := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [← chartEquiv_forward M i haffine hx]
    exact (M.T i).mapsForward hx
  · intro x hx
    refine ⟨(M.T i).inverse x,(M.T i).mapsInverse hx,?_⟩
    rw [← chartEquiv_forward M i haffine ((M.T i).mapsInverse hx)]
    exact (M.T i).rightInverse hx

theorem chartEquiv_inverse (M : MappedMesh D) (i : Fin M.n)
    (haffine : M.WholeMapAffine i) :
    EqOn (M.T i).inverse (chartEquiv M i haffine).symm (M.T i).cell := by
  intro x hx
  apply (chartEquiv M i haffine).injective
  rw [(chartEquiv M i haffine).apply_symm_apply,
    ← chartEquiv_forward M i haffine ((M.T i).mapsInverse hx),
    (M.T i).rightInverse hx]

/-- The physical vertices are images under the specified original chart,
and their entire convex hull is exactly its original physical cell. -/
def physicalBasis (M : MappedMesh D) (i : Fin M.n) (haffine : M.WholeMapAffine i) :
    AffineBasis (Fin (d+1)) ℝ (E d) := by
  let e := chartEquiv M i haffine
  let p : Fin (d+1) → E d := fun j => e (M.vertices i j)
  have hp : AffineIndependent ℝ p := (M.independent i).map' e.toAffineMap e.injective
  exact ⟨p,hp,hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩

theorem physicalBasis_hull (M : MappedMesh D) (i : Fin M.n)
    (haffine : M.WholeMapAffine i) :
    affineBasisHull (physicalBasis M i haffine)=(M.T i).cell := by
  have hr : range (physicalBasis M i haffine)=
      chartEquiv M i haffine '' range (M.vertices i) := by
    ext x
    simp only [mem_range,mem_image]
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨M.vertices i j,⟨j,rfl⟩,rfl⟩
    · rintro ⟨y,⟨j,rfl⟩,rfl⟩; exact ⟨j,rfl⟩
  change convexHull ℝ (range (physicalBasis M i haffine))=_
  rw [hr]
  have hmap : (chartEquiv M i haffine) '' convexHull ℝ (range (M.vertices i)) =
      convexHull ℝ ((chartEquiv M i haffine) '' range (M.vertices i)) :=
    (chartEquiv M i haffine).toAffineMap.image_convexHull _
  rw [← hmap,
    ← M.refSimplex i,chartEquiv_image M i haffine]

theorem physicalBasis_vertex (M : MappedMesh D) (i : Fin M.n)
    (haffine : M.WholeMapAffine i) (j : Fin (d+1)) :
    physicalBasis M i haffine j=(M.T i).forward (M.vertices i j) := by
  symm
  exact chartEquiv_forward M i haffine (by
    rw [M.refSimplex i]
    exact subset_convexHull ℝ _ (mem_range_self j))

theorem physicalBasis_face (M : MappedMesh D) (i : Fin M.n)
    (haffine : M.WholeMapAffine i) (s : Finset (Fin (d+1))) :
    convexHull ℝ (physicalBasis M i haffine '' (s : Set (Fin (d+1))))=
      M.physicalFace i s := by
  have hsub : M.referenceFace i s ⊆ (M.T i).refCell := by
    rw [M.refSimplex i]
    apply convexHull_mono
    rintro _ ⟨j,hj,rfl⟩
    exact mem_range_self j
  change convexHull ℝ ((chartEquiv M i haffine ∘ M.vertices i) ''
    (s : Set (Fin (d+1))))=(M.T i).forward '' M.referenceFace i s
  rw [Set.image_comp]
  have hmap : (chartEquiv M i haffine) '' convexHull ℝ (M.vertices i '' (s : Set _)) =
      convexHull ℝ ((chartEquiv M i haffine) '' M.vertices i '' (s : Set _)) :=
    (chartEquiv M i haffine).toAffineMap.image_convexHull _
  rw [← hmap]
  exact ((chartEquiv_forward M i haffine).mono hsub).image_eq.symm

def hostOpen (M : MappedMesh D) (i : Fin M.n) : TopologicalSpace.Opens (E d) :=
  ⟨interior (M.T i).cell,isOpen_interior⟩

theorem hostOpen_inside (M : MappedMesh D) (i : Fin M.n) : hostOpen M i ≤ D :=
  M.interiorsFit i

theorem hostOpen_closure (M : MappedMesh D) (i : Fin M.n)
    (haffine : M.WholeMapAffine i) :
    closure (hostOpen M i : Set (E d))=(M.T i).cell := by
  apply Set.Subset.antisymm
  · exact (closure_mono interior_subset).trans_eq (M.T i).compactCell.isClosed.closure_eq
  · change (M.T i).cell ⊆ closure (interior (M.T i).cell)
    rw [← physicalBasis_hull M i haffine]
    exact affineBasisHull_subset_closure_interior (physicalBasis M i haffine)

/-- No regular-open property of the computational domain is used. This
frontier identity concerns only the actual affine host simplex. -/
theorem hostOpen_frontier (M : MappedMesh D) (i : Fin M.n)
    (haffine : M.WholeMapAffine i) :
    frontier (hostOpen M i : Set (E d))=frontier (M.T i).cell := by
  rw [frontier,frontier,hostOpen_closure M i haffine,
    (M.T i).compactCell.isClosed.closure_eq]
  simp only [hostOpen,TopologicalSpace.Opens.coe_mk,interior_interior]

/-- Every geometric filling of the actual physical simplex with its
whole original boundary trace is an actual mesh on the host interior. -/
def fittedHostMesh (M : MappedMesh D) (i : Fin M.n) (haffine : M.WholeMapAffine i)
    (F : _root_.Geometry.SimplicialComplex ℝ (E d)) (hF : F.faces.Finite)
    (hspace : F.space=(M.T i).cell)
    (htrace : restrictComplex F (frontier (M.T i).cell)=
      simplexBoundaryComplex (physicalBasis M i haffine)) : BoundaryFittedMesh (hostOpen M i) where
  complex := F
  finite_faces := hF
  carrier_eq := hspace.trans (hostOpen_closure M i haffine).symm
  interior_fit := by
    intro s
    exact interior_mono ((F.convexHull_subset_space s.property.1).trans_eq hspace)
  boundary_fit := by
    intro x hx
    rw [hostOpen_frontier M i haffine,← physicalBasis_hull M i haffine,
      affineBasisHull, ← simplexBoundaryComplex_space (physicalBasis M i haffine)] at hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    have hsF : s ∈ F.faces := by
      rw [← htrace] at hs
      exact hs.1
    refine ⟨s,hsF,hxs,?_⟩
    rw [hostOpen_frontier M i haffine,← physicalBasis_hull M i haffine,
      affineBasisHull, ← simplexBoundaryComplex_space (physicalBasis M i haffine)]
    exact (simplexBoundaryComplex (physicalBasis M i haffine)).convexHull_subset_space hs

end RitzPk.Completion.Public.AvailableHost

namespace RitzPk.Completion.EnclosedSeed
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open Public.AvailableHost
open scoped Classical

variable {n k : ℕ} (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)

/-- Actual local filling data, built below from the seed. The collar is
chosen before the canonical depth, and the complete boundary is retained.
This is an output package, never a premise of the original host bank. -/
structure AvailableHostFilling {D : TopologicalSpace.Opens (E (n+1))}
    (M : MappedMesh D) (host : Fin M.n) (haffine : M.WholeMapAffine host)
    (center : E (n+1)) (ρ a b κ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (hH : 0 < Metric.diam (M.T host).cell) where
  collar : _root_.Geometry.SimplicialComplex ℝ (E (n+1))
  coreInside : physicalSectionScale (simplexHostCenter (physicalBasis M host haffine))
    (Metric.diam (M.T host).cell*ρ) ''
      (physicalSectionScale (-center) 1 '' closure (S.geometry.outer : Set (E (n+1)))) ⊆
        interior (M.T host).cell
  collarSpace : collar.space=(M.T host).cell \ interior
    (physicalSectionScale (simplexHostCenter (physicalBasis M host haffine))
      (Metric.diam (M.T host).cell*ρ) ''
        (physicalSectionScale (-center) 1 '' closure (S.geometry.outer : Set (E (n+1)))))
  collarFinite : collar.faces.Finite
  collarOuter : restrictComplex collar (frontier (M.T host).cell)=
    simplexBoundaryComplex (physicalBasis M host haffine)
  collarBounds : UniformPhysicalCollarBounds collar
    (a*Metric.diam (M.T host).cell) (b*Metric.diam (M.T host).cell) N
  fill : ℕ → _root_.Geometry.SimplicialComplex ℝ (E (n+1))
  space : ∀ J, (fill J).space=(M.T host).cell
  finite : ∀ J, (fill J).faces.Finite
  collarLe : ∀ J, collar ≤ fill J
  faces : ∀ J, (fill J).faces=
    (physicalPlacedStageComplex (S.centeredCanonicalComplex hk I center J)
      (simplexHostCenter (physicalBasis M host haffine))
      (Metric.diam (M.T host).cell*ρ) (mul_pos hH hρ)).faces ∪ collar.faces
  retained : ∀ J, restrictComplex (fill J)
    (physicalSectionScale (simplexHostCenter (physicalBasis M host haffine))
      (Metric.diam (M.T host).cell*ρ) ''
        (physicalSectionScale (-center) 1 '' closure (S.geometry.outer : Set (E (n+1)))))=
      physicalPlacedStageComplex (S.centeredCanonicalComplex hk I center J)
        (simplexHostCenter (physicalBasis M host haffine))
        (Metric.diam (M.T host).cell*ρ) (mul_pos hH hρ)
  outer : ∀ J, restrictComplex (fill J) (frontier (M.T host).cell)=
    simplexBoundaryComplex (physicalBasis M host haffine)
  diameter : ∀ J s, s ∈ (fill J).faces → s.card=(n+1)+1 →
    a*Metric.diam (M.T host).cell*I.ratio^(2*(I.intercept+I.slope*J)) ≤
        Metric.diam (convexHull ℝ (s : Set (E (n+1)))) ∧
      Metric.diam (convexHull ℝ (s : Set (E (n+1)))) ≤ b*Metric.diam (M.T host).cell
  shape : ∀ J, fullFacePhysicalShapeBound (n+1) (fill J) κ

/-- Uniform constants precede every host, its actual diameter, and every
canonical generation. The sole host hypotheses are already present in
the original supplied-family interface: whole-map affinity and physical
shape. No common compact localization or boundary clearance is added. -/
theorem availableHostFillings (κold : ℝ) (hκold : 0 < κold) :
    ∃ (center : E (n+1)) (ρ : ℝ) (hρ : 0 < ρ) (a b κ : ℝ) (N : ℕ),
      center ∈ (S.geometry.outer : Set (E (n+1))) ∧ 0<a ∧ 0<b ∧ 0<κ ∧
      ∀ {D : TopologicalSpace.Opens (E (n+1))} (M : MappedMesh D)
        (host : Fin M.n) (haffine : M.WholeMapAffine host)
        (hshape : 0<physicalInradius (M.T host).cell ∧
          Metric.diam (M.T host).cell/physicalInradius (M.T host).cell ≤ κold)
        (hH : 0<Metric.diam (M.T host).cell),
        Nonempty (S.AvailableHostFilling hk I M host haffine center ρ a b κ hρ N hH) := by
  obtain ⟨G⟩ := S.canonicalInsertionGeometry_exists hk I
  have hspace (J : ℕ) : (S.centeredCanonicalComplex hk I G.center J).space=
      convexHull ℝ (G.vertices : Set (E (n+1))) := by
    rw [centeredCanonicalComplex,physicalPlacedStageComplex_space,
      (I.input J).mesh.carrier_eq,G.body]
  have hfinite (J : ℕ) : (S.centeredCanonicalComplex hk I G.center J).faces.Finite :=
    simplicialComplexAffineImage_finite_faces (I.input J).mesh.complex (physicalSectionScaleAffine (-G.center) 1) (physicalSectionScale_injective _ (by norm_num)) (I.input J).mesh.finite_faces
  obtain ⟨ρ,hρ,a,b,κ,N,ha,hb,hκ,hfamily⟩ :=
    exists_physicalHostCappedFillingFamily G.vertices G.originInterior
      G.boundary G.boundarySpace G.boundaryFinite G.boundarySupporting
      (S.centeredCanonicalComplex hk I G.center) hspace hfinite G.commonBoundary
      (fun J => I.ratio^(2*(I.intercept+I.slope*J)))
      (fun J => ⟨(I.input J).hPos,(I.input J).hLeOne⟩)
      I.minimum G.upper I.shape I.minimum_pos G.upper_pos G.diameter G.shape
      1 κold⁻¹ (inv_pos.mpr hκold)
  refine ⟨G.center,ρ,hρ,a,b,κ,N,G.center_in_outer,ha,hb,hκ,?_⟩
  intro D M host haffine hshape hH
  have hdiam : Metric.diam (affineBasisHull (physicalBasis M host haffine)) ≤
      1*Metric.diam (M.T host).cell := by rw [physicalBasis_hull,one_mul]
  have hinradius : κold⁻¹*Metric.diam (M.T host).cell ≤
      physicalInradius (affineBasisHull (physicalBasis M host haffine)) := by
    rw [physicalBasis_hull,inv_mul_eq_div]
    apply (div_le_iff₀ hκold).mpr
    simpa only [mul_comm] using (div_le_iff₀ hshape.1).mp hshape.2
  obtain ⟨C,hcore,hCspace,hCfinite,hCinner,hCouter,hCbounds,hfill⟩ :=
    hfamily (physicalBasis M host haffine) (Metric.diam (M.T host).cell) hH hdiam hinradius
  choose F hFspace hFfinite hCF hFfaces hFcore hFouter hFdiam hFshape using hfill
  simp only [physicalBasis_hull M host haffine,G.body] at hcore hCspace hCouter hFspace hFouter hFcore
  exact ⟨{
    collar := C, coreInside := hcore, collarSpace := hCspace, collarFinite := hCfinite
    collarOuter := hCouter, collarBounds := hCbounds
    fill := F, space := hFspace, finite := hFfinite, collarLe := hCF, faces := hFfaces
    retained := hFcore, outer := hFouter, diameter := hFdiam, shape := hFshape }⟩

end RitzPk.Completion.EnclosedSeed
