import RitzPk.UnionV9Prepared
import RitzPk.UnionV9Schedule
import RitzPk.UnionV9Branches
import RitzPk.UnionV9All

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Geometry Completion Completion.Public Completion.Geometry Completion.Geometry.PersistentFixed
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.NodalImage
open Set Presentation Presentation.Refinement
open scoped Classical
variable {d q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}

def Tiled (M : MappedMesh B) (U : Set (E d)) : Prop :=
  ∀ x ∈ U, ∃ i s, x ∈ M.physicalFace i s ∧ M.physicalFace i s ⊆ U

theorem stage_tiled {P : BoundaryPresentation Ω q} (T : ReconstructedBoundaryReference P)
    (S : RawSubdivision T.realization) {p : ℕ} (Y : NodalImage.Stage S.realization p) (a : Fin P.count) :
    Tiled Y.mesh (Y.home '' physFace P a) := by
  rintro _ ⟨x,hx,rfl⟩
  unfold physFace at hx ⊢
  rw [← T.boundary.boundaryCover] at hx ⊢
  obtain ⟨b,ξ,hξ,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨i,v,hi,hv,hsub,_⟩ := raw_trace_face T S a b (P.face a) hξ (T.boundary.referenceInside a b ⟨ξ,hξ,rfl⟩)
  have he : Y.mesh.physicalFace i v = Y.home '' S.mesh.physicalFace i v := by
    change (normal Y.raw).physicalFace i v = _
    rw [normal_face,Y.toMotion.raw_face]
    rfl
  refine ⟨i,v,?_⟩
  rw [he]
  unfold MappedMesh.physicalFace
  rw [S.forward_eq,hi]
  exact ⟨mem_image_of_mem _ (mem_image_of_mem _ hv),Set.image_mono ((Set.image_mono hsub).trans (fun _ h => mem_iUnion.mpr ⟨b,h⟩))⟩

theorem Tiled.move {M : MappedMesh Ω} {N : MappedMesh B} {U : Set (E d)}
    (h : Tiled M U) (e : Ω = B) (he : HEq N M) : Tiled N U := by
  subst B
  rwa [eq_of_heq he]

end RitzPk.FitV9.Linked
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open QualitativeFlow Presentation Presentation.Refinement
variable {N : ℕ}
open Completion.Geometry Completion.Public.PolynomialHistory.NodalImage
theorem tiled_row {P : BoundaryPresentation Ω q} (A : Data Ω q N) (W : Refinement A P)
    (cov : ∀ σ ∈ A.facets, A.β '' face σ = ⋃ i, ⋃ (_ : (W.part i).σ = σ), physFace P i)
    (Y : ProjectedCatalogue hd P) {seams : Set (E (n+1))} {r : ℕ}
    (D : Scheduled.Row Y.I seams q k hd C G H ell Λ ν r) (j : ℕ) (σ) (hσ : σ ∈ A.facets) :
    Tiled (D.motion.mesh j) (D.motion.globalHomeomorphism j '' (A.β '' face σ)) := by
  rw [D.same_map, cov σ hσ]
  have he : (D.stages j).domain = (D.family.stage j).trial.D := by
    apply SetLike.ext'
    rw [← D.motion.domainImage, D.same_map]
    rfl
  refine Tiled.move ?_ he (D.actual j)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨h,hx⟩ := mem_iUnion.mp hi
  obtain ⟨c,v,hc,hs⟩ := stage_tiled Y.T (D.raw j) (D.stages j) i _ (mem_image_of_mem _ hx)
  exact ⟨c,v,hc,hs.trans (Set.image_mono (fun _ hy => mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,hy⟩⟩))⟩

def TiledMixed (A : Data Ω q N) (hd : 2 ≤ n+1) {P : BoundaryPresentation Ω q} (J : P.MixedJoins q) (ell : ℝ) : Prop :=
    ∃ (Y : ProjectedCatalogue hd P) (B : TopologicalSpace.Opens (E (n+1))) (hB : Ω ≤ B),
    Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∃ (L : Scheduled.Table Y.I J.selected q hd B ell) (T : Plan (n+1)) (b M : ℕ → ℝ),
    Full Ω q T ∧ (∀ s, 0 < M s) ∧
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε Y.I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : Scheduled.Row Y.I J.selected q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (slope t) r)
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      (∀ j σ, σ ∈ A.facets → Tiled (X.mesh j) (X.globalHomeomorphism j '' (A.β '' face σ))) ∧
      HEq D (L.row r) ∧ Y.I.support ⊆ interior Y.T.core ∧ Scheduled.LocalRow D Y.T.core ∧ FitV8.FullLimits X (thinHistory D.history hg) ∧
      Nonempty (SharpPolynomialRates X (L.G s)) ∧
      (∀ j, FitV8.TargetNormals J X (L.G s) j ∧ FitV8.CompactStage X (b s) (M s) j) ∧
      (3 ≤ n+1 → FixedInputGrowth F (H01_inclusion hB u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = H01_inclusion hB u)

theorem boundary_faces (hd : 2 ≤ n+1) (hq : 1 ≤ q) (B : Data Ω q N)
    (h : B.HolderBelowOne) (J : Incident B) :
    ∃ (P : BoundaryPresentation Ω q) (R : Refinement B P),
      (∀ σ ∈ B.facets,
        (face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), (R.part i).label '' refFace P i) ∧
        (B.β '' face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), physFace P i)) ∧
      P.HolderBelowOne ∧ ∃ H : P.MixedJoins q, H.selected = B.β '' carrier J.pieces ∧
        ∀ ell : ℝ, 0 < ell → TiledMixed B hd H ell := by
  obtain ⟨P,R,cover,hP,H,he,all⟩ := boundary_total hd hq B h J
  refine ⟨P,R,cover,hP,H,he,?_⟩
  intro ell hell
  obtain ⟨Y,B',hB,hb,L,T,b,M,hT,hM,h⟩ := all ell hell
  refine ⟨Y,B',hB,hb,L,T,b,M,hT,hM,?_⟩
  intro ε hε
  obtain ⟨u,hu,hv⟩ := h ε hε
  refine ⟨u,hu,?_⟩
  intro s Λ ν hΛ hν
  obtain ⟨r,t,D,m,hg,hf,rest⟩ := hv s Λ ν hΛ hν
  exact ⟨r,t,D,m,hg,hf,fun j => tiled_row B R (fun σ hs => (cover σ hs).2) Y D (2*j+m),rest⟩
end RitzPk.FitV9.Linked
end
