import RitzPk.TideV9Prism
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

structure Drift (D : TopologicalSpace.Opens (E d)) (K : ℝ≥0) where
  home : E d ≃ₜ E d
  lip : LipschitzWith K home
  invLip : LipschitzWith K home.symm

namespace Drift
variable {U : FixedRealization Ω} {K : ℝ≥0} (X : Drift Ω K)

def domain : TopologicalSpace.Opens (E d) :=
  ⟨X.home '' (Ω : Set (E d)), X.home.isOpenMap _ Ω.isOpen⟩

def rep (U : FixedRealization Ω) (i : Fin U.mesh.n) := X.home ∘ (U.mesh.T i).forward

theorem chart (i : Fin U.mesh.n) {ξ : E d} (_hξ : ξ ∈ (U.mesh.T i).refCell) :
    X.rep U i ξ = X.home ((U.mesh.T i).forward ξ) := rfl

variable (U : FixedRealization Ω)
def tile (i : Fin U.mesh.n) : MappedCell d where
  cell := X.home '' (U.mesh.T i).cell
  compactCell := (U.mesh.T i).compactCell.image X.home.continuous
  refCell := (U.mesh.T i).refCell
  boundedRef := (U.mesh.T i).boundedRef
  forward := X.rep U i
  inverse := (U.mesh.T i).inverse ∘ X.home.symm
  mapsForward := fun ξ hξ => ⟨_, (U.mesh.T i).mapsForward hξ, (X.chart i hξ).symm⟩
  mapsInverse := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using (U.mesh.T i).mapsInverse hy
  leftInverse := by
    intro ξ hξ
    rw [Function.comp_apply, X.chart i hξ, X.home.symm_apply_apply, (U.mesh.T i).leftInverse hξ]
  rightInverse := by
    rintro _ ⟨y,hy,rfl⟩
    rw [Function.comp_apply, X.home.symm_apply_apply, X.chart i ((U.mesh.T i).mapsInverse hy),
      (U.mesh.T i).rightInverse hy]
  forwardCont := X.home.continuous.comp_continuousOn (U.mesh.T i).forwardCont
  inverseCont := (U.mesh.T i).inverseCont.comp X.home.symm.continuous.continuousOn (by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [Homeomorph.symm_apply_apply] using hy)
  inverseMeasurable := (U.mesh.T i).inverseMeasurable.comp X.home.symm.continuous.measurable

def raw : MappedMesh X.domain where
  n := U.mesh.n
  nPos := U.mesh.nPos
  bounded := (U.mesh.bounded.isCompact_closure.image X.home.continuous).isBounded.subset
    (Set.image_mono subset_closure)
  T := X.tile U
  vertices := U.mesh.vertices
  independent := U.mesh.independent
  refSimplex := U.mesh.refSimplex
  interiorsFit := by
    intro i
    change interior (X.home '' (U.mesh.T i).cell) ⊆ X.home '' (Ω : Set (E d))
    rw [← X.home.image_interior]
    exact image_mono (U.mesh.interiorsFit i)
  interiorsNonempty := by
    intro i
    change (interior (X.home '' (U.mesh.T i).cell)).Nonempty
    rw [← X.home.image_interior]
    exact (U.mesh.interiorsNonempty i).image _
  cover := by
    change closure (X.home '' (Ω : Set (E d))) = ⋃ i, X.home '' (U.mesh.T i).cell
    rw [← X.home.image_closure, U.mesh.cover, Set.image_iUnion]
  aeDisjoint := by
    intro i j hij
    change volume ((X.home '' (U.mesh.T i).cell) ∩ (X.home '' (U.mesh.T j).cell)) = 0
    rw [← Set.image_inter X.home.injective]
    exact Host.lipschitzOn_image_null X.lip.lipschitzOnWith (U.mesh.aeDisjoint hij)

theorem upper (x y : E d) : dist (X.home x) (X.home y) ≤ (K:ℝ) * dist x y := by
  simpa using X.lip.dist_le_mul x y

theorem lower (x y : E d) : dist x y ≤ (K:ℝ) * dist (X.home x) (X.home y) := by
  simpa using X.invLip.dist_le_mul (X.home x) (X.home y)

theorem tile_bound [NeZero K] (i : Fin U.mesh.n) {L : ℝ}
    (h : ClosedCellBiLipschitz (U.mesh.T i) L) :
    ClosedCellBiLipschitz (X.tile U i) ((K:ℝ)*L) := by
  have hk : 0 < (K:ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm (by exact_mod_cast (NeZero.ne K)))
  refine ⟨mul_pos hk h.1, ?_⟩
  intro x hx y hy
  change dist x y / ((K:ℝ)*L) ≤ dist (X.rep U i x) (X.rep U i y) ∧
    dist (X.rep U i x) (X.rep U i y) ≤ (K:ℝ)*L*dist x y
  rw [X.chart i hx, X.chart i hy]
  obtain ⟨ha,hb⟩ := h.2 x hx y hy
  constructor
  · rw [mul_comm (K:ℝ), ← div_div]
    exact (div_le_iff₀ hk).mpr
      (by rw [mul_comm]; exact ha.trans (X.lower _ _))
  · rw [mul_assoc]
    exact (X.upper _ _).trans (mul_le_mul_of_nonneg_left hb hk.le)

theorem raw_face (i : Fin U.mesh.n) (s : Finset (Fin (d+1))) :
    (X.raw U).physicalFace i s = X.home '' U.mesh.physicalFace i s := by
  rw [MappedMesh.physicalFace, MappedMesh.physicalFace, image_image]
  exact Set.image_congr (fun _ hx => X.chart i (CompatibleNodal.referenceFace_subset U.mesh i s hx))

theorem frontier_eq :
    X.home '' frontier (Ω : Set (E d)) = frontier (X.domain : Set (E d)) :=
  X.home.image_frontier _

def rawRealization [NeZero K] : FixedRealization X.domain where
  mesh := X.raw U
  faceToFace := by
    intro i j hij
    obtain ⟨s,t,hs,ht⟩ := U.faceToFace i j hij
    refine ⟨s,t,?_,?_⟩
    · rw [X.raw_face, ← hs, image_inter X.home.injective]
      rfl
    · rw [X.raw_face, ← ht, image_inter X.home.injective]
      rfl
  compatible := by
    intro i j hij s t hs ht
    have hc : ((X.raw U).T i).cell ∩ ((X.raw U).T j).cell =
        X.home '' ((U.mesh.T i).cell ∩ (U.mesh.T j).cell) := by
      rw [image_inter X.home.injective]
      rfl
    rw [X.raw_face, hc] at hs ht
    obtain ⟨A,hA,he⟩ := U.compatible i j hij s t
      (X.home.injective.image_injective hs) (X.home.injective.image_injective ht)
    refine ⟨A,hA,?_⟩
    intro x hx
    change X.rep U j (A x) = X.rep U i x
    rw [X.chart j (CompatibleNodal.referenceFace_subset U.mesh j t (hA.mapsTo hx)),
      X.chart i (CompatibleNodal.referenceFace_subset U.mesh i s hx)]
    exact congrArg X.home (he hx)
  boundaryFitted := by
    intro y hy
    rw [← X.frontier_eq] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨i,s,hxi,hs⟩ := U.boundaryFitted x hx
    refine ⟨i,s,?_,?_⟩
    · rw [X.raw_face]
      exact mem_image_of_mem X.home hxi
    · rw [X.raw_face, ← X.frontier_eq]
      exact image_mono hs
  chartBound i := (K:ℝ) * U.chartBound i
  chartBiLipschitz i := X.tile_bound U i (U.chartBiLipschitz i)

def lift : ChartLift U.mesh (X.raw U) (Equiv.refl _) K where
  home := X.home
  image := rfl
  lip := X.lip
  invLip := X.invLip
  image_cell _ := rfl
  changeRef _ := AffineEquiv.refl _ _
  coordinate i x _ := by
    change (U.mesh.T i).inverse x = (U.mesh.T i).inverse (X.home.symm (X.home x))
    rw [Homeomorph.symm_apply_apply]

end Drift
end RitzPk.FitV9.Tube.Fold
end
