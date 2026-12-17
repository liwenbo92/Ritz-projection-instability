import RitzPk.Completion.Public.PolynomialIntrinsicClock
import RitzPk.Completion.Public.VolumeTraceRefinement

/-! An actual closed-cell mesh image for any regular ambient representatives.
The physical inverse uses the old inverse on the image. Smooth extensions
of the inverse require a separate construction. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : BoundaryPresentation Ω q} {U : FixedRealization Ω}

/-- A fixed-domain intermediate change, before choosing any solution degree. -/
structure RegularImage (q : ℕ) (U : FixedRealization Ω) where
  home : E d ≃ₜ E d
  lip : LipschitzWith 2 home
  invLip : LipschitzWith 2 home.symm
  onto : home '' (Ω : Set (E d)) = (Ω : Set (E d))
  fixed : ∀ x ∈ frontier (Ω : Set (E d)), home x = x
  g : Fin U.mesh.n → E d → E d
  regular : ∀ i x, x ∈ (U.mesh.T i).refCell → ContDiffAt ℝ q (g i) x
  chart : ∀ i, ∀ ⦃x⦄, x ∈ (U.mesh.T i).refCell → g i x = home ((U.mesh.T i).forward x)

namespace RegularImage
variable (X : RegularImage q U)

def tile (i : Fin U.mesh.n) : MappedCell d where
  cell := X.home '' (U.mesh.T i).cell
  compactCell := (U.mesh.T i).compactCell.image X.home.continuous
  refCell := (U.mesh.T i).refCell
  boundedRef := (U.mesh.T i).boundedRef
  forward := X.g i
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
  forwardCont := fun x hx => (X.regular i x hx).continuousAt.continuousWithinAt
  inverseCont := (U.mesh.T i).inverseCont.comp X.home.symm.continuous.continuousOn (by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [Homeomorph.symm_apply_apply] using hy)
  inverseMeasurable := (U.mesh.T i).inverseMeasurable.comp X.home.symm.continuous.measurable

def raw : MappedMesh Ω where
  n := U.mesh.n
  nPos := U.mesh.nPos
  bounded := U.mesh.bounded
  T := X.tile
  vertices := U.mesh.vertices
  independent := U.mesh.independent
  refSimplex := U.mesh.refSimplex
  interiorsFit := by
    intro i
    change interior (X.home '' (U.mesh.T i).cell) ⊆ (Ω : Set (E d))
    rw [← X.home.image_interior]
    exact (image_mono (U.mesh.interiorsFit i)).trans X.onto.subset
  interiorsNonempty := by
    intro i
    change (interior (X.home '' (U.mesh.T i).cell)).Nonempty
    rw [← X.home.image_interior]
    exact (U.mesh.interiorsNonempty i).image _
  cover := by
    change closure (Ω : Set (E d)) = ⋃ i, X.home '' (U.mesh.T i).cell
    exact (congrArg closure X.onto).symm.trans (by
      rw [← X.home.image_closure,U.mesh.cover,Set.image_iUnion])
  aeDisjoint := by
    intro i j hij
    change volume ((X.home '' (U.mesh.T i).cell) ∩ (X.home '' (U.mesh.T j).cell)) = 0
    rw [← Set.image_inter X.home.injective]
    exact Host.lipschitzOn_image_null X.lip.lipschitzOnWith (U.mesh.aeDisjoint hij)

theorem upper (x y : E d) : dist (X.home x) (X.home y) ≤ 2 * dist x y := by
  simpa using X.lip.dist_le_mul x y

theorem lower (x y : E d) : dist x y ≤ 2 * dist (X.home x) (X.home y) := by
  simpa using X.invLip.dist_le_mul (X.home x) (X.home y)

theorem tile_bound (i : Fin U.mesh.n) {L : ℝ}
    (h : ClosedCellBiLipschitz (U.mesh.T i) L) :
    ClosedCellBiLipschitz (X.tile i) (2*L) := by
  refine ⟨mul_pos (by norm_num) h.1, ?_⟩
  intro x hx y hy
  change dist x y / (2*L) ≤ dist (X.g i x) (X.g i y) ∧
    dist (X.g i x) (X.g i y) ≤ 2*L*dist x y
  rw [X.chart i hx, X.chart i hy]
  obtain ⟨ha,hb⟩ := h.2 x hx y hy
  constructor
  · rw [mul_comm (2:ℝ), ← div_div]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (by rw [mul_comm]; exact ha.trans (X.lower _ _))
  · rw [mul_assoc]
    exact (X.upper _ _).trans (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem raw_face (i : Fin U.mesh.n) (s : Finset (Fin (d+1))) :
    X.raw.physicalFace i s = X.home '' U.mesh.physicalFace i s := by
  rw [MappedMesh.physicalFace, MappedMesh.physicalFace, image_image]
  exact Set.image_congr (fun _ hx => X.chart i (CompatibleNodal.referenceFace_subset U.mesh i s hx))

theorem frontier_eq :
    X.home '' frontier (Ω : Set (E d)) = frontier (Ω : Set (E d)) :=
  (X.home.image_frontier _).trans (congrArg frontier X.onto)

def rawRealization : FixedRealization Ω where
  mesh := X.raw
  faceToFace := by
    intro i j hij
    obtain ⟨s,t,hs,ht⟩ := U.faceToFace i j hij
    refine ⟨s,t,?_,?_⟩
    · rw [X.raw_face, ← hs, image_inter X.home.injective] <;> rfl
    · rw [X.raw_face, ← ht, image_inter X.home.injective] <;> rfl
  compatible := by
    intro i j hij s t hs ht
    have hc : (X.raw.T i).cell ∩ (X.raw.T j).cell =
        X.home '' ((U.mesh.T i).cell ∩ (U.mesh.T j).cell) := by
      rw [image_inter X.home.injective] <;> rfl
    rw [X.raw_face, hc] at hs ht
    obtain ⟨A,hA,he⟩ := U.compatible i j hij s t
      (X.home.injective.image_injective hs) (X.home.injective.image_injective ht)
    refine ⟨A,hA,?_⟩
    intro x hx
    change X.g j (A x) = X.g i x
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
  chartBound i := 2 * U.chartBound i
  chartBiLipschitz i := X.tile_bound i (U.chartBiLipschitz i)

theorem finite_regular (hq : 1 ≤ q) (i : Fin U.mesh.n) :
    Nonempty (RegularCellExtension (X.raw.T i) q) := by
  let V := {x | ContDiffAt ℝ q (X.g i) x}
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (show ContDiffAt ℝ q (X.g i) x from hx).eventually
      (fun h => (show (q : ℕ∞) ≠ ⊤ by simp) (WithTop.coe_injective h))
  have hi : (X.raw.T i).refCell ⊆ V := fun x hx => X.regular i x hx
  have hr : ContDiffOn ℝ q (X.g i) V := fun x hx =>
    (show ContDiffAt ℝ q (X.g i) x from hx).contDiffWithinAt
  exact ⟨CellwiseLift.regularCell X.rawRealization i hq V ho hi hr⟩

end RegularImage
end RitzPk.Completion.Public.PolynomialHistory
