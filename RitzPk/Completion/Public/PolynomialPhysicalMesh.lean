import RitzPk.Polynomial.SemanticExamples
import RitzPk.Completion.Core.CompleteNodalAssembly
import RitzPk.Completion.Core.CoordinateNecessityNormalization
import RitzPk.Completion.Geometry.HostCoarseCoordinates
import RitzPk.Completion.Geometry.FixedGridNormalization
import RitzPk.Completion.Geometry.HostNullTransport
import RitzPk.Completion.Geometry.CellwiseDerivative
import RitzPk.Completion.Geometry.InverseRepresentatives
import RitzPk.Completion.Public.PolynomialChartLift

/-!
# The physical mesh of a full degree-q displacement

First interpolate the actual chart, including every face mode. On the closed
domain the resulting vector map is single valued. A small Lipschitz
extension moves the physical cells. We retain the polynomial on the
*entire* reference space as the forward representative. This distinction
is needed when differentiating at the cell boundary.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry FullMappedNodal Set Metric MeasureTheory
open scoped Classical NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def nodal (M : MappedMesh Ω) (q : ℕ) (x : E d) : E d :=
  WithLp.toLp 2 (fun t : Fin d => interpolant M q (fun y => y t) x)

def poly (M : MappedMesh Ω) (q : ℕ) (i : Fin M.n) (ξ : E d) : E d :=
  ∑ t : Fin d, (referencePiece M q (fun y => y t) i).val ξ •
    EuclideanSpace.basisFun (Fin d) ℝ t

theorem poly_apply (M : MappedMesh Ω) (q : ℕ) (i : Fin M.n) (ξ : E d) (t : Fin d) :
    poly M q i ξ t = (referencePiece M q (fun y => y t) i).val ξ := by
  simp [poly, EuclideanSpace.basisFun_apply, PiLp.single_apply,Pi.single_apply]

theorem poly_smooth (M : MappedMesh Ω) (q : ℕ) (i : Fin M.n) :
    ContDiff ℝ ⊤ (poly M q i) :=
  ContDiff.sum fun t _ => (referencePiece_contDiff M q (fun y => y t) i).smul contDiff_const

theorem nodal_on (U : FixedRealization Ω) (hq : 0 < q) (i : Fin U.mesh.n)
    {x : E d} (hx : x ∈ (U.mesh.T i).cell) :
    nodal U.mesh q x = poly U.mesh q i ((U.mesh.T i).inverse x) := by
  ext t
  rw [poly_apply]
  exact interpolant_on_cell U q hq (fun y => y t) i hx

theorem nodal_chart (U : FixedRealization Ω) (hq : 0 < q) (i : Fin U.mesh.n)
    {ξ : E d} (hξ : ξ ∈ (U.mesh.T i).refCell) :
    nodal U.mesh q ((U.mesh.T i).forward ξ) = poly U.mesh q i ξ := by
  rw [nodal_on U hq i ((U.mesh.T i).mapsForward hξ), (U.mesh.T i).leftInverse hξ]

theorem poly_node (M : MappedMesh Ω) (hq : 0 < q) (i : Fin M.n) (a : BaryIndex d q) :
    poly M q i (latticeNode (CompatibleNodal.referenceBasis M i) a) =
      PolynomialNodal.physicalNode M i a := by
  ext t
  rw [poly_apply]
  exact referencePiece_node M q hq (fun y => y t) i a

/-- Affine reproduction holds off the closed reference cell as well. -/
theorem poly_affine (M : MappedMesh Ω) (hq : 0 < q) (i : Fin M.n)
    (A : E d →ᵃ[ℝ] E d) (ha : EqOn (M.T i).forward A (M.T i).refCell) :
    poly M q i = A := by
  funext x
  ext t
  rw [poly_apply]
  let P := (Host.coordinateLinear t).toAffineMap.comp A
  let p : totalDegreeSpace d q :=
    ⟨P, totalDegreeSpace_mono hq (affineMap_mem_totalDegree_one P)⟩
  have he : referencePiece M q (fun y => y t) i = p := by
    apply latticeEval_injective (CompatibleNodal.referenceBasis M i) hq
    funext a
    have hn : latticeNode (CompatibleNodal.referenceBasis M i) a ∈ (M.T i).refCell := by
      rw [← CompatibleNodal.referenceBasis_hull]
      exact latticeNode_mem _ hq a
    exact (referencePiece_node M q hq (fun y => y t) i a).trans
      (congrArg (fun z : E d => z t) (ha hn))
  rw [he] <;> rfl

/-- The old constant two suffices for small residuals. A rough height
transport can have any fixed positive distortion. -/
structure Motion (U : FixedRealization Ω) (q : ℕ) (K : ℝ≥0 := 2) where
  positive : 0 < q
  home : E d ≃ₜ E d
  lip : LipschitzWith K home
  invLip : LipschitzWith K home.symm
  agrees : EqOn home (nodal U.mesh q) (closure (Ω : Set (E d)))

namespace Motion
variable {U : FixedRealization Ω} {K : ℝ≥0} (X : Motion U q K)

def domain : TopologicalSpace.Opens (E d) :=
  ⟨X.home '' (Ω : Set (E d)), X.home.isOpenMap _ Ω.isOpen⟩

theorem on_cell (i : Fin U.mesh.n) {x : E d} (hx : x ∈ (U.mesh.T i).cell) :
    X.home x = nodal U.mesh q x := by
  apply X.agrees
  rw [U.mesh.cover]
  exact mem_iUnion.mpr ⟨i,hx⟩

theorem chart (i : Fin U.mesh.n) {ξ : E d} (hξ : ξ ∈ (U.mesh.T i).refCell) :
    poly U.mesh q i ξ = X.home ((U.mesh.T i).forward ξ) :=
  (nodal_chart U X.positive i hξ).symm.trans (X.on_cell i ((U.mesh.T i).mapsForward hξ)).symm

theorem fixed (i : Fin U.mesh.n) (hi : U.mesh.WholeMapAffine i) :
    EqOn X.home id (U.mesh.T i).cell := by
  obtain ⟨A,hA⟩ := hi
  intro x hx
  rw [X.on_cell i hx, nodal_on U X.positive i hx, poly_affine U.mesh X.positive i A hA,
    ← hA ((U.mesh.T i).mapsInverse hx), (U.mesh.T i).rightInverse hx] <;> rfl

def tile (i : Fin U.mesh.n) : MappedCell d where
  cell := X.home '' (U.mesh.T i).cell
  compactCell := (U.mesh.T i).compactCell.image X.home.continuous
  refCell := (U.mesh.T i).refCell
  boundedRef := (U.mesh.T i).boundedRef
  forward := poly U.mesh q i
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
  forwardCont := (poly_smooth U.mesh q i).continuous.continuousOn
  inverseCont := (U.mesh.T i).inverseCont.comp X.home.symm.continuous.continuousOn (by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [Homeomorph.symm_apply_apply] using hy)
  inverseMeasurable := (U.mesh.T i).inverseMeasurable.comp X.home.symm.continuous.measurable

def raw : MappedMesh X.domain where
  n := U.mesh.n
  nPos := U.mesh.nPos
  bounded := (U.mesh.bounded.isCompact_closure.image X.home.continuous).isBounded.subset
    (Set.image_mono subset_closure)
  T := X.tile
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
    ClosedCellBiLipschitz (X.tile i) ((K:ℝ)*L) := by
  have hk : 0 < (K:ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm (by exact_mod_cast (NeZero.ne K)))
  refine ⟨mul_pos hk h.1, ?_⟩
  intro x hx y hy
  change dist x y / ((K:ℝ)*L) ≤ dist (poly U.mesh q i x) (poly U.mesh q i y) ∧
    dist (poly U.mesh q i x) (poly U.mesh q i y) ≤ (K:ℝ)*L*dist x y
  rw [X.chart i hx, X.chart i hy]
  obtain ⟨ha,hb⟩ := h.2 x hx y hy
  constructor
  · rw [mul_comm (K:ℝ), ← div_div]
    exact (div_le_iff₀ hk).mpr
      (by rw [mul_comm]; exact ha.trans (X.lower _ _))
  · rw [mul_assoc]
    exact (X.upper _ _).trans (mul_le_mul_of_nonneg_left hb hk.le)

end Motion
end RitzPk.Completion.Public.PolynomialHistory.NodalImage
