import RitzPk.Completion.Geometry.PrismAffineMesh
import RitzPk.Completion.Geometry.PrismLocalResidual
import RitzPk.Completion.Geometry.PrismUniformResidual
import RitzPk.Completion.Public.FaithfulPrismRoutes

/-!
# From compatible curved volume cells to the G15 fitting input

Only local, scale-normalized chart regularity enters the curved mesh
premise. No secant, image domain, affine mesh or cross-interface error
bound is supplied. Choose all constants before the height shifts.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry
open scoped NNReal Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
    {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

structure CurvedBounds where
  (a b shape radius : ℝ)
  (lip curvature inverseCost : ℝ≥0)
  a_pos : 0 < a
  b_pos : 0 < b
  shape_pos : 0 < shape
  radius_pos : 0 < radius

def CurvedBounds.imageBounds (B : CurvedBounds) (A : ℝ≥0) : PrismBounds where
  a := B.a/2
  b := 2*B.b
  shape := 4*B.shape
  radius := B.radius
  lip := B.lip
  error := A
  a_pos := half_pos B.a_pos
  b_pos := mul_pos (by norm_num) B.b_pos
  shape_pos := mul_pos (by norm_num) B.shape_pos
  radius_pos := B.radius_pos
  error_nonneg := A.coe_nonneg

def prismScale (m : ℕ) : ℝ≥0 := ⟨heightScale m,(heightScale_pos m).le⟩

structure CurvedPrism (P : FixedFlowHeight Ω) (B : CurvedBounds)
    (m : ℕ) (u : E d → ℝ) where
  U : TopologicalSpace.Opens (E d)
  subgraph : (U : Set (E d)) = P.subgraph u
  charts : HasUniformLipschitzBoundary (U : Set (E d)) B.radius B.lip
  M : MappedMesh U
  faces : M.FaceToFace
  compatible : M.CompatibleMaps
  boundary : M.BoundaryFitted
  shape : M.ShapeBound B.shape
  sizes : ∀ i, B.a*heightScale m ≤ diam (M.T i).cell ∧
    diam (M.T i).cell ≤ B.b*heightScale m
  regular : Prism.CellRegular M (prismScale m) B.curvature B.inverseCost

def HasCurvedPrisms (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (B : CurvedBounds) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) (shift : ℝ), heightScale m ≤ δ →
    (∀ x ∈ frontier (P.proxy : Set (E d)),
      0 ≤ P.height x - (Q.nodal m P.height x - shift) ∧
      P.height x - (Q.nodal m P.height x - shift) ≤ δ) →
    Nonempty (CurvedPrism P B m (fun x => Q.nodal m P.height x - shift))

/-- Constants first. The same estimate works on the closure of every
admissible occupied subgraph, including different connected components. -/
theorem CurvedBounds.uniform_secants (B : CurvedBounds) :
    ∃ A : ℝ≥0, ∀ {m : ℕ} {u : E d → ℝ} (Z : CurvedPrism P B m u),
      (∀ x ∈ closure (Z.U : Set (E d)),
        dist (Prism.assembled Z.M x) x ≤ (A : ℝ)*(heightScale m)^2) ∧
      ∀ x ∈ closure (Z.U : Set (E d)), ∀ y ∈ closure (Z.U : Set (E d)),
        dist (Prism.assembled Z.M x-x) (Prism.assembled Z.M y-y) ≤
          (A : ℝ)*heightScale m*dist x y := by
  obtain ⟨K,hK⟩ := Prism.uniform_residual (d := d) B.radius B.radius_pos B.lip
    (B.inverseCost*B.curvature) B.curvature
  let A := max B.curvature K
  refine ⟨A,?_⟩
  intro m u Z
  have hm : prismScale m ≤ 1 := by
    change heightScale m ≤ (1 : ℝ)
    unfold heightScale
    exact pow_le_one₀ (by norm_num) (by norm_num)
  let g := fun x => Prism.assembled Z.M x - x
  have hcell := Z.regular.local_bounds (Y := Prism.assembled Z.M)
    (Prism.assembly_formula Z.M Z.faces Z.compatible)
  have hs (x : E d) (hx : x ∈ closure (Z.U : Set (E d))) :
      ‖g x‖ ≤ (↑(B.curvature * prismScale m ^ 2) : ℝ) := by
    rw [Z.M.cover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (hcell i x hi).1
  have hl := hK (H := prismScale m) hm Z.U.isOpen Z.charts
    (fun i => (Z.M.T i).cell) g (fun i => (Z.M.T i).compactCell.isClosed)
    (le_of_eq Z.M.cover) (fun i x hx => (hcell i x hx).2) hs
  constructor
  · intro x hx
    rw [dist_eq_norm]
    apply (hs x hx).trans
    rw [NNReal.coe_mul,NNReal.coe_pow]
    have hCA : (B.curvature : ℝ) ≤ (A : ℝ) := show B.curvature ≤ A from le_max_left _ _
    exact mul_le_mul_of_nonneg_right hCA (sq_nonneg _)
  · intro x hx y hy
    apply (hl.dist_le_mul x hx y hy).trans
    rw [NNReal.coe_mul]
    have hKA : (K : ℝ) ≤ (A : ℝ) := show K ≤ A from le_max_right _ _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKA (prismScale m).coe_nonneg) dist_nonneg

/-- The initial ambient extension on the closure certifies the actual
mesh. A later extension of the prescription on the open volume has the
same image there, so the G15 safety constants keep their original order. -/
theorem HasCurvedPrisms.fitted {B : CurvedBounds} (h : HasCurvedPrisms P Q B)
    (hd : 0 < d) : ∃ B₀ : PrismBounds, FitsNodalPrisms P Q B₀ := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨A,ha⟩ := CurvedBounds.uniform_secants (P := P) B
  obtain ⟨C,ε,_,hε,hExt⟩ := SecantAmbient.exists_uniform hd A A.coe_nonneg B.lip
  obtain ⟨δ,hδ,obtainMesh⟩ := h
  refine ⟨B.imageBounds A,min δ ε,lt_min hδ hε,?_⟩
  intro m shift hm hgap
  obtain ⟨Z⟩ := obtainMesh m shift (hm.trans (min_le_left _ _))
    (fun x hx => ⟨(hgap x hx).1,(hgap x hx).2.trans (min_le_left _ _)⟩)
  obtain ⟨hs,hr⟩ := ha Z
  obtain ⟨X⟩ := hExt (heightScale m) (heightScale_pos m).le (hm.trans (min_le_right _ _))
    (closure (Z.U : Set (E d))) (Prism.assembled Z.M) hs hr
  let D : TopologicalSpace.Opens (E d) :=
    ⟨X.map '' (Z.U : Set (E d)),X.map.isOpenMap _ Z.U.isOpen⟩
  obtain ⟨N,htop⟩ := Prism.affine_mesh Z.M Z.faces Z.compatible Z.boundary X D rfl
  have hmetric := Prism.image_metrics Z.M X B.shape_pos Z.shape Z.sizes
  refine ⟨{
    U := Z.U
    subgraph := Z.subgraph
    charts := Z.charts
    Y := Prism.assembled Z.M
    displacement := fun x hx => hs x (subset_closure hx)
    residual := fun x hx y hy => hr x (subset_closure hx) y (subset_closure hy)
    D := D
    secants := (X.image_eq (show (Z.U : Set (E d)) ⊆ closure (Z.U : Set (E d))
      from subset_closure)).symm
    mesh := N
    sizes := ?_
    shape := ?_ }⟩
  · intro s
    obtain ⟨i,hi⟩ := htop s
    rw [hi]
    exact (hmetric i).1
  · intro s
    obtain ⟨i,hi⟩ := htop s
    change 0 < physicalInradius (simplicialTopCellHull N.complex s) ∧
      diam (simplicialTopCellHull N.complex s) /
        physicalInradius (simplicialTopCellHull N.complex s) ≤ 4*B.shape
    rw [hi]
    exact (hmetric i).2

end RitzPk.Completion.Public
