import RitzPk.Geometry.MappedMeshes
import RitzPk.Seeds.PhysicalFrame

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal Distributions
variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- Full H¹ local probes, *without* a Dirichlet boundary condition.
The weak derivative is on the actual open patch; both fields are actual
restricted L² classes. A separately proved gluing/restriction theorem is
needed to identify these with compatible polynomial tuples. -/
structure FreeMappedProbe (M : MappedMesh D) (degree : Fin M.n → ℕ) where
  value : Lp ℝ 2 (volume.restrict (D : Set (E d)))
  gradient : Lp (E d) 2 (volume.restrict (D : Set (E d)))
  polynomial : ∀ i, ∃ c : Coefficients d (degree i),
    value =ᵐ[volume.restrict ((M.T i).cell ∩ (D : Set (E d)))] (M.T i).physicalPolynomial c
  weak : ∀ (φ : TestFunction D ℝ ⊤) (v : E d),
    (∫ x in (D : Set (E d)), value x * fderiv ℝ (φ : E d → ℝ) x v) =
      -(∫ x in (D : Set (E d)), inner ℝ (gradient x) v * φ x)

def freeMappedSup {M : MappedMesh D} {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree) : ℝ≥0∞ :=
  eLpNorm (v.value : E d → ℝ) ∞ (volume.restrict (D : Set (E d)))

def freeMappedPair {M : MappedMesh D} {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree) (z : H01 D) : ℝ :=
  ∫ x in (D : Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x)

/-- The original normalized host chart must be retained literally on the
new reference cells. Geometric face preservation is part of the output.
The ref chart is a single actual simplex, not an unrelated physical mesh. -/
structure NormalizedHost (d : ℕ) where
  U : TopologicalSpace.Opens (E d)
  refDomain : TopologicalSpace.Opens (E d)
  referenceMesh : BoundaryFittedMesh refDomain
  chart : MappedCell d
  refVertices : Fin (d+1) → E d
  refIndependent : AffineIndependent ℝ refVertices
  refSimplex : chart.refCell = convexHull ℝ (range refVertices)
  refEq : chart.refCell = closure (refDomain : Set (E d))
  physEq : chart.cell = closure (U : Set (E d))
  L : ℝ
  Lpos : 0 < L
  biLip : ∀ x ∈ chart.refCell, ∀ y ∈ chart.refCell,
    dist x y / L ≤ dist (chart.forward x) (chart.forward y) ∧
      dist (chart.forward x) (chart.forward y) ≤ L*dist x y

structure UnchangedHostSubdivision (H : NormalizedHost d) where
  refMesh : BoundaryFittedMesh H.refDomain
  mapped : MappedMesh H.U
  boundarySame : traceFaceSets refMesh (frontier (H.refDomain : Set (E d))) =
    traceFaceSets H.referenceMesh (frontier (H.refDomain : Set (E d)))
  referenceCell : Fin mapped.n ≃ simplicialTopCells refMesh.complex
  subChart : ∀ i, ∃ A : E d →ᵃ[ℝ] E d,
    BijOn A (mapped.T i).refCell (simplicialTopCellHull refMesh.complex (referenceCell i)) ∧
    EqOn (mapped.T i).forward (H.chart.forward ∘ A) (mapped.T i).refCell
  faceToFace : mapped.FaceToFace
  mapsMatch : mapped.CompatibleMaps
  boundaryFit : mapped.BoundaryFitted

/-- Exact canonical signed input at its actual signal, H (10.1). The
canonical affine producer must prove `fullReaction` on free matched
polynomial fields (not on the zero-boundary trial space alone). -/
structure CanonicalHostInput (Q : TopologicalSpace.Opens (E d)) (k : ℕ)
    (h s s₀ Cm Cz Cw Cr κ : ℝ) where
  mesh : BoundaryFittedMesh Q
  boundaryTemplate : BoundaryFittedMesh Q
  boundaryFixed : traceFaceSets mesh (frontier (Q : Set (E d))) =
    traceFaceSets boundaryTemplate (frontier (Q : Set (E d)))
  bounded : Bornology.IsBounded (Q : Set (E d))
  shape : mesh.ShapeBound κ
  hPos : 0 < h
  hLeOne : h ≤ 1
  minBound : Cm*h ≤ mesh.minDiameter
  w : TestFunction Q ℝ ⊤
  z : simplicialFullPk Q k mesh.complex
  unit : eLpNorm (w : E d → ℝ) ∞ (volume.restrict (Q : Set (E d))) = 1
  actualSignal : H01_dirichlet Q (H01_test Q w) z = s
  signalLower : s₀ ≤ s
  signalPos : 0 < s₀
  dualEnergy : ‖H01_gradient Q z‖ ≤ Cz
  gradientFinite : eLpNorm (H01_gradient Q (H01_test Q w) : E d → E d) ∞ (volume.restrict (Q : Set (E d))) ≠ ⊤
  sourceGradient : (eLpNorm (H01_gradient Q (H01_test Q w) : E d → E d) ∞ (volume.restrict (Q : Set (E d)))).toReal ≤ Cw/h
  -- Use the actual local complete free field and its polynomial gradient.
  fullReaction : letI : Fintype (simplicialTopCells mesh.complex) :=
      (simplicialTopCells_finite mesh.complex mesh.finite_faces).fintype
    ∀ p : matchedLocalPk (fun _ : simplicialTopCells mesh.complex => k) (simplicialTopCellHull mesh.complex),
    ∀ M : ℝ, 0 ≤ M → (∀ i x, x ∈ simplicialTopCellHull mesh.complex i → |(p.val i).val x| ≤ M) →
      |∑ i, ∫ x in simplicialTopCellHull mesh.complex i,
        inner ℝ (gradient (p.val i).val x) (H01_gradient Q z x)| ≤ Cr*M

/-- The signed H (10.2) output; the reference minimum and actual
physical reaction are both literal. This is a *producer type*, not a
proved existence declaration. -/
structure HostCompletion (H : NormalizedHost d) (k : ℕ) (h s c C κref κphys : ℝ) where
  sub : UnchangedHostSubdivision H
  shapeRef : sub.refMesh.ShapeBound κref
  shapePhys : sub.mapped.ShapeBound κphys
  w : TestFunction H.U ℝ ⊤
  z : (sub.mapped.pkStage k).V
  unit : eLpNorm (w : E d → ℝ) ∞ (volume.restrict (H.U : Set (E d))) = 1
  signal : s/2 ≤ H01_dirichlet H.U (H01_test H.U w) z.val
  sourceEnergy : ‖H01_gradient H.U (H01_test H.U w)‖ ≤ C*s/h
  minReference : c*h^3/s ≤ sub.refMesh.minDiameter
  reaction : ∀ v : FreeMappedProbe sub.mapped (fun _ => k), freeMappedSup v ≠ ⊤ →
    |freeMappedPair v z.val| ≤ C*(freeMappedSup v).toReal

/-- The canonical calibrated schedule yields exactly the distinct
nonlinear-host size and energy bases from H §10. No affine-reservoir
constants are identified with these. -/
theorem host_calibrated_bases (τ a c C γ : ℝ) (D₀ b J : ℕ)
    (hτ : 0 < τ) (ha : 0 < a) (hγ : 0 < γ) :
    c*(τ^(D₀+b*J))^3/(a*γ^J) = (c*τ^(3*D₀)/a)*(τ^(3*b)/γ)^J ∧
    C*(a*γ^J)/(τ^(D₀+b*J)) = (C*a/τ^D₀)*(γ/τ^b)^J := by
  constructor <;> rw [pow_add,pow_mul] <;> simp only [mul_pow,div_pow,← pow_mul] <;>
    field_simp [hτ.ne',ha.ne',hγ.ne'] <;> ring
end RitzPk
