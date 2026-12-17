import RitzPk.Certificates.CanonicalHostProducer

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set

structure EnclosedSeed (d k : ℕ) where
  geometry : PhysicalFrameGeometry d
  traceGeometry : geometry.TraceGeometry
  frozen : geometry.FrozenSeed traceGeometry k
  capConnected : ∀ i j : geometry.CapCell, Relation.ReflTransGen
    (fun i j => ∃ x, x ∈ geometry.capCells i ∧ x ∈ geometry.capCells j) i j
  outerVertices : Fin (d + 1) → E d
  outerIndependent : AffineIndependent ℝ outerVertices
  outerHull : closure (geometry.outer : Set (E d)) = convexHull ℝ (range outerVertices)
  outerActual : (geometry.outer : Set (E d)) =
    interior (closure (geometry.outer : Set (E d)))

namespace EnclosedSeed
variable {d k : ℕ} (S : EnclosedSeed d k)

theorem outerConvex : Convex ℝ (closure (S.geometry.outer : Set (E d))) := by
  rw [S.outerHull]
  exact convex_convexHull ℝ _

include S in
theorem physicalSeedExists : PhysicalSeedExists d k :=
  ⟨S.geometry, S.traceGeometry, ⟨S.frozen⟩⟩

end EnclosedSeed
end RitzPk.Completion
