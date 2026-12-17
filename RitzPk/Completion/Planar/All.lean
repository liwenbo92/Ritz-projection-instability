import RitzPk.Completion.Planar.Spectrum
import RitzPk.Completion.Planar.FacetConnectivity

/-!
# Planar all-degree physical seed exports

The seed exports use the physical expanding response pair and the facet
connectivity of that same enclosing model.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- Assemble the existing physical frozen-seed API only after an expanding
pair of this exact stationary response has been produced. -/
def frozenOfExpanding (R : PhysicalModel alpha p) (hk : 0 < k)
    (hex : Nonempty (ExpandingPair (X := R.geometry.Trace R.traceGeometry k) (R.aggregate k hk))) :
    R.geometry.FrozenSeed R.traceGeometry k where
  compactCells := R.compactCells
  traceGate := R.geometry.fullTraceGateFromMesh R.traceGeometry k hk
  β := R.signs k
  normalized := R.sign_normalized k
  bounded := fun i => (R.abs_signs k i).le
  derivativeGate := R.derivative_gate k
  finiteGauge := inferInstance
  finiteTrace := inferInstance
  expanding := by
    change Nonempty (ExpandingPair (X := R.geometry.Trace R.traceGeometry k) (R.aggregate k hk))
    exact hex

/-- The enclosing simplex and ordinary cap are those of the expanding model.
No separate enclosure is attached after forgetting the physical geometry. -/
def enclosedOfExpanding (R : PhysicalModel alpha p) (hk : 0 < k)
    (hex : Nonempty (ExpandingPair (X := R.geometry.Trace R.traceGeometry k) (R.aggregate k hk))) : EnclosedSeed 2 k where
  geometry := R.geometry
  traceGeometry := R.traceGeometry
  frozen := frozenOfExpanding R hk hex
  capConnected := R.capConnected
  outerVertices := R.outerVertices
  outerIndependent := R.outerIndependent
  outerHull := R.outerHull
  outerActual := R.outerActual

/-- Retain the actual model's analytic facet graph when constructing the
enclosed seed. The seed and graph refer to the very same physical cells;
no additional premise is imposed on the public all-degree constructor. -/
theorem enclosedSeedWithFacetsExists (k : ℕ) (hk : 1 ≤ k) :
    ∃ S : EnclosedSeed 2 k, ∀ i j : S.geometry.Cell,
      Relation.ReflTransGen (InteriorFacetLink S.geometry.frame S.geometry.cells) i j := by
  have hk' : 0 < k := by omega
  obtain ⟨alpha,p,R,hex⟩ := positiveExpandingMember_exists k hk'
  exact ⟨enclosedOfExpanding R hk' hex, R.analyticFacet_connected⟩

/-- Main planar constructor, for every fixed degree k≥1. Its original
public type is retained as the seed projection of the stronger result. -/
theorem enclosedSeedExists (k : ℕ) (hk : 1 ≤ k) : Nonempty (EnclosedSeed 2 k) := by
  obtain ⟨S, _⟩ := enclosedSeedWithFacetsExists k hk
  exact ⟨S⟩

/-- Compatibility export to the recovered seed-existence proposition. -/
theorem physicalSeedExists (k : ℕ) (hk : 1 ≤ k) : PhysicalSeedExists 2 k := by
  obtain ⟨S⟩ := enclosedSeedExists k hk
  exact S.physicalSeedExists

end RitzPk.Completion.Planar
