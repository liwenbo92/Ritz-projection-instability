import RitzPk.Completion.Core.CanonicalInputs
import RitzPk.Certificates.ConnectedFrameObservation

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set

namespace EnclosedSeed
variable {m k : ℕ} (S : EnclosedSeed (m+1) k) (hk : 0 < k)

/-- The independent observed-pair consumer is fed by the recovered actual
facet detector. No arbitrary polynomial reproduction premise is introduced,
and no independent eigenpair is substituted after finding the detector. -/
theorem canonicalInputs_of_connected_facets (hd : 2 ≤ m+1)
    (hconn : ∀ i j : S.geometry.Cell,
      Relation.ReflTransGen (InteriorFacetLink S.geometry.frame S.geometry.cells) i j) :
    Nonempty (S.CanonicalInputs hk) := by
  obtain ⟨p, φ, hsupport, hφ, hmax, hobs⟩ :=
    S.geometry.observed_pair_of_frozenSeed_on_connected_facets
      S.traceGeometry k hk hd hconn S.frozen
  exact S.canonicalInputs_of_observed_pair hk hd p φ hsupport hφ hmax hobs

end EnclosedSeed
end RitzPk.Completion
