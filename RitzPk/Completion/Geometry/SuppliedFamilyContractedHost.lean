import RitzPk.Completion.Geometry.SuppliedFamilyNormalizedHost
import RitzPk.Completion.Geometry.SuppliedFamilyCanonicalInputs
import RitzPk.Completion.Geometry.HostContractedChart

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped Classical Distributions

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}
  {B : BoundaryFittedMesh Q} {L : ℝ}

theorem signedHost_referenceInterior (H : SignedHostClass Q B L) :
    (H.host.refDomain:Set (E d))=interior H.host.chart.refCell := by
  rw [H.sameReference]
  exact H.referenceInterior

theorem signedHost_forwardInterior (H : SignedHostClass Q B L) :
    MapsTo H.host.chart.forward (interior H.host.chart.refCell)
      (interior H.host.chart.cell) := by
  rw [← H.referenceInterior,← H.physicalInterior]
  exact H.mapsInterior

/-- The original normalized host constructor is used directly. Its
forward chart is the old nonlinear chart composed with one fixed strict
reference homothety; the canonical input is not rescaled or reindexed. -/
def contractedCanonicalHost (H : SignedHostClass Q B L)
    (p : E d) (hp : p∈(Q:Set (E d)))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) : NormalizedHost d :=
  Host.contractedHost H.host (signedHost_referenceInterior H)
    (signedHost_forwardInterior H) p (H.referenceInterior ▸ hp) δ hδ hδ1

def contractedSignedHost (H : SignedHostClass Q B L)
    (p : E d) (hp : p∈(Q:Set (E d)))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) : SignedHostClass Q B (L/δ) where
  host := contractedCanonicalHost H p hp δ hδ hδ1
  sameReference := H.sameReference
  sameBoundaryMesh := H.sameBoundaryMesh
  referenceInterior := H.referenceInterior
  physicalInterior := Host.affineCoreCell_interior H.host (signedHost_referenceInterior H)
    (signedHost_forwardInterior H) (Host.innerHomothety p δ hδ)
    (Host.innerHomothety_inside H.host (H.referenceInterior ▸ hp) hδ hδ1)
  mapsInterior := by
    simpa only [H.sameReference] using!
      Host.affineCore_mapsInterior H.host (signedHost_referenceInterior H)
        (signedHost_forwardInterior H) (Host.innerHomothety p δ hδ)
        (Host.innerHomothety_inside H.host (H.referenceInterior ▸ hp) hδ hδ1)
  mapsInverseInterior := by
    simpa only [H.sameReference] using!
      Host.affineCore_mapsInverseInterior H.host (signedHost_referenceInterior H)
        (signedHost_forwardInterior H) (Host.innerHomothety p δ hδ)
        (Host.innerHomothety_inside H.host (H.referenceInterior ▸ hp) hδ hδ1)
  metricBound := Host.contractedHost_metric_bound H.host (signedHost_referenceInterior H)
    (signedHost_forwardInterior H) p (H.referenceInterior ▸ hp) δ hδ hδ1 H.metricBound

theorem contractedSignedHost_forward (H : SignedHostClass Q B L)
    (p : E d) (hp : p∈(Q:Set (E d)))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) (x : E d) :
    (contractedSignedHost H p hp δ hδ hδ1).host.chart.forward x=
      H.host.chart.forward (Host.innerHomothety p δ hδ x) := rfl

theorem contractedSignedHost_inverse (H : SignedHostClass Q B L)
    (p : E d) (hp : p∈(Q:Set (E d)))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) (x : E d) :
    (contractedSignedHost H p hp δ hδ hδ1).host.chart.inverse x=
      (Host.innerHomothety p δ hδ).symm (H.host.chart.inverse x) := rfl

theorem contractedSignedHost_cell (H : SignedHostClass Q B L)
    (p : E d) (hp : p∈(Q:Set (E d)))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) :
    (contractedSignedHost H p hp δ hδ hδ1).host.chart.cell=
      H.host.chart.forward '' (Host.innerHomothety p δ hδ '' H.host.chart.refCell) := rfl

/-- The ENTIRE closed physical core, including a later H01 dual's full
support after inclusion, lies strictly inside the outer normalized host. -/
theorem contractedSignedHost_compact_inside (H : SignedHostClass Q B L)
    (p : E d) (hp : p∈(Q:Set (E d)))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) :
    (contractedSignedHost H p hp δ hδ hδ1).host.chart.cell⊆(H.host.U:Set (E d)) :=
  Host.affineCore_compact_inside H.host (signedHost_forwardInterior H)
    (Host.innerHomothety p δ hδ)
    (Host.innerHomothety_inside H.host (H.referenceInterior ▸ hp) hδ hδ1)
    H.physicalInterior

theorem contractedSignedHost_domain_le (H : SignedHostClass Q B L)
    (p : E d) (hp : p∈(Q:Set (E d)))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) :
    (contractedSignedHost H p hp δ hδ hδ1).host.U≤H.host.U := by
  intro x hx
  apply contractedSignedHost_compact_inside H p hp δ hδ hδ1
  rw [(contractedSignedHost H p hp δ hδ hδ1).host.physEq]
  exact subset_closure hx

/-- Exact actual local completion on the contracted chart. The fixed
contraction changes the H10 constants through L/δ, and changes neither
the canonical input nor its original doubled generation. This theorem
has the explicit original open G-H10 transitive dependency. -/
theorem uniform_contracted_canonical_host_bases {k : ℕ}
    (S : EnclosedSeed d k) (hk : 0<k) (I : S.CanonicalInputs hk) (hd : 2≤d)
    (L : ℝ) (hL : 1≤L)
    (p : E d) (hp : p∈(S.geometry.outer:Set (E d)))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ c C κref κphys minimum energy ρ Benergy : ℝ,
      0<c ∧ 0<C ∧ 0<κref ∧ 0<κphys ∧ 0<minimum ∧ 0<energy ∧
      0<ρ ∧ ρ<1 ∧ 1<Benergy ∧
      ρ=I.ratio^(6*I.slope)/I.growth ∧
      Benergy=I.growth/I.ratio^(2*I.slope) ∧
      ∀ H : SignedHostClass S.geometry.outer (S.geometry.completedMesh 0) L,
        ∀ J : ℕ, ∃ P : HostCompletion
          (contractedSignedHost H p hp δ hδ hδ1).host k
          (I.ratio^(2*(I.intercept+I.slope*J)))
          (I.signal*I.growth^J) c C κref κphys,
          minimum*ρ^J≤P.sub.refMesh.minDiameter ∧
          ‖H01_gradient (contractedSignedHost H p hp δ hδ hδ1).host.U
            (H01_test _ P.w)‖≤energy*Benergy^J := by
  have hbound : 1≤L/δ := (le_div_iff₀ hδ).mpr (by
    simpa only [one_mul] using hδ1.le.trans hL)
  obtain ⟨c,C,κref,κphys,minimum,energy,ρ,Benergy,
    hc,hC,hκref,hκphys,hminimum,henergy,hρ,hρ1,hB,hρeq,hBeq,hproduce⟩ :=
    uniform_canonical_host_bases S hk I hd (L/δ) hbound
  refine ⟨c,C,κref,κphys,minimum,energy,ρ,Benergy,
    hc,hC,hκref,hκphys,hminimum,henergy,hρ,hρ1,hB,hρeq,hBeq,?_⟩
  intro H J
  exact hproduce (contractedSignedHost H p hp δ hδ hδ1) J

end RitzPk.Completion.Geometry.SuppliedFamily
