import RitzPk.Completion.Public.FlowConstruction
import RitzPk.Completion.Geometry.GaugeRealization

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.P18
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem flow_with_hierarchy (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ P : FixedFlowHeight Ω, Nonempty (SurfaceP1Hierarchy P.proxy) := by
  have hp : 0 < d := by omega
  obtain ⟨A⟩ := roughGauge_exists hp hΩ hne hLip
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨P,hP⟩ := fixed_flow_with_proxy hp hΩ hne B
  obtain ⟨R⟩ := B.proxy_realization hp hΩ hne
  have hR : Nonempty (BoundaryRegularRealization P.proxy 2) := by
    rw [hP]
    exact ⟨R⟩
  obtain ⟨S⟩ := hR
  obtain ⟨Q,_⟩ := SurfaceP1Hierarchy.exists_hierarchy_C2 hd (P.proxySmooth 2) S
  exact ⟨P,⟨Q⟩⟩

end RitzPk.Completion.Public
