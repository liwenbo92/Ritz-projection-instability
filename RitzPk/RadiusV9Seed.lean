import RitzPk.RadiusV9Equiv
import RitzPk.CapV9Seed
noncomputable section
set_option autoImplicit false
namespace RitzPk.PhysicalFrameGeometry
open RitzMain.Analysis.Sobolev Set MeasureTheory Completion
open scoped BigOperators Distributions ENNReal

theorem spectral_criterion_v09 {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k)
    (G : PhysicalFrameGeometry d) (g : G.TraceGeometry)
    (hc : ∀ i j : G.CapCell, Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)
    (p : Fin (d+1) → E d) (hp : AffineIndependent ℝ p)
    (hh : closure (G.outer : Set (E d)) = convexHull ℝ (range p))
    (ho : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))
    (β : Fin G.count → ℝ) (hn : ∃ i, |β i| = 1) (hb : ∀ i, |β i| ≤ 1)
    (hg : (∑ i, (G.child i).ratio^(d-2) * |β i| * (G.child i).ratio) ≤ 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι ℝ (G.Trace g k))
    (hρ : let F := G.meshResponseFrame g k hk
          let M := childSum (F.transfer F.stationaryResponse)
            (fun i => (G.child i).ratio^(d-2)*β i)
          1 < spectralRadius ℂ ((LinearMap.toMatrix B B M).map Complex.ofReal)) :
    let S := (G.meshResponseFrame g k hk).stationaryResponse
    ∃ (b D₀ : ℕ) (γ c₀ C₀ a₀ ρ κ : ℝ),
      1 < γ ∧ 1 ≤ b ∧ 1 ≤ D₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧ 0 < a₀ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧
      ∀ J : ℕ, let D := 2*(D₀+b*J);
        (G.completedMesh D).ShapeBound κ ∧ a₀*ρ^J ≤ (G.completedMesh D).minDiameter ∧
        ∃ (w : TestFunction G.outer ℝ ⊤) (z : G.Trace g k),
          (∀ y, 0 ≤ w y) ∧ eLpNorm (w : E d → ℝ) ∞ (volume.restrict (G.outer : Set (E d))) = 1 ∧
          ‖H01_gradient G.outer (H01_test G.outer w)‖ ≤ C₀ * (Real.sqrt (∑ i, (G.child i).ratio^(d-2)*(β i)^2))^J ∧
          S.S z z ≤ 1 ∧ c₀*γ^J ≤ |H01_dirichlet G.outer (H01_test G.outer w)
            (G.ordinaryH01Linear g k hk hc (by rw [hh]; exact convex_convexHull ℝ _) ho D z)| := by
  let A : EnclosedSeed d k := {
    geometry := G
    traceGeometry := g
    frozen := {
      compactCells := fun i => simplicialTopCellHull_isCompact G.frameMesh.complex i
      traceGate := G.fullTraceGateFromMesh g k hk
      β := β
      normalized := hn
      bounded := hb
      derivativeGate := hg
      finiteGauge := inferInstance
      finiteTrace := inferInstance
      expanding := (expanding_iff_radius_v09 B _).mpr hρ }
    capConnected := hc
    outerVertices := p
    outerIndependent := hp
    outerHull := hh
    outerActual := ho }
  exact A.proposition_2_2 hk hd
end RitzPk.PhysicalFrameGeometry
