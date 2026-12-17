import RitzPk.CapV9Signal
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.EnclosedSeed
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions ENNReal

/-- An actual trace in the stationary unit ball certifies the dual norm lower bound. -/
theorem proposition_2_2 {d k : ℕ} (A : EnclosedSeed d k) (hk : 0 < k) (hd : 2 ≤ d) :
    let G := A.geometry
    let g := A.traceGeometry
    let S := (A.canonicalFrame hk).stationaryResponse
    ∃ (b D₀ : ℕ) (γ c₀ C₀ a₀ ρ κ : ℝ),
      1 < γ ∧ 1 ≤ b ∧ 1 ≤ D₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧ 0 < a₀ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧
      ∀ J : ℕ, let D := 2*(D₀+b*J);
        (G.completedMesh D).ShapeBound κ ∧ a₀*ρ^J ≤ (G.completedMesh D).minDiameter ∧
        ∃ (w : TestFunction G.outer ℝ ⊤) (z : G.Trace g k),
          (∀ y, 0 ≤ w y) ∧ eLpNorm (w : E d → ℝ) ∞ (volume.restrict (G.outer : Set (E d))) = 1 ∧
          ‖H01_gradient G.outer (H01_test G.outer w)‖ ≤ C₀ * (Real.sqrt (∑ i, (G.child i).ratio^(d-2)*(A.frozen.β i)^2))^J ∧
          S.S z z ≤ 1 ∧ c₀*γ^J ≤ |H01_dirichlet G.outer (H01_test G.outer w)
            (G.ordinaryH01Linear g k hk A.capConnected A.outerConvex A.outerActual D z)| := by
  intro G g S
  obtain ⟨p⟩ := A.canonicalExpanding hk
  obtain ⟨φ,hs,hφ,hm,hobs⟩ := A.stationary_pair_detector hk hd p
  obtain ⟨i,hi⟩ := A.frozen.normalized
  obtain ⟨b,D₀,c₀,C₀,a₀,ρ,κ,h⟩ :=
    G.physical_criterion_v09 g k hk A.capConnected A.outerConvex A.outerActual S hd
      A.frozen.β A.frozen.bounded i hi p φ hφ hm hs hobs
  exact ⟨b,D₀,p.gain,c₀,C₀,a₀,ρ,κ,p.gain_gt_one,h⟩

end RitzPk.Completion.EnclosedSeed
