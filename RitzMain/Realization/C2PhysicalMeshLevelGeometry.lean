import RitzMain.Realization.PhysicalMeshInterpolationError
import RitzMain.Realization.C2InwardLevelGeometry

/-! The scalar input to the actual inward level construction comes from the
physical nodal P1 interpolant on the literal background mesh. -/
set_option autoImplicit false
open Set Metric RitzMain.Analysis RitzMain.Analysis.Sobolev
open scoped NNReal ENNReal

namespace RitzMain.Geometry
noncomputable section

/-- On every finite physical background of the fixed convex box, the inward
image has a frontier described by the literal continuous P1 level function.
The constants are fixed before the scale and the particular background. -/
theorem C2LevelRayData.exists_inward_geometry_of_physical_mesh {d : ℕ} [Nonempty (Fin d)]
    {Ω : Set (E d)} {hC2 : HasOneSidedC2Boundary Ω} (D : C2LevelRayData Ω hC2)
    (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    {P : Set (E d)} (hP : Convex ℝ P) (hinterior : (interior P).Nonempty)
    (hCollar : D.outerSet ⊆ P) (Γ D₀ A : ℝ≥0) (hA : D.derivativeLip * D₀ ^ 2 < A) :
    ∃ (M J H₀ : ℝ≥0) (R : ℝ) (Mchart : ℝ≥0), 0 < H₀ ∧ 0 < R ∧
      ∀ H : ℝ≥0, 0 < H → H ≤ H₀ →
        ∀ (K : _root_.Geometry.SimplicialComplex ℝ (E d)), K.faces.Finite → K.space = P →
          fullFacePhysicalShapeBound d K Γ →
          (∀ s ∈ K.faces, s.card = d + 1 →
            diam (convexHull ℝ (s : Set (E d))) ≤ (D₀ : ℝ) * (H : ℝ)) →
          let f := simplicialNodalInterpolant K D.ρ
          let η := f - D.ρ
          ContinuousOn f P ∧
          LipschitzOnWith (((d + 1 : ℕ) : ℝ≥0) * Γ * D.derivativeLip * D₀ * H) η P ∧
          (∀ x ∈ P, |η x| ≤ (↑(D.derivativeLip * D₀ ^ 2 * H ^ 2) : ℝ)) ∧
          (∀ s : simplicialTopCells K, EqOn f
            (AffineInterpolation.nodal (fullPhysicalCellBasis K s)
              (D.ρ ∘ fullPhysicalCellBasis K s)) (simplicialTopCellHull K s)) ∧
          (∀ s ∈ K.faces, ∀ x ∈ s, f x = D.ρ x) ∧
          ∃ (e : E d → E d) (k : ℝ≥0) (he : LipschitzWith k e) (hk : k < 1),
            let F := ambientHomeomorph he hk
            let U := F levelTimeOne '' Ω
            let b := (↑(M * H ^ 2) : ℝ)
            HasCompactSupport e ∧ (∀ x, ‖e x‖ ≤ b) ∧ k ≤ J * H ∧
            (∀ θ : IsotopyTime, 0 < (θ : ℝ) → closure (F θ '' Ω) ⊆ Ω) ∧
            IsCompact (closure U) ∧
            hausdorffEDist (closure U) (closure Ω) ≤ ENNReal.ofReal b ∧
            hausdorffEDist (frontier U) (frontier Ω) ≤ ENNReal.ofReal b ∧
            {x | x ∈ Ω ∧ b < infDist x (frontier Ω)} ⊆ U ∧
            (U = (Ω \ thickening (D.innerRadius / 2) (frontier Ω)) ∪
              {y | y ∈ thickening (D.innerRadius / 2) (frontier Ω) ∧
                f y < -(↑(A * H ^ 2) : ℝ)}) ∧
            (∀ y ∈ thickening (D.innerRadius / 2) (frontier Ω),
              (y ∈ U ↔ f y < -(↑(A * H ^ 2) : ℝ)) ∧
              (y ∈ frontier U ↔ f y = -(↑(A * H ^ 2) : ℝ)) ∧
              (y ∉ closure U ↔ -(↑(A * H ^ 2) : ℝ) < f y)) ∧
            ∀ θ : IsotopyTime, ∀ y ∈ frontier (F θ '' Ω),
              ∃ G : BoundaryGraph (F θ '' Ω) y, G.radius = R ∧ LipschitzWith Mchart G.height := by
  obtain ⟨M, J, H₀, R, Mchart, hH₀, hR, hCore⟩ := D.exists_inward_level_geometry hΩ hcompact A
    (D.derivativeLip * D₀ ^ 2) (((d + 1 : ℕ) : ℝ≥0) * Γ * D.derivativeLip * D₀) hA
  refine ⟨M, J, H₀, R, Mchart, hH₀, hR, ?_⟩
  intro H hH hBound K hfinite hspace hshape hdiam
  let f := simplicialNodalInterpolant K D.ρ
  have hErr := simplicialNodalInterpolant_error K hfinite hP hinterior hspace hshape hdiam
    D.ρ_smooth D.derivative_lip
  refine ⟨simplicialNodalInterpolant_continuousOn K D.ρ hfinite hP hinterior hspace,
    hErr.1, hErr.2, simplicialNodalInterpolant_on_cell K D.ρ,
    fun _ hs _ hx => simplicialNodalInterpolant_at_vertex K D.ρ hfinite hP hinterior hspace hs hx, ?_⟩
  let ε := f - D.ρ
  have hc (y : E d) : D.ρ y + ε y = f y := by
    change D.ρ y + (f y - D.ρ y) = f y
    ring
  simpa only [hc] using hCore H hH hBound ε (hErr.1.mono hCollar)
    (fun x hx => hErr.2 x (hCollar hx))

end
end RitzMain.Geometry
