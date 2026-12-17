import RitzMain.Realization.AdmissibleRitzBackground

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open Set Metric ScaleSelection
open scoped ENNReal NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure SmoothRitzBackground (Ω : TopologicalSpace.Opens (E d)) where
  data : AdmissibleRitzBackground Ω
  chartRadius : ℝ
  chartLip : ℝ≥0
  charts : ∀ m, data.start ≤ m → HasUniformLipschitzBoundary (data.D m : Set (E d)) chartRadius chartLip
  compactClosure : ∀ m, data.start ≤ m → IsCompact (closure (data.D m : Set (E d)))
  strictInner : ∀ m, data.start ≤ m → closure (data.D m : Set (E d)) ⊆ (Ω : Set (E d))
  homeomorphic : ∀ m, data.start ≤ m → Nonempty ((Ω : Set (E d)) ≃ₜ (data.D m : Set (E d)))

structure SmoothDyadicLevel (Ω : TopologicalSpace.Opens (E d)) (m : ℕ)
    (a b κ Cg r : ℝ) (L : ℝ≥0) where
  U : TopologicalSpace.Opens (E d)
  mesh : BoundaryFittedMesh U
  diameters : ∀ s : simplicialTopCells mesh.complex,
    a * dyadic m ≤ diam (simplicialTopCellHull mesh.complex s) ∧
      diam (simplicialTopCellHull mesh.complex s) ≤ b * dyadic m
  shape : mesh.ShapeBound κ
  compactClosure : IsCompact (closure (U : Set (E d)))
  strictInner : closure (U : Set (E d)) ⊆ (Ω : Set (E d))
  homeomorphic : Nonempty ((Ω : Set (E d)) ≃ₜ (U : Set (E d)))
  deep : deepInterior (Ω : Set (E d)) (Cg * dyadic m ^ 2) ⊆ U
  hausdorff : hausdorffEDist (frontier (U : Set (E d))) (frontier (Ω : Set (E d))) ≤
    ENNReal.ofReal (Cg * dyadic m ^ 2)
  charts : HasUniformLipschitzBoundary (U : Set (E d)) r L

def SmoothRitzBackground.of_levels (Ω : TopologicalSpace.Opens (E d)) (m₀ : ℕ)
    {a b κ Cg r : ℝ} {L : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ) (hCg : 0 ≤ Cg)
    (F : ∀ m, m₀ ≤ m → SmoothDyadicLevel Ω m a b κ Cg r L) :
    SmoothRitzBackground Ω := by
  let level (m : ℕ) := F (max m m₀) (le_max_right _ _)
  let U (m : ℕ) := (level m).U
  let G : AdmissibleRitzBackground Ω := {
    D := U
    start := m₀
    mesh := fun m _ => (level m).mesh
    a₀ := a
    b₀ := b
    κ₀ := κ
    geom := Cg
    a₀_pos := ha
    b₀_pos := hb
    κ₀_pos := hκ
    geom_nonneg := hCg
    inner := fun m _ => subset_closure.trans (level m).strictInner
    shape := fun m _ => (level m).shape
    diameter := fun m hm s => by simpa only [max_eq_left hm] using (level m).diameters s
    deep := fun m hm => by simpa only [max_eq_left hm] using (level m).deep
    hausdorff := fun m hm => by simpa only [max_eq_left hm] using (level m).hausdorff }
  exact ⟨G, r, L, fun m _ => (level m).charts, fun m _ => (level m).compactClosure, fun m _ => (level m).strictInner,
    fun m _ => (level m).homeomorphic⟩

end RitzMain.Analysis.Sobolev
