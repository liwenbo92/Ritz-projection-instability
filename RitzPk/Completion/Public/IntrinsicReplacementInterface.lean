import RitzPk.Completion.Core.IntrinsicStages

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped ENNReal Distributions Topology BigOperators

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

def QuasiuniformLevels {κ : ℝ} (B : AffineInteriorFamily Ω κ) (a b : ℝ) : Prop :=
  ∀ (J : ℕ) i, a*(2 : ℝ)^(-(J : ℝ)) ≤ Metric.diam ((B.mesh J).T i).cell ∧
    Metric.diam ((B.mesh J).T i).cell ≤ b*(2 : ℝ)^(-(J : ℝ))

structure IntrinsicReplacementFamily {κ : ℝ} (B : AffineInteriorFamily Ω κ)
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    (S : IntrinsicSchedule Ω C ell Λ ν) (k : ℕ) where
  index : ℕ → ℕ
  cofinal : Tendsto index atTop atTop
  replace : ∀ J, IntrinsicOneHostReplacement (B.mesh (index J))
  hostAffine : ∀ J, (B.mesh (index J)).WholeMapAffine (replace J).host
  stage_eq : ∀ J, S.stage J = IntrinsicStage.ofMesh (replace J).mesh (fun _ => k)

namespace IntrinsicReplacementFamily
variable {κ : ℝ} {B : AffineInteriorFamily Ω κ}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
  {S : IntrinsicSchedule Ω C ell Λ ν} {k : ℕ}
  (R : IntrinsicReplacementFamily B S k)

theorem approximation (h : MeshApproximation B.mesh (fun _ _ => k)) :
    MeshApproximation (fun J => (R.replace J).mesh) (fun _ _ => k) := by
  intro u ε hε
  filter_upwards [R.cofinal.eventually (h u ε hε)] with J hJ
  obtain ⟨v, hv⟩ := hJ
  exact ⟨⟨v.val, (R.replace J).fullSpace_le k v.property⟩, hv⟩

theorem convergence (hd : 2 ≤ d) (h : MeshApproximation B.mesh (fun _ _ => k)) :
    MeshRitzConverges (fun J => (R.replace J).mesh) (fun _ _ => k) hd :=
  meshRitzConverges_of_approximation _ _ hd (R.approximation h)
end IntrinsicReplacementFamily

end RitzPk.Completion.Public
