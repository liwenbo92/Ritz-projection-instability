import RitzPk.ObstacleSparseDomain

noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev MeasureTheory RitzPk.Completion
open scoped Classical Topology RealInnerProductSpace

variable {d : ℕ} {i j : Fin d} {α : ℝ}

open scoped Distributions ENNReal

namespace Sparse

theorem obstruction (k N : ℕ) (Ω : TopologicalSpace.Opens (E 2))
    (hΩ : Bornology.IsBounded (Ω : Set (E 2)))
    {ν Λ γ b C ℓ κ L T : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (hγ : 1 < γ)
    (hb : 0 < b) (hC : 0 < C) (hℓ : 0 < ℓ)
    (hk : 0 < κ) (hl : 0 < L) (ht : 0 < T)
    (stages : ∀ J : ℕ, N ≤ J →
      ∃ (D : TopologicalSpace.Opens (E 2)) (hD : Bornology.IsBounded (D : Set (E 2)))
        (M : BoundaryFittedMesh D) (w : TestFunction D ℝ ⊤),
        D ≤ Ω ∧ 0 < M.maxDiameter ∧ 0 < M.minDiameter ∧
        Λ*M.maxDiameter^ν ≤ M.minDiameter ∧
        1+|Real.log (M.minDiameter/ℓ)| ≤ C*(1+J) ∧
        L*M.maxDiameter ≤ 1 ∧ Nonempty (Correspondence M κ L (T*M.maxDiameter)) ∧
        physicalEssentialSup D (H01_test D w) = 1 ∧
        ENNReal.ofReal (b*γ^J) ≤ physicalEssentialSup D
          (simplicialPkRitz (by decide) D hD k M.complex M.finite_faces M.carrier_eq
            (H01_test D w))) : False := by
  apply no_strong k N Ω hΩ hν hΛ hγ hb hC hℓ hk (show 0 < 2*L by positivity) ht
  intro J hJ
  obtain ⟨D,hD,M,w,hsub,hH,hμ,hg,hlog,hf,⟨P⟩,hw,hr⟩ := stages J hJ
  exact ⟨D,hD,M,w,hsub,hH,hμ,hg,hlog,P.matched hl hf,hw,hr⟩

end Sparse
end RitzPk.Obstacle
