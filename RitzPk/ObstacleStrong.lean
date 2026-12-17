import RitzPk.ObstacleRitz
import RitzPk.ObstacleClock

/-! P27 affine obstruction using the actual planar Ritz operator at any
fixed degree. The remaining geometric assumptions are local at one point. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open RitzMain.Analysis.Sobolev
open scoped Distributions ENNReal

theorem no_strong (k N : ℕ) (Ω : TopologicalSpace.Opens (E 2))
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
        Nonempty (Matched M κ L (T*M.maxDiameter)) ∧
        physicalEssentialSup D (H01_test D w) = 1 ∧
        ENNReal.ofReal (b*γ^J) ≤ physicalEssentialSup D
          (simplicialPkRitz (by decide) D hD k M.complex M.finite_faces M.carrier_eq
            (H01_test D w))) : False := by
  obtain ⟨B,hB,hu⟩ := Inverse.ritz_upper (by decide : 2 ≤ 2) k hk Ω hΩ
  apply no_package N (show (0:ℝ) < 1+(2:ℝ)/2 by norm_num) hν hΛ hγ hb hB hC hℓ hk hl ht
  intro J hJ
  obtain ⟨D,hD,M,w,hsub,hH,hμ,hg,hlog,⟨P⟩,hw,hr⟩ := stages J hJ
  refine ⟨D,M,hH,hμ,hg,?_,hlog,⟨P⟩⟩
  have hh := hr.trans (hu D hsub P.ne hD M P.shape hμ w)
  rw [hw, ENNReal.toReal_one,mul_one] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

end RitzPk.Obstacle.Sparse
