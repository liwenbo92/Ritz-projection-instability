import RitzPk.Completion.Geometry.PieceNormalTangentialModulus
import RitzPk.Completion.Geometry.PieceNormalDomainAgreement

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.Completion.Public
open scoped Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Every premise is inherited from the original presentation. The
normal, its modulus and the budget constant are all produced here. The
later clearance coefficient c affects only the eventual scale. -/
theorem exists_admissible_closedPieceNormal_modulus (hd : 1≤d) (hq : 1≤q)
    (P : BoundaryPresentation Ω q) :
    ∃ (μ : ℝ → ℝ) (C : ℝ), 0<C ∧
      (∀ t : ℝ, 0≤t → 0≤μ t) ∧ MonotoneOn μ (Ici 0) ∧
      (∀ i, ∀ x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i),
        ∀ y ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i),
          dist (closedPieceNormal P i x) (closedPieceNormal P i y)≤μ (dist x y)) ∧
      ∀ c : ℝ, 0<c → ∀ᶠ δ : ℝ in 𝓝[>] 0,
        μ (c*δ*polynomialInterpolationError q (commonBoundaryModulus P) δ)≤
          C*polynomialInterpolationError q (commonBoundaryModulus P) δ := by
  by_cases hq1 : q=1
  · subst q
    obtain ⟨A,D,hA,hD,hpiece⟩ := exists_first_order_normal_modulus hd P
    refine ⟨fun t => A*commonBoundaryModulus P (D*t),A,hA,?_,?_,hpiece,?_⟩
    · intro t ht
      exact mul_nonneg hA.le (commonBoundaryModulus_nonneg P _)
    · intro s hs t ht hst
      exact mul_le_mul_of_nonneg_left
        (commonBoundaryModulus_monotoneOn P (mul_nonneg hD.le hs)
          (mul_nonneg hD.le ht) (mul_le_mul_of_nonneg_left hst hD.le)) hA.le
    · exact first_order_common_modulus_budget P hA hD
  · have hq2 : 2≤q := by omega
    obtain ⟨A,hA,hpiece⟩ := exists_higher_order_normal_lipschitz hd hq2 P
    refine ⟨fun t => A*t,A,hA,?_,?_,hpiece,?_⟩
    · intro t ht
      exact mul_nonneg hA.le ht
    · intro s hs t ht hst
      exact mul_le_mul_of_nonneg_left hst hA.le
    · exact lipschitz_normal_modulus_budget P hA

end RitzPk.Completion.Geometry.PieceNormal
