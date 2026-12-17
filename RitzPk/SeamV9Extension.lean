import RitzPk.PresentationFill
import RitzPk.Completion.Geometry.PieceNormalBoundaryExtension
import RitzPk.Completion.Public.PolynomialSchedules
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Seams
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public
open scoped Classical Topology NNReal

variable {d q N : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem residual {S : Set (E d)} (hS : S.Nonempty) (F : E d → E d)
    (hf : ∀ x ∈ S, F x = x) (L : ℝ) (hL : 0 ≤ L)
    (hl : ∀ x y, dist (F x-x) (F y-y) ≤ L*dist x y) (x : E d) :
    dist (F x) x ≤ L*infDist x S := by
  have aux (y) (hy : y ∈ S) : dist (F x) x ≤ L*dist x y := by
    have h := hl x y
    rwa [hf y hy,sub_self,dist_zero_right,← dist_eq_norm] at h
  rcases hL.eq_or_lt with h|h
  · obtain ⟨y,hy⟩ := hS
    simpa [← h] using aux y hy
  rw [mul_comm,← div_le_iff₀ h,le_infDist hS]
  exact fun y hy => (div_le_iff₀ h).mpr (by rw [mul_comm]; exact aux y hy)

theorem boundary_only (hd : 2 ≤ d) (hq : 1 ≤ q) (D : Presentation.Data Ω q N) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧
    ∀ (S : Set (E d)), S ⊆ frontier (Ω : Set (E d)) →
    ∀ (Θ : E d ≃ₜ E d) (P : frontier (Ω : Set (E d)) ≃ₜ frontier (Ω : Set (E d)))
      (a b r s : ℝ), 0 ≤ b → 0 ≤ r → r < ε → 0 ≤ s → s < ε →
      (∀ x, dist (Θ x) x ≤ a) →
      (∀ x y, dist (Θ x-x) (Θ y-y) ≤ b*dist x y) →
      (∀ x, (P x : E d) ∈ S ↔ (x : E d) ∈ S) →
      (∀ x : frontier (Ω : Set (E d)), (x : E d) ∈ S → (P x : E d) = Θ x) →
      (∀ x, dist (P x : E d) x ≤ r) →
      (∀ x y, dist ((P x : E d)-x) ((P y : E d)-y) ≤ s*dist x y) →
      ∃ H : E d ≃ₜ E d, (∀ x, H (P x) = Θ x) ∧
        H '' (Ω : Set (E d)) = Θ '' (Ω : Set (E d)) ∧ (∀ x ∈ S, H x = x) ∧
        (∀ x, dist (H x) x ≤ a+C*r) ∧
        (∀ x y, dist (H x-x) (H y-y) ≤ (b+C*s)*2*dist x y) ∧
        (S.Nonempty → ∀ x, dist (H x) x ≤ (b+C*s)*2*infDist x S) := by
  obtain ⟨B,_⟩ := Presentation.realize hd hq D
  obtain ⟨C,ε,hC,hε,h⟩ := PieceNormal.exists_boundary_homeomorph_extension hd B.realization.toFixedRealization
  refine ⟨C,ε,hC,hε,?_⟩
  intro S hS Θ P a b r s hb hr hre hs hse hv hl hp he hu hw
  obtain ⟨F,hF,hp',hf,hg,hi⟩ := h P r s hr hre hs hse hu hw
  have pres : F '' S = S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [show F y = P ⟨y,hS hy⟩ from hp' ⟨y,hS hy⟩]
      exact (hp _).mpr hy
    intro hx
    let z : frontier (Ω : Set (E d)) := ⟨x,hS hx⟩
    have h₀ : (P (P.symm z) : E d) = x := congrArg Subtype.val (P.apply_symm_apply z)
    exact ⟨_,(hp (P.symm z)).mp (h₀.symm ▸ hx),(hp' _).trans h₀⟩
  have ag (x) (hx : x ∈ S) : F x = Θ x := (hp' ⟨x,hS hx⟩).trans (he _ hx)
  have hc := zero_le_one.trans hC
  let R : ControlledSeamReparametrization Θ S :=
    ⟨F,pres,ag,C*r,mul_nonneg hc hr,C*s,mul_nonneg hc hs,2,by norm_num,hf,hg,hi⟩
  obtain ⟨hfix,hval,hres⟩ := P11_comparison Θ S R a b hb hv hl
  refine ⟨R.corrected,?_,R.corrected_domain hF,hfix,hval,hres,fun hn =>
    residual hn R.corrected hfix _ (by positivity : 0 ≤ (b+C*s)*2) hres⟩
  intro x
  change Θ (F.symm (P x)) = Θ x
  rw [← hp',Homeomorph.symm_apply_apply]
end RitzPk.FitV9.Seams
end
