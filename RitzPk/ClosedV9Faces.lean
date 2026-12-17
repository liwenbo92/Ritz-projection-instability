import RitzPk.ClosedV9Rank
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

open Completion Completion.Geometry
variable (B : GaugeLevel A)

open Presentation Completion.HighDim.SourceRelative
variable [NeZero d] {q N : ℕ} {D : Data Ω q N}

variable {Y : (projected X D).Flattening}
namespace Weld
variable (J : Weld X D Y)

open RitzPk.FitV9.Closed

def RegularPrisms (R : ResolvedDomain Y.D Y.tests) : Prop :=
  ∀ s ∈ R.mesh.complex.faces, convexHull ℝ (s : Set (E d)) ⊆ frontier (Y.D : Set (E d)) →
    let S := convexHull ℝ (s : Set (E d)) ×ˢ Icc (-X.B.T) X.B.T
    ∃ g : E d × ℝ → E d, EqOn g (J.prismMap (actual X)) S ∧
      (∀ α : ℝ, 0 < α → α < 1 → Jet q α g S) ∧
      ∀ x ∈ S, ∀ v ∈ vectorSpan ℝ S, ‖v‖ ≤
        ((↑(Height.bound X X.K*2 : ℝ≥0) : ℝ) * tubeCost X.A * 3) * ‖fderiv ℝ g x v‖

theorem regular_prisms (R : ResolvedDomain Y.D Y.tests) (hq : 1 ≤ q) (hh : D.HolderBelowOne) :
    J.RegularPrisms R := by
  intro s hs h
  obtain ⟨σ,hσ,a,ha,hm⟩ := Y.facet_label R s hs h
  let P := D.patch σ hσ
  let S := convexHull ℝ (s : Set (E d))
  let U := S ×ˢ Icc (-X.B.T) X.B.T
  let f := P.map ∘ a
  let g := prismExtension X f
  have hf (x) (hx : x ∈ S) : ContDiffAt ℝ q f x :=
    (P.regular.contDiffAt (P.isOpen.mem_nhds (P.contains (hm hx)))).comp x
      (aff_smooth a).contDiffAt
  have he (x) (hx : x ∈ S) : f x ∈ frontier (Ω : Set (E d)) := by
    rw [show f x = D.β (a x) from P.agrees (hm hx)]
    exact edge D (face_subset hσ (hm hx))
  have eq : EqOn g (J.prismMap (actual X)) U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact (J.extension_eq (h hx) (f := f)
      (by rw [ha hx]; exact P.agrees (hm hx)) (abs_le.mpr ht)).symm
  refine ⟨g,eq,?_,?_⟩
  · intro α hα hα'
    refine prism_holder X (s.finite_toSet.isCompact_convexHull ℝ) hf he hα hα'.le ?_
    exact holder_affine P.isOpen P.contains P.regular a hm hα (hh α hα hα' σ hσ)
  intro x hx
  have hd := extension_regular X (hf _ hx.1) (he _ hx.1) x.2
  refine Closed.rank ((convex_convexHull ℝ _).prod (convex_Icc _ _)) hx
    (hd.differentiableAt (by exact_mod_cast (show q ≠ 0 by omega))) ?_
  intro u hu v hv
  change dist u v ≤ _ * dist (g u) (g v)
  rw [eq hu,eq hv]
  exact (J.bi (actual X) (h hu.1) (h hv.1) (abs_le.mpr hu.2) (abs_le.mpr hv.2)).2

end Weld
end RitzPk.FitV9.Tube
end
