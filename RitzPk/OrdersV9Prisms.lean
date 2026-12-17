import RitzPk.OrdersV9Data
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
variable [NeZero d] {N : ℕ} {D : Data Ω 1 N}

variable {Y : (projected X D).Flattening}
namespace Weld
variable (J : Weld X D Y)

open RitzPk.FitV9.Closed

theorem all_orders (R : ResolvedDomain Y.D Y.tests) (hh : FitV9.Orders.Smooth D) :
  ∀ s ∈ R.mesh.complex.faces, convexHull ℝ (s : Set (E d)) ⊆ frontier (Y.D : Set (E d)) →
    let S := convexHull ℝ (s : Set (E d)) ×ˢ Icc (-X.B.T) X.B.T
    ∃ g : E d × ℝ → E d, EqOn g (J.prismMap (actual X)) S ∧

      ∀ (m : ℕ) x, x ∈ S → ContDiffAt ℝ m g x := by
  intro s hs h
  obtain ⟨σ,hσ,a,ha,hm⟩ := Y.facet_label R s hs h
  let P := D.patch σ hσ
  let S := convexHull ℝ (s : Set (E d))
  let U := S ×ˢ Icc (-X.B.T) X.B.T
  let f := P.map ∘ a
  let g := prismExtension X f
  have hf (m : ℕ) (x) (hx : x ∈ S) : ContDiffAt ℝ m f x :=
    (hh σ hσ m _ (hm hx)).comp x (aff_smooth a).contDiffAt
  have he (x) (hx : x ∈ S) : f x ∈ frontier (Ω : Set (E d)) := by
    rw [show f x = D.β (a x) from P.agrees (hm hx)]
    exact edge D (face_subset hσ (hm hx))
  have eq : EqOn g (J.prismMap (actual X)) U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact (J.extension_eq (h hx) (f := f)
      (by rw [ha hx]; exact P.agrees (hm hx)) (abs_le.mpr ht)).symm
  exact ⟨g,eq,fun m w hw => extension_regular X (hf m _ hw.1) (he _ hw.1) w.2⟩

end Weld
end RitzPk.FitV9.Tube
end
