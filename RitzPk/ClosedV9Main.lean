import RitzPk.ClosedV9Faces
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

theorem fitted_prisms (hd : 2 ≤ d) (hq : 1 ≤ q) (D : Data Ω q N) (hh : D.HolderBelowOne) :
    ∃ X : Base Ω, ∀ ε : ℝ, 0 < ε →
      ∃ (Y : (projected X D).Flattening) (R : ResolvedDomain Y.D Y.tests)
        (J : Weld X D Y),
        (∀ x, ‖Y.F.symm x - x‖ ≤ ε) ∧
        (∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ ε * dist x y) ∧
        J.RegularPrisms R ∧
        (∀ u ∈ carrier D.facets, J.prismMap (actual X) (val Y.P u,0) = D.β u) ∧
        (∀ K : ℝ≥0, ∀ H : Height X K, ∀ x ∈ frontier (Y.D : Set (E d)),
          J.prismMap H (x,-(X.B.T/2)) = x) ∧
        let layer := J.prismMap (actual X) '' (frontier (Y.D : Set (E d)) ×ˢ Ico (-(X.B.T/2)) 0)
        (Ω : Set (E d)) = (Y.D : Set (E d)) ∪ layer ∧ Disjoint (Y.D : Set (E d)) layer ∧
          InjOn (J.prismMap (actual X)) (frontier (Y.D : Set (E d)) ×ˢ Icc (-(X.B.T/2)) 0) := by
  obtain ⟨X,hX⟩ := mixed_prisms hd hq D
  refine ⟨X,?_⟩
  intro ε hε
  obtain ⟨Y,R,J,hv,hl,_,_,ho,h⟩ := hX ε hε
  have a := h _ (actual X)
  rw [actual_image] at a
  refine ⟨Y,R,J,hv,hl,J.regular_prisms R hq hh,ho,fun _ H => (h _ H).1,a.2.1,a.2.2.1,?_⟩
  have times (s : ℝ) (hs : s ∈ Icc (-(X.B.T/2)) 0) : |s| ≤ X.B.T := by
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2,X.B.time_pos]
  rintro ⟨x,s⟩ ⟨hx,hs⟩ ⟨y,t⟩ ⟨hy,ht⟩ he
  have b := (J.bi (actual X) hx hy (times _ hs) (times _ ht)).2
  rw [he,dist_self,mul_zero] at b
  exact dist_le_zero.mp b
end RitzPk.FitV9.Tube
end
