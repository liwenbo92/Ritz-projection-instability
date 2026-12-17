import RitzPk.ClosedV9Chain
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

def combine (X : Base Ω) (w : (E d × ℝ) × (E d × ℝ)) :=
  X.A.ray w.1.1 (vertical X.W w.1.2 w.2.2) +
    X.W.ζ (-w.2.2) • (w.2.1 - cut X.B w.1.1)

theorem smooth_combine (X : Base Ω) : ContDiff ℝ ∞ (combine X) := by
  have h : ContDiff ℝ ∞ (cut X.B) := by
    rw [show ⇑(cut X.B) = (fun p => p + (-(X.B.T/2)) • X.A.V p) from funext (cut_apply X.B)]
    exact contDiff_id.add (X.A.smooth.const_smul _)
  have hv := X.A.smooth
  have hχ := X.W.smooth
  have hζ := X.W.inner
  unfold combine vertical RoughGauge.ray
  fun_prop

theorem prism_holder (X : Base Ω) {f : E d → E d} {S : Set (E d)} (hS : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ q f x)
    (he : ∀ x ∈ S, f x ∈ frontier (Ω : Set (E d)))
    {α : ℝ} (ha : 0 < α) (hb : α ≤ 1) (hh : TopDerivativeHolder q α f S) :
    Jet q α (prismExtension X f) (S ×ˢ Icc (-X.B.T) X.B.T) := by
  let K := S ×ˢ Icc (-X.B.T) X.B.T
  have hc : IsCompact K := hS.prod isCompact_Icc
  have h : Jet q α f (Prod.fst '' K) := by
    obtain ⟨C,hC,h⟩ := hh
    refine ⟨?_,C,hC,?_⟩
    · rintro _ ⟨x,hx,rfl⟩; exact hf _ hx.1
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact h _ hx.1 _ hy.1
  have h₁ := h.pre (fun _ _ => contDiff_fst.contDiffAt) ha hb hc
  have h₂ : Jet q α (decode X.B ∘ (f ∘ Prod.fst)) K := by
    refine h₁.post ?_ ha hb hc
    rintro _ ⟨x,hx,rfl⟩
    exact (on_boundary X (he _ hx.1)).1.of_le (q_le (q+1))
  have h₃ : Jet q α id K := extra ha hb hc (fun _ _ => contDiff_id.contDiffAt)
  exact (h₂.pair h₃ ha hb hc).post
    (g := combine X) (fun _ _ => (smooth_combine X).contDiffAt.of_le (q_le (q+1))) ha hb hc

end Weld
end RitzPk.FitV9.Tube
end
