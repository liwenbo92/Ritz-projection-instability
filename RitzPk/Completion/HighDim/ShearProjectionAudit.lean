import RitzPk.Completion.HighDim.PacketRoutingData

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev

theorem projected_image_eq_of_projection_fixed {X Y : Type*}
    (π : X → Y) (F : X → X) (hF : ∀ x, π (F x)=π x) (A : Set X) :
    π '' (F '' A)=π '' A := by
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,hx,(hF x).symm.trans hy⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨F x,⟨x,hx,rfl⟩,hF x⟩

/-- An exact equality of projected sets, hence of their ordinary
interiors. This applies to whole facets, not merely their vertices. -/
theorem tangential_projection_interior_invariant {d k : ℕ}
    (p : PacketParameters d k) (F : E d → E d)
    (hF : ∀ x, p.tangentialProjection (F x)=p.tangentialProjection x)
    (A : Set (E d)) :
    (interior (p.tangentialProjection '' (F '' A))).Nonempty ↔
      (interior (p.tangentialProjection '' A)).Nonempty := by
  rw [projected_image_eq_of_projection_fixed p.tangentialProjection F hF A]

end RitzPk.Completion.HighDim

namespace RitzPk.PacketPacking

/-- The actual affine formula used by the source on each thin simplex.
This definition alone makes no global nodal-extension assertion. -/
def sourceThinShear {n : ℕ} (v : Z n) (x : Ambient n) : Ambient n :=
  (x.1+x.2 • v,x.2)

theorem sourceThinShear_normal_fixed {n : ℕ} (v : Z n) (x : Ambient n) :
    (sourceThinShear v x).2=x.2 := rfl

theorem sourceThinShear_not_tangential_fixed {n : ℕ} {v : Z n} (hv : v ≠ 0) :
    ¬ ∀ x : Ambient n, (sourceThinShear v x).1=x.1 := by
  intro h
  have he := h (0,(1 : ℝ))
  apply hv
  simpa only [sourceThinShear,Prod.fst,Prod.snd,one_smul,zero_add] using he

end RitzPk.PacketPacking
