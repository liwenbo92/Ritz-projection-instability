import RitzPk.TubeV9Home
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

def actual (X : Base Ω) : Height X X.K where
  z := X.b
  lip := X.lip
  small p hp := by
    obtain ⟨ha,hb,hc⟩ := X.small p hp
    exact ⟨by rwa [abs_of_pos ha],hc⟩

variable [NeZero d]
theorem actual_image (X : Base Ω) :
    (actual X).home '' (X.B.proxy : Set (E d)) = (Ω : Set (E d)) := by
  have iff (x : E d) : (actual X).home x ∈ (Ω : Set (E d)) ↔ x ∈ (X.B.proxy : Set (E d)) := by
    change (actual X).lift x ∈ _ ↔ _
    by_cases hx : x ∈ band X.B
    · obtain ⟨p,hp,s,hs,rfl⟩ := hx
      have he : (actual X).v p 0 = X.b p := by
        rw [Height.v,vertical,X.W.chi 0 (by rw [abs_zero]; linarith [X.B.time_pos]),one_mul,zero_add]
        rfl
      rw [(actual X).on_ray hp hs,(X.side p hp _ ((actual X).stays hp hs)).1,
        X.B.ray_in_proxy hp hs,← he]
      exact ((actual X).mono hp).lt_iff_lt
    rw [(actual X).off hx]
    refine ⟨fun h => ?_,fun h => X.B.proxy_subset h⟩
    by_contra hn
    obtain ⟨p,t,l,u,hp,he⟩ := X.B.covers ((X.A.inside x).mp h).le (fun a => hn (X.B.core_inside a))
    exact hx ⟨p,hp,t,abs_le.mpr ⟨l.le,u⟩,he⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (iff x).mpr hx
  intro y hy
  exact ⟨(actual X).home.symm y,(iff _).mp (by simpa using hy),(actual X).home.apply_symm_apply y⟩

end RitzPk.FitV9.Tube
end
