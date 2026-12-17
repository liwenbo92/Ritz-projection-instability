import RitzPk.InnerV9Main
import RitzPk.Completion.Public.QualitativeR64Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Fold.Inner
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public QualitativeFlow FixedFlowHeight P18 GaugeLevel
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {X : Base Ω} {K : ℝ≥0}

variable [NeZero d]
theorem image_eq (Z : Height X K) (hz : ∀ p, X.B.g p = 0 → 0 < Z.z p) :
    Z.home '' (X.B.proxy : Set (E d)) = X.B.below Z.z := by
  have hT := X.B.time_pos
  have zero (p : E d) : Z.v p 0 = Z.z p := by
    rw [Height.v,vertical,X.W.chi 0 (by rw [abs_zero]; linarith),one_mul,zero_add]
  have bot (p : E d) : Z.v p (-X.B.T) = -X.B.T := by
    rw [Height.v,outside _ (by rw [abs_neg,abs_of_pos hT]; linarith)]
  have back (p : E d) (hp : X.B.g p = 0) (t : ℝ) (ht : -X.B.T ≤ t) (hu : t < Z.z p) :
      X.A.ray p t ∈ Z.home '' (X.B.proxy : Set (E d)) := by
    have hc : Continuous (Z.v p) :=
      continuous_id.add (X.W.smooth.continuous.mul continuous_const)
    have hm : t ∈ Icc (Z.v p (-X.B.T)) (Z.v p 0) := by
      rw [bot,zero]; exact ⟨ht,hu.le⟩
    obtain ⟨u,h,he⟩ := intermediate_value_Icc (by linarith : -X.B.T ≤ 0) hc.continuousOn hm
    have hs : |u| ≤ X.B.T := abs_le.mpr ⟨h.1,h.2.trans hT.le⟩
    refine ⟨X.A.ray p u,(X.B.ray_in_proxy hp hs).mpr ((Z.mono hp).lt_iff_lt.mp ?_),?_⟩
    · rwa [he,zero]
    change Z.lift _ = _
    rw [Z.on_ray hp hs,he]
  have core (x : E d) (hx : x ∈ (X.B.proxy : Set (E d))) :
      x ∈ Z.home '' (X.B.proxy : Set (E d)) := by
    by_cases h : x ∈ band X.B
    · obtain ⟨p,hp,t,ht,rfl⟩ := h
      exact back p hp t (abs_le.mp ht).1 (((X.B.ray_in_proxy hp ht).mp hx).trans (hz p hp))
    exact ⟨x,hx,Z.off h⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have incl : (X.B.proxy : Set (E d)) ⊆ X.B.below Z.z := by
      conv_lhs => rw [X.B.proxy_eq]
      exact union_subset_union Subset.rfl (image_mono fun w hw =>
        ⟨hw.1,hw.2.1,lt_trans hw.2.2 (hz _ ((X.B.proxy_edge _).mp hw.1))⟩)
    change Z.lift x ∈ _
    by_cases h : x ∈ band X.B
    · obtain ⟨p,hp,t,ht,rfl⟩ := h
      rw [Z.on_ray hp ht]
      rcases (abs_le.mp ht).1.eq_or_lt with he|he
      · rw [← he,bot]; apply incl
        rwa [he]
      right
      refine ⟨(p,Z.v p t),⟨(X.B.proxy_edge _).mpr hp,?_,?_⟩,rfl⟩
      · exact (bot p) ▸ (Z.mono hp he)
      exact (Z.mono hp ((X.B.ray_in_proxy hp ht).mp hx)).trans_eq (zero p)
    rw [Z.off h]
    exact incl hx
  rintro x (hx|⟨w,hw,rfl⟩)
  · exact core _ (X.B.core_inside hx)
  exact back _ ((X.B.proxy_edge _).mp hw.1) _ hw.2.1.le hw.2.2

end RitzPk.FitV9.Tube.Fold.Inner
end
