import RitzPk.TubeV9Inverse
import RitzPk.PreselectV9Data
import RitzPk.Completion.Geometry.SameBoundaryImage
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
variable (B : GaugeLevel A) [NeZero d]

omit [NeZero d] in
theorem intrinsic (hr : HasOneSidedRegularBoundary (Ω : Set (E d)) 2) :
    HasIntrinsicBelowOneBoundary Ω 1 := by
  intro α ha hb z hz
  obtain ⟨G,hG⟩ := hr z hz
  have h0 := hG.contDiffAt (ball_mem_nhds _ G.radius_pos)
  obtain ⟨C,hC,U,hU,h⟩ := (HigherHolder.extra (n := 1) ha hb.le h0).2
  obtain ⟨r,hr,hV⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (ball_mem_nhds _ G.radius_pos))
  let F : BoundaryGraph (Ω : Set (E d)) z :=
    { G with
      radius := min r G.radius
      radius_pos := lt_min hr G.radius_pos
      mem_iff := fun x hx => G.mem_iff x (ball_subset_ball (min_le_right _ _) hx) }
  have hsub : ball (0 : E d) F.radius ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  refine ⟨F,(hG.of_le (by norm_num)).mono (fun _ hx => (hV (hsub hx)).2),C,hC,?_⟩
  exact fun x hx y hy => h x (hV (hsub hx)).1 y (hV (hsub hy)).1

def cut := B.ambient (-(B.T/2)) (by rw [abs_neg,abs_of_pos (half_pos B.time_pos)]; linarith [B.time_pos])

def innerDomain : TopologicalSpace.Opens (E d) :=
  ⟨cut B '' (B.proxy : Set (E d)), (cut B).isOpenMap _ B.proxy.isOpen⟩

theorem cut_apply (p : E d) : cut B p = A.ray p (-(B.T/2)) := B.ambient_apply _ _ p

theorem cut_lip : LipschitzWith (1+1/2 : ℝ≥0) (cut B) := B.ambient_lip _ _

open PolynomialHistory PolynomialHistory.V09
variable {n : ℕ} {D : TopologicalSpace.Opens (E (n+1))} {G : RoughGauge D}

theorem approximants (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty) (H : GaugeLevel G) :
    ∃ U, Nonempty (Row (innerDomain H) U 1) := by
  obtain ⟨U,_,h⟩ := obtain_row hd (le_refl 1)
    (Ω := innerDomain H)
    ((cut_lip H).isBounded_image (hb.subset H.proxy_subset))
    ((H.proxy_nonempty (by omega) hb hn).image (cut H))
    (intrinsic (inner_regular H _ _ 2))
  exact ⟨U,h⟩
end RitzPk.FitV9.Tube
end
