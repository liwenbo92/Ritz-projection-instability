import RitzPk.SphereV9Smooth
import RitzPk.SphereV9Cone
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace RitzPk.FitV9.Shell.Radial
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ}
local notation "P" => Fin d → ℝ
local notation "Perm" => Equiv.Perm (Fin d)

variable {s : Finset (Label d)} [NeZero d]
def Info.patch (I : Info s) (q : ℕ) : Patch β q s where
  map := fn I.o
  neighborhood := {t | plane d t ≠ 0}
  isOpen := isOpen_ne_fun (smooth_aff (n := 1) (plane d)).continuous continuous_const
  contains := fun _ ht => I.nonzero ht
  regular := fun t ht => (smooth_fn I.o t ht).contDiffWithinAt
  agrees := fun _ ht => (I.eq ht).symm
  lower := by
    have hc : ContinuousOn β (face s) :=
      (show ContinuousOn (fn I.o) (face s) from fun t ht =>
        (smooth_fn (n := 1) I.o t (I.nonzero ht)).continuousAt.continuousWithinAt).congr
          (fun _ h => I.eq h)
    obtain ⟨L,hL⟩ := Closed.lip (f := undo I.o I.σ I.i I.a) ((face_compact s).image_of_continuousOn hc)
      (by rintro _ ⟨x,hx,rfl⟩; exact undo_at _ _ _ _ (I.reverse hx).1)
    refine ⟨L,fun x hx y hy => ?_⟩
    have h := hL.dist_le_mul _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
    rwa [(I.reverse hx).2,(I.reverse hy).2] at h

def data (d q : ℕ) [NeZero d] : Data (region d) q (count d) where
  bounded := isBounded_ball.subset (show (region d : Set (E d)) ⊆ ball 0 (d+3:ℝ) from sdiff_subset)
  nonempty := by
    have h : (2 : ℝ) • e (0 : Fin d) ∈ ball 0 (d+3:ℝ) := by
      rw [mem_ball,dist_zero_right,norm_smul]
      simp [e]
      linarith
    refine ⟨_,h,fun hh => ?_⟩
    have hi := hh 0
    norm_num [e] at hi
  oneSided := charts d
  facets := faces d
  size := by
    intro s hs
    rw [(info hs).he]
    exact size _ _ _
  β := β
  injective := inj
  image := onto
  patch := fun _ hs => (info hs).patch q

theorem holder (q : ℕ) : (data d q).HolderBelowOne := by
  intro α ha hb s hs
  let I := info (s := s) hs
  exact (Closed.extra (n := q) (f := fn I.o) ha hb.le (face_compact s)
    (fun t ht => smooth_fn _ _ (I.nonzero ht))).2

end RitzPk.FitV9.Shell.Radial
end
