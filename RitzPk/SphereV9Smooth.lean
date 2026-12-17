import RitzPk.SphereV9Trace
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

theorem smooth_aff {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X →ᵃ[ℝ] Y) {n : WithTop ℕ∞} : ContDiff ℝ n (fun x => f x) := by
  have h : (f : X → Y) = fun x => f.linear.toContinuousLinearMap x + f 0 := f.decomp
  change ContDiff ℝ n (f : X → Y)
  rw [h]
  exact f.linear.toContinuousLinearMap.contDiff.add contDiff_const

theorem smooth_fn (o : Bool) (t : Param d) (ht : plane d t ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fn o) t := by
  have h := (smooth_aff (n := n) (plane d)).contDiffAt (x := t)
  cases o
  · exact h
  exact (contDiffAt_const.div (h.norm ℝ ht) (norm_ne_zero_iff.mpr ht)).smul h

def liftBack (o : Bool) (i : Fin d) (a : ℝ) (x : E d) :=
  if o then (a/x i) • x else x

def undo (o : Bool) (σ : Perm) (i : Fin d) (a : ℝ) (x : E d) :=
  inverse o σ (fun j => (liftBack o i a x j + 1)/2)

theorem undo_at (o : Bool) (σ : Perm) (i : Fin d) (a : ℝ) {x : E d} (h : x i ≠ 0) :
    ContDiffAt ℝ 1 (undo o σ i a) x := by
  have h' : ContDiffAt ℝ 1 (liftBack o i a) x := by
    cases o
    · exact contDiffAt_id
    exact (contDiffAt_const.div (show ContDiffAt ℝ 1 (fun y : E d => y i) x by fun_prop) h).smul contDiffAt_id
  refine (smooth_aff (inverse o σ)).contDiffAt.comp x ?_
  exact contDiffAt_pi.mpr fun j => by fun_prop

structure Info (s : Finset (Label d)) where
  o : Bool
  σ : Equiv.Perm (Fin d)
  u : Bool
  he : s = wall o σ u
  i : Fin d
  a : ℝ
  ha : |a| = 1
  const : ∀ t ∈ face s, plane d t i = a

variable {s : Finset (Label d)}

def info [NeZero d] (hs : s ∈ faces d) : Info s := Classical.choice (by
  obtain ⟨⟨o,σ,u⟩,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨i,c,hc,h⟩ := bit (o := o) (σ := σ) (u := u)
  exact ⟨⟨o,σ,u,rfl,i,2*c-1,by rcases hc with rfl|rfl <;> norm_num,
    fun t ht => by rw [coord,h _ ht]⟩⟩)

namespace Info
variable (I : Info s)
theorem eq {t : Param d} (ht : t ∈ face s) : β t = fn I.o t :=
  trace ⟨I.σ,I.u,I.he ▸ ht⟩
include I in
theorem nonzero [NeZero d] {t : Param d} (ht : t ∈ face s) : plane d t ≠ 0 :=
  skin_ne (plane_skin (I.he ▸ ht : t ∈ face (wall I.o I.σ I.u)))
theorem reverse [NeZero d] {t : Param d} (ht : t ∈ face s) :
    β t I.i ≠ 0 ∧ undo I.o I.σ I.i I.a (β t) = t := by
  have ha : I.a ≠ 0 := abs_pos.mp (by rw [I.ha]; norm_num)
  have hn := norm_pos_iff.mpr (I.nonzero ht)
  have hm : β t I.i ≠ 0 ∧ liftBack I.o I.i I.a (β t) = plane d t := by
    rw [I.eq ht,fn,liftBack]
    split
    · let c := (d+3:ℝ)/‖plane d t‖
      have hc : 0 < c := by unfold c; positivity
      change c * plane d t I.i ≠ 0 ∧ (I.a / (c*plane d t I.i)) • (c • plane d t) = _
      rw [I.const _ ht,smul_smul,show I.a/(c*I.a)*c = 1 by field_simp,one_smul]
      exact ⟨mul_ne_zero hc.ne' ha,rfl⟩
    exact ⟨by rw [I.const _ ht]; exact ha,rfl⟩
  refine ⟨hm.1,?_⟩
  rw [undo,hm.2,show (fun j => (plane d t j + 1)/2) = decode d t by ext; rw [coord]; ring]
  exact recover _ _ (face_mono (Finset.erase_subset _ _) (I.he ▸ ht : t ∈ face (wall I.o I.σ I.u)))

end Info

end RitzPk.FitV9.Shell.Radial
end
