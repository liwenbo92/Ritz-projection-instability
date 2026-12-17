import RitzPk.FlowV9Weld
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

def base (Y : (projected X D).Flattening) (x : E d) := (cut X.B).symm (Y.F x)

def prismMap (H : Height X K) (w : E d × ℝ) := J.full H (X.A.ray (base Y w.1) w.2)

theorem base_label {x : E d} (hx : x ∈ frontier (Y.D : Set (E d))) :
    base Y x = (decode X.B (D.β (val Y.L x))).1 ∧ X.B.g (base Y x) = 0 ∧
    (actual X).home (base Y x) = D.β (val Y.L x) := by
  rw [Y.frontier_eq] at hx
  obtain ⟨u,hu,rfl⟩ := hx
  have h := on_boundary X (edge D hu)
  have e : base Y (val Y.P u) = (actual X).home.symm (D.β u) := by
    rw [base,Y.restores hu]
    exact (cut X.B).symm_apply_apply _
  rw [e,Y.left hu,Homeomorph.apply_symm_apply,← h.2.2.2.1]
  exact ⟨rfl,h.2.1,rfl⟩

theorem inner (H : Height X K) {x : E d} (hx : x ∈ frontier (Y.D : Set (E d))) :
    J.prismMap H (x,-(X.B.T/2)) = x := by
  have hp := (base_label hx).2.1
  have h : cut X.B (base Y x) = Y.F x := Homeomorph.apply_symm_apply _ _
  change J.T (H.home (X.A.ray (base Y x) _)) = _
  rw [← cut_apply]
  have hm : cut X.B (base Y x) ∈ closure (innerDomain X.B : Set (E d)) := by
    change _ ∈ closure (cut X.B '' (X.B.proxy : Set (E d)))
    rw [← Homeomorph.image_closure]
    exact ⟨_,frontier_subset_closure ((X.B.proxy_edge _).mpr hp),rfl⟩
  rw [fixed_cut X H hm,id_eq,J.inner_trace hp,h,Homeomorph.symm_apply_apply]

theorem outer {x : E d} (hx : x ∈ frontier (Y.D : Set (E d))) :
    J.prismMap (actual X) (x,0) = D.β (val Y.L x) := by
  change J.T ((actual X).home (X.A.ray (base Y x) 0)) = _
  rw [X.A.ray_zero]
  apply Eq.trans _ (base_label hx).2.2
  apply J.fixed_graph
  rw [← Homeomorph.image_frontier]
  exact mem_image_of_mem _ ((X.B.proxy_edge _).mpr (base_label hx).2.1)

theorem realizes_shell (H : Height X K) :
    J.prismMap H '' (frontier (Y.D : Set (E d)) ×ˢ Ico (-(X.B.T/2)) 0) =
      J.full H '' shell X.B := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    exact ⟨_,⟨_,(base_label hx).2.1,t,ht.1,ht.2,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨p,hp,t,l,u,rfl⟩,rfl⟩
  have hf : cut X.B p ∈ frontier (innerDomain X.B : Set (E d)) := by
    change _ ∈ frontier (cut X.B '' (X.B.proxy : Set (E d)))
    rw [← Homeomorph.image_frontier]
    exact mem_image_of_mem _ ((X.B.proxy_edge _).mpr hp)
  have he : Y.F.symm (cut X.B p) ∈ frontier (Y.D : Set (E d)) := by
    change _ ∈ frontier (Y.F.symm '' (innerDomain X.B : Set (E d)))
    rw [← Homeomorph.image_frontier]
    exact mem_image_of_mem _ hf
  refine ⟨⟨_,t⟩,⟨he,l,u⟩,?_⟩
  simp [prismMap,base]

end Weld
end RitzPk.FitV9.Tube
end
