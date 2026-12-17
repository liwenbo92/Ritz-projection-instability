import RitzPk.StepsV9Metric
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Steps
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter
open Completion Geometry.Staircase
open scoped Classical Topology NNReal
variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

variable {M : BoundaryFittedMesh O} {s t : Finset (E d)}
variable {r h : ℝ} {i j : ℕ}
variable {m : ℕ}

open Completion.Geometry.P18 GaugeLevel Presentation
variable {Ω : TopologicalSpace.Opens (E d)} [NeZero d] {q N : ℕ} {D : Data Ω q N}
variable {X : Base Ω} {Y : (projected X D).Flattening} {K : ℝ≥0}
variable (J : Weld X D Y)

theorem inject (Z : Height X K) : InjOn (J.prismMap Z) (product X Y) := by
  obtain ⟨_,_,h⟩ := uniform J K
  intro x hx y hy e
  have hl := (h Z x hx y hy).2
  rw [e,dist_self,mul_zero] at hl
  exact dist_le_zero.mp hl

theorem ends (Z : Height X K) :
    J.prismMap Z '' (frontier (Y.D : Set (E d)) ×ˢ ({0} : Set ℝ)) =
      frontier (Z.home '' (X.B.proxy : Set (E d))) := by
  rw [← J.domain Z,← Homeomorph.image_frontier]
  apply Subset.antisymm
  · rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    have he : t = 0 := ht
    rw [he,Weld.prismMap,X.A.ray_zero]
    exact ⟨_,(X.B.proxy_edge _).mpr (Weld.base_label hx).2.1,rfl⟩
  rintro _ ⟨p,hp,rfl⟩
  have hf : cut X.B p ∈ frontier (innerDomain X.B : Set (E d)) := by
    change _ ∈ frontier (cut X.B '' (X.B.proxy : Set (E d)))
    rw [← Homeomorph.image_frontier]
    exact mem_image_of_mem _ hp
  have he : Y.F.symm (cut X.B p) ∈ frontier (Y.D : Set (E d)) := by
    change _ ∈ frontier (Y.F.symm '' (innerDomain X.B : Set (E d)))
    rw [← Homeomorph.image_frontier]
    exact mem_image_of_mem _ hf
  exact ⟨(_,0),⟨he,rfl⟩,by simp [Weld.prismMap,Weld.base,X.A.ray_zero]⟩

theorem separation (Z : Height X K) :
    closure (Z.home '' (X.B.proxy : Set (E d))) =
      closure (Y.D : Set (E d)) ∪ J.prismMap Z '' product X Y ∧
    Disjoint (Y.D : Set (E d)) (J.prismMap Z '' product X Y) := by
  have h := J.assembly Z
  rw [← J.realizes_shell Z] at h
  have e : J.prismMap Z '' product X Y =
      J.prismMap Z '' (frontier (Y.D : Set (E d)) ×ˢ Ico (-(X.B.T/2)) 0) ∪
      frontier (Z.home '' (X.B.proxy : Set (E d))) := by
    rw [← ends J Z,← image_union,← prod_union]
    unfold product depth
    rw [Ico_union_right (by linarith [X.B.time_pos] : -(X.B.T/2) ≤ 0)]
  have ha := h.1.symm.subset
  have hb := subset_union_left (s := (Y.D : Set (E d))) |>.trans ha
  rw [e]
  constructor
  · apply Subset.antisymm
    · intro x hx
      by_cases hx' : x ∈ Z.home '' (X.B.proxy : Set (E d))
      · exact (h.1.subset hx').imp (fun h => subset_closure h) (fun ht => .inl ht)
      exact .inr (.inr ⟨hx,fun he => hx' (interior_subset he)⟩)
    exact union_subset (closure_mono hb) (union_subset
      ((subset_union_right.trans ha).trans subset_closure) frontier_subset_closure)
  exact disjoint_union_right.mpr ⟨h.2,disjoint_left.mpr fun x hx hx' =>
    hx'.2 (interior_maximal hb Y.D.isOpen hx)⟩

theorem interface (Z : Height X K) {x : E d} {t : ℝ}
    (hx : (x,t) ∈ product X Y)
    (he : J.prismMap Z (x,t) ∈ closure (Y.D : Set (E d))) :
    t = -depth X ∧ J.prismMap Z (x,t) = x := by
  let y := J.prismMap Z (x,t)
  have hy : y ∈ frontier (Y.D : Set (E d)) :=
    ⟨he,fun h => disjoint_left.mp (separation J Z).2 (interior_subset h) ⟨_,hx,rfl⟩⟩
  have e : (x,t) = (y,-depth X) :=
    inject J Z hx ⟨hy,le_rfl,neg_nonpos.mpr (positive X).le⟩ (J.inner Z hy).symm
  exact ⟨congrArg Prod.snd e,(congrArg Prod.fst e).symm⟩

end RitzPk.FitV9.Tube.Steps
end
