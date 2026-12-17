import RitzPk.StepsV9Physical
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

variable {L : BoundaryFittedMesh Y.D}

theorem core_meet (Z : Height X K) (U : Tile L m)
    (s : Finset (E d)) (hs : s ∈ L.complex.faces) :
    J.prismMap Z '' U.cell (depth X) ∩ convexHull ℝ (s : Set (E d)) =
      convexHull ℝ ((if U.row.val = 0 then level U.pivot 0 else ∅) ∩ (s : Set (E d))) := by
  have hr := positive X
  have hh := mul_pos hr (dyadic_pos m)
  have hd : convexHull ℝ (s : Set (E d)) ⊆ closure (Y.D : Set (E d)) := by
    rw [← L.carrier_eq]
    exact L.complex.convexHull_subset_space hs
  have hl : ∀ x ∈ level U.pivot 0, x ∈ U.face := fun _ h => level_sub _ _ h
  let a := {i ∈ U.face | i ∈ level U.pivot 0}
  have he : (a : Set (E d)) = level U.pivot 0 := by
    ext i
    simp [a]
    exact hl i
  have hne : a.Nonempty := by
    apply Finset.coe_nonempty.mp
    rw [he]
    exact ⟨U.pivot.val,some U.pivot,by simp [RitzPk.Completion.Geometry.Staircase.vertex]⟩
  have ha := L.complex.down_closed U.mem (Finset.filter_subset _ _) hne
  have hmeet := L.complex.convexHull_inter_convexHull ha hs
  rw [he] at hmeet
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨y,v⟩,hy,rfl⟩,hw⟩
    obtain ⟨hv,h⟩ := interface J Z (within U hy) (hd hw)
    rw [h] at hw ⊢
    obtain ⟨⟨z,u⟩,hz,e⟩ := hy
    change (z,((U.row.val:ℝ)+u)*(depth X*dyadic m)-depth X) = (y,v) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have e0 : (U.row.val:ℝ)+u = 0 :=
      (mul_eq_zero.mp (by linarith : ((U.row.val:ℝ)+u)*(depth X*dyadic m) = 0)).resolve_right hh.ne'
    have hu := (band U.pivot hz).2.1
    have hi : (U.row.val:ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) U.row.val]
    have hi' : U.row.val = 0 := by exact_mod_cast hi
    have hu' : u = 0 := by linarith
    subst u
    rw [if_pos hi',← hmeet]
    exact ⟨slice U.pivot (.inl rfl) hz,hw⟩
  split
  · rename_i hi
    rw [← hmeet]
    rintro z ⟨hz,hw⟩
    have hb := U.bd (convexHull_mono (level_sub U.pivot 0) hz)
    let f : E d →ₗ[ℝ] E d × ℝ := LinearMap.id.prod 0
    have h := mem_image_of_mem f hz
    rw [LinearMap.image_convexHull] at h
    have hp : (z,(0:ℝ)) ∈ piece U.face U.pivot := by
      refine convexHull_mono ?_ h
      rintro _ ⟨w,hw,rfl⟩
      exact hw
    refine ⟨⟨(z,-depth X),⟨(z,0),hp,?_⟩,J.inner Z hb⟩,hw⟩
    change (z,((U.row.val:ℝ)+0)*(depth X*dyadic m)-depth X) = _
    simp [hi]
  simp

theorem same_face (Z : Height X K) (U V : Tile L m) :
    J.prismMap Z '' U.cell (depth X) ∩ J.prismMap Z '' V.cell (depth X) =
      J.prismMap Z '' convexHull ℝ (U.nodes (depth X) ∩ V.nodes (depth X)) := by
  rw [← (inject J Z).image_inter (within U) (within V)]
  exact congrArg (Set.image (J.prismMap Z))
    (glue (M := L) U.mem V.mem U.pivot V.pivot (mul_pos (positive X) (dyadic_pos m)))

end RitzPk.FitV9.Tube.Steps
end
