import RitzPk.StepsV9Slice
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

def shift (r h : ℝ) (i : ℕ) : E d × ℝ →ᵃ[ℝ] E d × ℝ where
  toFun z := (z.1,(i+z.2)*h-r)
  linear := (LinearMap.fst ℝ _ _).prod (h • LinearMap.snd ℝ _ _)
  map_vadd' z w := by
    refine Prod.ext rfl ?_
    change (i+(w.2+z.2))*h-r = h*w.2+((i+z.2)*h-r)
    ring

def slab (r h : ℝ) (i : ℕ) (p : s) := shift r h i '' piece s p
def corners (r h : ℝ) (i : ℕ) (p : s) := shift r h i '' pts s p

theorem one (r : ℝ) (hh : 0 < h) (i : ℕ) :
    Function.Injective (shift (d := d) r h i) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ he
  change (x,((i:ℝ)+u)*h-r) = (y,((i:ℝ)+v)*h-r) at he
  rw [Prod.mk.injEq] at he ⊢
  exact ⟨he.1,add_left_cancel (mul_right_cancel₀ hh.ne' (sub_left_inj.mp he.2))⟩

theorem band (p : s) {x : E d} {u : ℝ} (hx : (x,u) ∈ piece s p) :
    x ∈ convexHull ℝ (s : Set (E d)) ∧ u ∈ Icc (0:ℝ) 1 := by
  have ht : (x,u) ∈ ⋃ p, piece s p := mem_iUnion.mpr ⟨p,hx⟩
  rw [cover] at ht
  exact ht

theorem left_face (hs : s ∈ M.complex.faces) (ht : t ∈ M.complex.faces)
    (p : s) (q : t) (hh : 0 < h) (hij : i < j) :
    slab r h i p ∩ slab r h j q ⊆ convexHull ℝ (corners r h i p ∩ corners r h j q) := by
  rintro _ ⟨⟨⟨x,u⟩,hx,rfl⟩,⟨⟨y,v⟩,hy,he⟩⟩
  change (y,((j:ℝ)+v)*h-r) = (x,((i:ℝ)+u)*h-r) at he
  obtain ⟨rfl,e⟩ := Prod.mk.inj he
  have e' := mul_right_cancel₀ hh.ne' (sub_left_inj.mp e)
  have hij' : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  have hu : u = 1 := by linarith [(band p hx).2.2,(band q hy).2.1]
  have hv : v = 0 := by linarith [(band p hx).2.2,(band q hy).2.1]
  let f : E d →ᵃ[ℝ] E d × ℝ := {
    toFun := fun z => (z,((i:ℝ)+u)*h-r)
    linear := (LinearMap.id).prod 0
    map_vadd' := by intros; simp }
  have hl := slice_face M hs ht p q (.inr hu) (.inl hv) hx hy
  have hf := mem_image_of_mem f hl
  rw [AffineMap.image_convexHull] at hf
  refine convexHull_mono ?_ hf
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨⟨(w,u),hw.1,rfl⟩,⟨(w,v),hw.2,?_⟩⟩
  exact Prod.ext rfl e

theorem glue (hs : s ∈ M.complex.faces) (ht : t ∈ M.complex.faces)
    (p : s) (q : t) (hh : 0 < h) :
    slab r h i p ∩ slab r h j q = convexHull ℝ (corners r h i p ∩ corners r h j q) := by
  apply Subset.antisymm
  · rcases lt_trichotomy i j with a|rfl|a
    · exact left_face (M := M) hs ht p q hh a
    · unfold slab corners
      rw [← image_inter (one r hh _),← image_inter (one r hh _),meet (M := M) hs ht,
        AffineMap.image_convexHull]
    rw [inter_comm, inter_comm (corners r h i p)]
    exact left_face (M := M) ht hs q p hh a
  unfold slab corners piece
  rw [AffineMap.image_convexHull,AffineMap.image_convexHull]
  exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

end RitzPk.FitV9.Tube.Steps
end
