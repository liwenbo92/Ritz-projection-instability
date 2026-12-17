import RitzPk.TileV5Unit
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ}

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

def coord (i : D) := PiLp.proj (𝕜:=ℝ) 2 (fun _ : D => ℝ) i

def reflect (i : D) : V →ᵃ[ℝ] V :=
  ((LinearMap.id (R:=ℝ) - (coord i).toLinearMap.smulRight (axis 2 i)).toAffineMap +
    AffineMap.const ℝ V (axis 2 i))

theorem reflect_eq (i : D) (x : V) (j : D) :
    reflect i x j = if j = i then 2 - x j else x j := by
  change (x - x i • axis 2 i + axis 2 i) j = _
  by_cases h : j = i <;> simp [axis,h]
  ring

theorem twice (i : D) : Function.Involutive (reflect i) := by
  intro x
  ext j
  by_cases h : j = i <;> simp [reflect_eq,h]

theorem mirror_fix (i : D) {x : V} (hx : x i = 1) : reflect i x = x := by
  ext j
  by_cases h : j = i <;> norm_num [reflect_eq,h,hx]

def mirror (i : D) : V ≃ᵢ V where
  toEquiv := (twice i).toPerm
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (reflect i x) (reflect i y) = _
    rw [dist_eq_norm,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [reflect_eq,h]
    ring

def flipped (K : C) (i : D) := simplicialComplexAffineImage K (reflect i) (twice i).injective

theorem mirror_cross (i : D) (h : ∀ x ∈ K.space, x i ≤ 1)
    (s : Finset V) (hs : s ∈ K.faces) (t : Finset V) (ht : t ∈ (flipped K i).faces) :
    convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) =
      convexHull ℝ ((s : Set V) ∩ (t : Set V)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx,hy⟩
  obtain ⟨u,hu,rfl⟩ := (simplicialComplexAffineImage_mem_faces _ _ _ _).mp ht
  rw [convexHull_finset_affineImage] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  have he : z i = 1 := by
    have h1 := h _ (_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,hs,hx⟩)
    have h2 := h _ (_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨u,hu,hz⟩)
    simp [reflect_eq] at h1
    linarith
  rw [mirror_fix i he] at hx ⊢
  have hz' := K.inter_subset_convexHull hs hu (show z ∈ _ from ⟨hx,hz⟩)
  rw [← coe_inter] at hz'
  have a := exposed (coord i) 1 (s:=s ∩ u)
    (fun y hy => h _ (_root_.Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨s,hs,subset_convexHull ℝ _ (mem_inter.mp hy).1⟩)) hz' he
  apply convexHull_mono _ a
  intro y hy
  obtain ⟨hsu,heq⟩ := mem_filter.mp hy
  have hsu' := mem_inter.mp hsu
  letI : DecidableEq V := fun _ _ => Classical.propDecidable _
  rw [coe_image]
  exact ⟨hsu'.1,y,hsu'.2,mirror_fix i heq⟩

end RitzPk.CornerV5.Placing
