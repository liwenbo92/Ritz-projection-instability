import RitzPk.PlaceV5Coords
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

def band (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m+2))) :=
  {x | (∀ i, 0 ≤ x i) ∧ 1/16 ≤ height x ∧ height x ≤ 1}

theorem convex_band (m : ℕ) : Convex ℝ (band m) := by
  rintro x ⟨hx,lx,ux⟩ y ⟨hy,ly,uy⟩ a b ha hb h
  have ht : height (a • x + b • y) = a * height x + b * height y := by
    simp [height,sum_add_distrib,mul_sum]
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),?_,?_⟩
  · rw [ht]
    nlinarith
  rw [ht]
  nlinarith

theorem loc_band {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 11/32) (i : Nodes m) :
    loc ε i ∈ band m := by
  refine ⟨loc_nonneg he hu i,?_⟩
  rw [loc_height]
  rcases i with ⟨b,i⟩|b|_|(_|i) <;> norm_num [scale]
  split <;> norm_num

theorem slice_mem (ε : ℝ) (b : Bool) {x : V} (hx : ∀ i, 0 ≤ x i)
    (ht : height x = 1) :
    scale b • x ∈ convexHull ℝ (Set.range (loc (m:=m) ε)) := by
  have he : (∑ i, x i • loc ε (ray b i)) = scale b • x := by
    ext j
    simp [loc,ray,Pi.single_apply,ite_mul,mul_comm]
  rw [← he]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx i) ht
    (fun i _ => subset_convexHull ℝ _ ⟨ray b i,rfl⟩)

theorem layer_space (m : ℕ) {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 11/32) :
    (layer m ε).space = band m := by
  rw [layer,space _ pri_inj]
  refine Set.Subset.antisymm (convexHull_min (Set.range_subset_iff.mpr
    (loc_band he hu)) (convex_band m)) ?_
  rintro x ⟨hx,hl,hr⟩
  have hp : 0 < height x := by linarith
  let u := (height x)⁻¹ • x
  have hn (i) : 0 ≤ u i := mul_nonneg (inv_nonneg.mpr hp.le) (hx i)
  have ht : height u = 1 := by rw [scale_height,inv_mul_cancel₀ hp.ne']
  have hc := (convex_convexHull ℝ _)
    (slice_mem ε true hn ht) (slice_mem ε false hn ht)
    (show 0 ≤ (16*height x-1)/15 by linarith)
    (show 0 ≤ (16-16*height x)/15 by linarith) (by ring)
  rw [smul_smul _ (scale true) u,smul_smul _ (scale false) u,← add_smul,show (16*height x-1)/15 * scale true +
    (16-16*height x)/15 * scale false = height x by norm_num [scale]; ring] at hc
  simpa [u,smul_smul,hp.ne'] using hc

end RitzPk.CornerV5.Placing
