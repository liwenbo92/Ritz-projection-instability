import RitzPk.TileV5RootStar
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

open RitzMain.Analysis.ScaleSelection
open scoped Pointwise
variable {a b κ : ℝ}

theorem whole_hat (he : 0 < ε) (hu : ε ≤ 11/32)
    {n : ℕ} (hn : 1 ≤ n) (hh : Hosts (unit (stack m he hu n)) L r)
    (hr : 0 < r) (x : V) :
    physicalNodalInterpolant L (spikeAt (r • top m)) (r • x) =
      physicalNodalInterpolant (unit (stack m he hu 1)) (spikeAt (top m)) x := by
  let P := unit (stack m he hu 1)
  have hsame (t : Finset V) (ht : top m ∈ t) :
      t ∈ (unit (stack m he hu n)).faces ↔ t ∈ P.faces := by
    cases n with
    | zero => omega
    | succ i => exact (root_faces he hu i ht).trans (root_faces he hu 0 ht).symm
  have hin : Function.Injective (fun z : V => r • z) := smul_right_injective _ hr.ne'
  by_cases h : physicalNodalInterpolant P (spikeAt (top m)) x = 0
  · by_cases h' : physicalNodalInterpolant L (spikeAt (r • top m)) (r • x) = 0
    · exact h'.trans h.symm
    obtain ⟨t,ht,hy⟩ := hat_support _ _ _ h'
    obtain ⟨u,hf,heq⟩ := hh.lift _ t.property.1 _ (root_inside m) hy
    rw [heq] at hy
    obtain ⟨y,hz,hy'⟩ := mem_image.mp hy
    have hy₁ : y = top m := hin hy'
    subst y
    let s : simplicialTopCells P := ⟨u,(hsame u hz).mp hf,by
      have hc := t.property.2
      rwa [heq,card_image_of_injective _ hin] at hc⟩
    apply agree_scaled P L hr (top m) x s t heq
    change r • x ∈ convexHull ℝ (t.val : Set V) at ht
    rw [heq,coe_image] at ht
    change r • x ∈ convexHull ℝ (dilate (m+2) r '' (u : Set V)) at ht
    rw [← (dilate (m+2) r).image_convexHull] at ht
    obtain ⟨z,hz,hxz⟩ := ht
    have he' : z = x := hin hxz
    subst z
    exact hz
  obtain ⟨s,hs,hp⟩ := hat_support _ _ _ h
  let t : simplicialTopCells L :=
    ⟨_,hh.embed _ ((hsame _ hp).mpr s.property.1),
      by rw [card_image_of_injective _ hin,s.property.2]⟩
  exact agree_scaled P L hr (top m) x s t rfl hs

end RitzPk.CornerV5.Placing
