import RitzPk.PlaceV5Cap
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
variable {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32)

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {meshA L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

structure Trace (meshA : C) (r : ℝ) : Prop where
  center : r • top m ∈ meshA.vertices
  ends : ∀ x ∈ meshA.vertices, height x = r →
    x = r • top m ∨ ∃ i, x = axis r i

theorem face_node {s : Finset V} (hs : s ∈ meshA.faces) {x : V} (hx : x ∈ s) :
    x ∈ meshA.vertices :=
  by exact meshA.down_closed hs (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _)

theorem axis_ne (hr : 0 < r) (i : D) : axis r i ≠ r • top m := by
  obtain ⟨j,hj⟩ := exists_ne i
  have hp := mul_pos hr (top_positive m j)
  intro h
  have he := congrArg (fun x : V => x j) h
  simp [axis,hj] at he
  rcases he with h|h <;> simp [h] at hp

theorem missing (hr : 0 < r) (h : Trace meshA r) {s : Finset V} (hs : s ∈ meshA.faces) :
    ∃ i : D, axis r i ∉ s := by
  by_contra! ha
  let t := s.erase (r • top m)
  have hu (i : D) : axis r i ∈ t := mem_erase.mpr ⟨axis_ne hr i,ha i⟩
  have ht := meshA.down_closed hs (erase_subset (r • top m) s) ⟨_,hu 0⟩
  apply notMem_erase (r • top m) s
  apply (meshA.vertex_mem_convexHull_iff h.center ht).mp
  change r • top m ∈ convexHull ℝ (t : Set V)
  rw [← radial_sum]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (top_positive m i).le) (top_height m)
    (fun i _ => subset_convexHull ℝ _ (hu i))

theorem trace_sub (hr : 0 < r) (h : Trace meshA r) {s : Finset V} (hs : s ∈ meshA.faces)
    (hx : ∀ z ∈ s, height z = r) : s ∈ (cap m r).faces := by
  letI : DecidableEq V := fun _ _ => Classical.propDecidable _
  obtain ⟨i,hi⟩ := missing hr h hs
  have hn : (sector i).Nonempty := ⟨none,by simp [sector]⟩
  apply (cap m r).down_closed ((sector_legal hr i).mem hn) _ (meshA.nonempty_of_mem_faces hs)
  intro z hz
  rcases h.ends z (face_node hs hz) (hx _ hz) with h|⟨j,h⟩
  · subst z
    exact mem_image.mpr ⟨some none,by simp [sector],rfl⟩
  subst z
  have hj : j ≠ i := by rintro rfl; exact hi hz
  exact mem_image.mpr ⟨some (some j),by simp [sector,hj],rfl⟩

theorem cap_trace (m : ℕ) {r : ℝ} (hr : 0 < r) : Trace (cap m r) r := by
  constructor
  · letI : DecidableEq (E (m+2)) := fun _ _ => Classical.propDecidable _
    let i : Fin (m+2) := 0
    have hn : (sector i).Nonempty := ⟨none,by simp [sector]⟩
    exact face_node ((sector_legal hr i).mem hn)
      (mem_image.mpr ⟨some none,by simp [sector],rfl⟩)
  intro x hx he
  obtain ⟨s,_,heq⟩ := extract (v:=ap (m:=m) r) (p:=capPri) (f:={x}) hx
  letI : DecidableEq (E (m+2)) := fun _ _ => Classical.propDecidable _
  have hy : x ∈ s.image (ap r) := by rw [heq]; simp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  rcases j with _|(_|i)
  · simp [ap,height] at he
    linarith
  · exact Or.inl rfl
  exact Or.inr ⟨i,rfl⟩

end RitzPk.CornerV5.Placing
