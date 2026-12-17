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

theorem centroid_witness {s : Finset V} (hs : s ∈ K.faces) :
    ∃ x ∈ convexHull ℝ (s : Set V), ∀ t : Finset V,
      x ∈ convexHull ℝ ((s : Set V) ∩ (t : Set V)) → s ⊆ t := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr (K.nonempty_of_mem_faces hs)
  let v := fun i : s => (i : V)
  let w := fun _ : s => (s.card : ℝ)⁻¹
  have hw : ∑ i, w i = 1 := by simp [w,hp.ne']
  refine ⟨∑ i, w i • v i, (convex_convexHull ℝ _).sum_mem
    (fun _ _ => (inv_pos.mpr hp).le) hw
    (fun i _ => subset_convexHull ℝ _ i.property),?_⟩
  intro t ht
  let u := univ.filter (fun i : s => v i ∈ t)
  have he : (s : Set V) ∩ (t : Set V) = v '' (u : Set s) := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨i.property,(mem_filter.mp hi).2⟩
  rw [he,hull_image] at ht
  obtain ⟨a,_,ha,hz,heq⟩ := ht
  have hh := (K.indep hs).eq_of_sum_eq_sum (w₁:=a) (w₂:=w)
    (ha.trans hw.symm) heq
  intro x hx
  let i : s := ⟨x,hx⟩
  by_contra hn
  have h : a i = 0 := hz i fun hi => hn (mem_filter.mp hi).2
  exact (inv_pos.mpr hp).ne' ((hh i (mem_univ i)).symm.trans h)

theorem equal_ends (hr : 0 < r) (hK : Trace K r) (hL : Trace L r)
    (hk : ∀ z ∈ K.space, height z ≤ r) (hl : ∀ z ∈ L.space, r ≤ height z)
    (hs : ∀ z : V, height z = r → (z ∈ K.space ↔ z ∈ L.space))
    {s : Finset V} (he : ∀ z ∈ s, height z = r) : s ∈ K.faces ↔ s ∈ L.faces := by
  have hh : ∀ z ∈ convexHull ℝ (s : Set V), height z = r := by
    intro z hz
    exact convexHull_min (t:={y | CornerV5.height m y = r}) (fun y hy => he y hy)
      ((convex_singleton r).linear_preimage (CornerV5.height m).toLinearMap) hz
  constructor
  · intro h
    obtain ⟨x,hx,hsub⟩ := centroid_witness h
    obtain ⟨t,ht,hy⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp
      ((hs x (hh x hx)).mp (K.convexHull_subset_space h hx))
    exact L.down_closed ht (hsub _ ((match_ends hr hK hL hk hl s h t ht).subset ⟨hx,hy⟩))
      (K.nonempty_of_mem_faces h)
  intro h
  obtain ⟨x,hx,hsub⟩ := centroid_witness h
  obtain ⟨t,ht,hy⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp
    ((hs x (hh x hx)).mpr (L.convexHull_subset_space h hx))
  apply K.down_closed ht _ (L.nonempty_of_mem_faces h)
  apply hsub
  rw [Set.inter_comm,← match_ends hr hK hL hk hl t ht s h]
  exact ⟨hy,hx⟩

end RitzPk.CornerV5.Placing
