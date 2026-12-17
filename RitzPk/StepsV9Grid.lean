import RitzPk.StepsV9Glue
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

structure Tile (M : BoundaryFittedMesh O) (m : ℕ) where
  face : Finset (E d)
  mem : face ∈ M.complex.faces
  dim : face.card = d
  bd : convexHull ℝ (face : Set (E d)) ⊆ frontier (O : Set (E d))
  pivot : face
  row : Fin (2^m)

variable {m : ℕ}
def Tile.cell (U : Tile M m) (r : ℝ) := slab r (r*dyadic m) U.row U.pivot
def Tile.nodes (U : Tile M m) (r : ℝ) := corners r (r*dyadic m) U.row U.pivot

theorem total (r : ℝ) (m : ℕ) : ((2^m : ℕ):ℝ)*(r*dyadic m) = r := by
  simp only [dyadic,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
  field_simp

theorem Tile.contains (U : Tile M m) (hr : 0 < r) {x : E d} {t : ℝ}
    (hx : (x,t) ∈ U.cell r) :
    x ∈ frontier (O : Set (E d)) ∧ t ∈ Icc (-r) 0 := by
  obtain ⟨⟨y,u⟩,hy,h⟩ := hx
  change (y,((U.row.val:ℝ)+u)*(r*dyadic m)-r) = (x,t) at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  obtain ⟨a,b,c⟩ := band U.pivot hy
  have he : (U.row.val:ℝ) + 1 ≤ ((2^m:ℕ):ℝ) := by exact_mod_cast U.row.isLt
  have hh := mul_pos hr (dyadic_pos m)
  refine ⟨U.bd a,?_,?_⟩
  · linarith [mul_nonneg (add_nonneg (Nat.cast_nonneg U.row.val) b) hh.le]
  have ha := mul_le_mul_of_nonneg_right (add_le_add_right c (U.row.val:ℝ)) hh.le
  linarith [total r m,mul_le_mul_of_nonneg_right he hh.le]

theorem tiles (M : BoundaryFittedMesh O) (m : ℕ)
    (reg : (O : Set (E d)) = interior (closure (O : Set (E d)))) (hr : 0 < r) :
    (⋃ U : Tile M m, U.cell r) = frontier (O : Set (E d)) ×ˢ Icc (-r) 0 := by
  apply Subset.antisymm
  · exact iUnion_subset fun U ⟨_,_⟩ h => U.contains hr h
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  obtain ⟨s,hs,hd,hx,hb⟩ := ResolvedDomain.boundary_facet M reg hx
  change t ∈ Icc (-r) 0 at ht
  let h := r*dyadic m
  have hh : 0 < h := mul_pos hr (dyadic_pos m)
  let a := (t+r)/h
  have ha : 0 ≤ a := div_nonneg (by linarith [ht.1]) hh.le
  have he : a ≤ ((2^m:ℕ):ℝ) := (div_le_iff₀ hh).mpr (by
    change t+r ≤ _*(r*dyadic m)
    rw [total]; linarith [ht.2])
  obtain ⟨i,hi,h1,h2⟩ : ∃ i : ℕ, i < 2^m ∧ (i:ℝ) ≤ a ∧ a ≤ i+1 := by
    rcases he.eq_or_lt with he|he
    · have hp : 0 < (2:ℕ)^m := by positivity
      refine ⟨2^m-1,by omega,?_,?_⟩ <;> rw [he] <;> norm_cast <;> omega
    exact ⟨⌊a⌋₊,by exact_mod_cast (Nat.floor_le ha).trans_lt he,Nat.floor_le ha,(Nat.lt_floor_add_one a).le⟩
  have hc : (x,a-i) ∈ ⋃ p, piece s p := by
    rw [cover]
    exact ⟨hx,sub_nonneg.mpr h1,by change a-i ≤ 1; linarith⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp hc
  refine mem_iUnion.mpr ⟨⟨s,hs,hd,hb,p,⟨i,hi⟩⟩,(x,a-i),hp,?_⟩
  change (x,((i:ℝ)+(a-i))*h-r) = (x,t)
  rw [add_sub_cancel,show a*h=t+r from div_mul_cancel₀ _ hh.ne',add_sub_cancel_right]

end RitzPk.FitV9.Tube.Steps
end
