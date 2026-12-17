import RitzPk.StepsV9Shape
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

def depth (X : Base Ω) := X.B.T/2
omit [NeZero d] in
theorem positive (X : Base Ω) : 0 < depth X := half_pos X.B.time_pos

def product (X : Base Ω) (Y : (projected X D).Flattening) :=
  frontier (Y.D : Set (E d)) ×ˢ Icc (-(depth X)) 0

theorem within {M : BoundaryFittedMesh Y.D} (U : Tile M m) :
    U.cell (depth X) ⊆ product X Y := fun ⟨_,_⟩ h => U.contains (positive X) h

theorem uniform (K : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Height X K), ∀ x ∈ product X Y, ∀ y ∈ product X Y,
      dist (J.prismMap Z x) (J.prismMap Z y) ≤ C*dist x y ∧
      dist x y ≤ C*dist (J.prismMap Z x) (J.prismMap Z y) := by
  let a := (↑((1+1/2)*Height.bound X K : ℝ≥0) : ℝ) * tubeCost X.A * 3
  let b := (↑(Height.bound X K*2 : ℝ≥0) : ℝ) * tubeCost X.A * 3
  refine ⟨max 1 (max a b),lt_max_of_lt_left one_pos,?_⟩
  have h {t : ℝ} (ht : t ∈ Icc (-depth X) 0) : |t| ≤ X.B.T := by
    unfold depth at ht
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2,X.B.time_pos]
  rintro Z ⟨x,u⟩ ⟨hx,hu⟩ ⟨y,v⟩ ⟨hy,hv⟩
  obtain ⟨e,f⟩ := J.bi Z hx hy (h hu) (h hv)
  exact ⟨e.trans (mul_le_mul_of_nonneg_right ((le_max_left a b).trans (le_max_right _ _))
    dist_nonneg),f.trans (mul_le_mul_of_nonneg_right
    ((le_max_right a b).trans (le_max_right _ _)) dist_nonneg)⟩

theorem metric (M : BoundaryFittedMesh Y.D) (H : AffineHierarchy Y.D M) (K : ℝ≥0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (Z : Height X K) (m : ℕ) (U : Tile (H.mesh m) m),
      a * dyadic m ≤ diam (J.prismMap Z '' U.cell (depth X)) ∧
      diam (J.prismMap Z '' U.cell (depth X)) ≤ b * dyadic m := by
  obtain ⟨C,hC,h⟩ := uniform J K
  have hr := positive X
  let b := C*max H.b (depth X)
  have hb : 0 < b := mul_pos hC (lt_max_of_lt_right hr)
  refine ⟨depth X/C,b,div_pos hr hC,hb,?_⟩
  intro Z m U
  have ht (x) (hx : x ∈ J.prismMap Z '' U.cell (depth X))
      (y) (hy : y ∈ J.prismMap Z '' U.cell (depth X)) : dist x y ≤ b*dyadic m := by
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    unfold b
    rw [mul_assoc]
    exact (h Z x (within U hx) y (within U hy)).1.trans
      (mul_le_mul_of_nonneg_left (U.width hr (fun t => (H.diameter m t).2) hx hy) hC.le)
  refine ⟨?_,diam_le_of_forall_dist_le (mul_pos hb (dyadic_pos m)).le ht⟩
  have hbd : Bornology.IsBounded (J.prismMap Z '' U.cell (depth X)) :=
    isBounded_iff.mpr ⟨_,fun _ hx _ hy => ht _ hx _ hy⟩
  obtain ⟨hu,hv⟩ := U.vertical (depth X)
  have hl := (h Z _ (within U hu) _ (within U hv)).2.trans
    (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hbd (mem_image_of_mem _ hu)
      (mem_image_of_mem _ hv)) hC.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm _ C]
  apply le_trans _ hl
  rw [Prod.dist_eq,Real.dist_eq]
  exact le_max_of_le_right (le_trans (by linarith) (neg_le_abs _))

end RitzPk.FitV9.Tube.Steps
end
