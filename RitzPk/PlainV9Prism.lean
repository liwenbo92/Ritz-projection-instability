import RitzPk.PlainV9Basis
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} [NeZero d]
open Completion.Geometry
open GaugeLevel PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {X : Base Ω} {K : ℝ≥0}
variable {U : FixedRealization (innerDomain X.B)} {Y : Stage U 1}
namespace Join
variable (J : Join X Y)

def base (Y : Stage U 1) (x : E d) := (cut X.B).symm (Y.home.symm x)
def prismMap (H : Height X K) (w : E d × ℝ) := J.full H (X.A.ray (base Y w.1) w.2)

theorem base_label {x : E d} (hx : x ∈ frontier (Y.domain : Set (E d))) :
    X.B.g (base Y x) = 0 := by
  change x ∈ frontier (Y.home '' (cut X.B '' (X.B.proxy : Set (E d)))) at hx
  rw [← Homeomorph.image_frontier,← Homeomorph.image_frontier] at hx
  obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hx
  simpa only [base,Homeomorph.symm_apply_apply] using (X.B.proxy_edge p).mp hp

theorem inner (H : Height X K) {x : E d} (hx : x ∈ frontier (Y.domain : Set (E d))) :
    J.prismMap H (x,-(X.B.T/2)) = x := by
  have hp := (base_label hx)
  have h : cut X.B (base Y x) = Y.home.symm x := Homeomorph.apply_symm_apply _ _
  change J.T (H.home (X.A.ray (base Y x) _)) = _
  rw [← cut_apply]
  have hm : cut X.B (base Y x) ∈ closure (innerDomain X.B : Set (E d)) := by
    change _ ∈ closure (cut X.B '' (X.B.proxy : Set (E d)))
    rw [← Homeomorph.image_closure]
    exact ⟨_,frontier_subset_closure ((X.B.proxy_edge _).mpr hp),rfl⟩
  rw [fixed_cut X H hm,id_eq,J.inner_trace hp,h,Homeomorph.apply_symm_apply]

theorem realizes_shell (H : Height X K) :
    J.prismMap H '' (frontier (Y.domain : Set (E d)) ×ˢ Ico (-(X.B.T/2)) 0) =
      J.full H '' shell X.B := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    exact ⟨_,⟨_,(base_label hx),t,ht.1,ht.2,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨p,hp,t,l,u,rfl⟩,rfl⟩
  have hf : cut X.B p ∈ frontier (innerDomain X.B : Set (E d)) := by
    change _ ∈ frontier (cut X.B '' (X.B.proxy : Set (E d)))
    rw [← Homeomorph.image_frontier]
    exact mem_image_of_mem _ ((X.B.proxy_edge _).mpr hp)
  have he : Y.home (cut X.B p) ∈ frontier (Y.domain : Set (E d)) := by
    change _ ∈ frontier (Y.home '' (innerDomain X.B : Set (E d)))
    rw [← Homeomorph.image_frontier]
    exact mem_image_of_mem _ hf
  refine ⟨⟨_,t⟩,⟨he,l,u⟩,?_⟩
  simp [prismMap,base]

theorem bases (x y : E d) :
    dist (base Y x) (base Y y) ≤ 4*dist x y ∧ dist x y ≤ 4*dist (base Y x) (base Y y) := by
  have h : LipschitzWith 2 (cut X.B).symm := X.B.inverse_lip _ _
  have e := (h.comp Y.invLip).dist_le_mul x y
  have f := (Y.lip.comp (cut_lip X.B)).dist_le_mul (base Y x) (base Y y)
  simp only [Function.comp_apply,base,Homeomorph.apply_symm_apply] at e f
  unfold base
  constructor <;> norm_num at * <;> linarith

theorem bi (H : Height X K) {x y : E d}
    (hx : x ∈ frontier (Y.domain : Set (E d))) (hy : y ∈ frontier (Y.domain : Set (E d)))
    {s t : ℝ} (hs : |s| ≤ X.B.T) (ht : |t| ≤ X.B.T) :
    dist (J.prismMap H (x,s)) (J.prismMap H (y,t)) ≤
      ((↑((1+1/2)*Height.bound X K : ℝ≥0) : ℝ) * tubeCost X.A * 4) * dist (x,s) (y,t) ∧
    dist (x,s) (y,t) ≤ ((↑(Height.bound X K*2 : ℝ≥0) : ℝ) * tubeCost X.A * 4) *
      dist (J.prismMap H (x,s)) (J.prismMap H (y,t)) := by
  let u := X.A.ray (base Y x) s
  let v := X.A.ray (base Y y) t
  have hu := (J.bounds H).1.dist_le_mul u v
  have hl := (J.bounds H).2.dist_le_mul (J.full H u) (J.full H v)
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at hl
  have e := bases (Y := Y) x y
  have c := tubeCost_pos X.A
  have low := X.B.tube_lower (base_label hx) (base_label hy) hs ht
  have up := X.B.tube_upper (base Y x) (base Y y) s ht
  have cmp {a b : ℝ} (he : a ≤ 4*b) : max a |s-t| ≤ 4 * max b |s-t| := by
    apply max_le <;> linarith [le_max_left b |s-t|,le_max_right b |s-t|,abs_nonneg (s-t)]
  rw [Prod.dist_eq,Real.dist_eq]
  constructor
  · rw [mul_assoc,mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left
      (up.trans (mul_le_mul_of_nonneg_left (cmp e.1) c.le)) (NNReal.coe_nonneg _))
  apply (cmp e.2).trans
  have b := low.trans (mul_le_mul_of_nonneg_left hl c.le)
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by change 4 * (tubeCost X.A * (_ * dist (J.full H u) (J.full H v))) =
          _ * dist (J.full H u) (J.full H v)
        ring)

end Join
end RitzPk.FitV9.Tube
end
