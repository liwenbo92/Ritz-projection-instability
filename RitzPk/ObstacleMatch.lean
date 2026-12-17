import RitzPk.ObstacleDensity
import RitzPk.ObstacleShift
import RitzPk.ObstacleWindows

/-! A matched a.e. estimate against unit normals of the graph with slope g.
The arbitrary constant face vector need not itself be a unit normal. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open Metric RitzMain.Analysis.Sobolev RitzMain.Geometry ResolvedDomain MeasureTheory

variable {D : TopologicalSpace.Opens (E 2)} {κ L ε : ℝ}

def Aligned (s : ℝ) (v : E 2) := v 0 + s * v 1 = 0 ∧ 1/2 ≤ v 1

def Compatible (s : ℝ) (m : E 2) (ε : ℝ) :=
  |m 0 + s * m 1| ≤ 2*ε ∧ 1/2 ≤ m 1 + ε

theorem compatible {x : ℝ} {v m : E 2} (hv : Aligned (g x) v) (he : dist v m ≤ ε) :
    Compatible (g x) m ε := by
  have h0 := (coord_dist v m 0).trans he
  have h1 := (coord_dist v m 1).trans he
  refine ⟨?_,by linarith [hv.2,abs_le.mp h1]⟩
  rw [show m 0 + g x*m 1 = (m 0-v 0) + g x*(m 1-v 1) by linarith [hv.1]]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_sub_comm (m 0),abs_sub_comm (m 1),two_mul]
  exact add_le_add h0 ((mul_le_of_le_one_left (abs_nonneg _)
    ((g_bound x).trans (by norm_num))).trans h1)

theorem compatible_gap {x y : ℝ} {m : E 2}
    (hx : Compatible (g x) m ε) (hy : Compatible (g y) m ε) :
    g x - g y ≤ 16*ε := by
  have hε : 0 ≤ ε := by linarith [hx.1, abs_nonneg (m 0 + g x * m 1)]
  by_cases h : 1/4 ≤ ε
  · linarith [abs_le.mp (g_bound x), abs_le.mp (g_bound y)]
  by_contra! hf
  have hm : 1/4 ≤ m 1 := by linarith [hx.2]
  nlinarith [abs_le.mp hx.1,abs_le.mp hy.1,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ g x - g y by linarith)]

structure Matched (M : BoundaryFittedMesh D) (κ L ε : ℝ) where
  ne : (D : Set (E 2)).Nonempty
  shape : M.ShapeBound κ
  center : E 2
  onBoundary : center ∈ frontier (D : Set (E 2))
  edge : ∃ f ∈ M.complex.faces, f.card = 2 ∧ center ∈ convexHull ℝ (f : Set (E 2)) ∧
    convexHull ℝ (f : Set (E 2)) ⊆ frontier (D : Set (E 2))
  horizontal : E 2 → ℝ
  continuous : Continuous horizontal
  atCenter : horizontal center = 0
  secant : ∀ z ∈ frontier (D : Set (E 2)), dist z center ≤ M.maxDiameter →
    dist z center ≤ L * |horizontal z|
  normals : ∀ f ∈ M.complex.faces, f.card = 2 →
    center ∈ convexHull ℝ (f : Set (E 2)) →
    convexHull ℝ (f : Set (E 2)) ⊆ frontier (D : Set (E 2)) →
    ∃ (m : E 2) (B : Set (E 2)), Measure.hausdorffMeasure ((2-1 : ℕ) : ℝ) B = 0 ∧
      ∀ z ∈ intrinsicInterior ℝ (convexHull ℝ (f : Set (E 2))) \ B,
        ∃ v : E 2, Aligned (g (horizontal z)) v ∧ dist v m ≤ ε

variable {M : BoundaryFittedMesh D}

theorem Matched.arc (P : Matched M κ L ε) (hk : 0 < κ) (hl : 0 < L)
    (n : ℕ) (h : 16*κ*L / lam (n+1) ≤ M.minDiameter) :
    ∃ (m : E 2) (a b : ℝ), 4 / lam (n+1) ≤ b-a ∧
      ∀ t ∈ Icc a b, Compatible (g t) m ε := by
  obtain ⟨f,hf,hc,hx,hfr⟩ := P.edge
  let S := convexHull ℝ (f : Set (E 2))
  obtain ⟨m,B,hB,he⟩ := P.normals f hf hc hx hfr
  have hcomp : ∀ z ∈ S, Compatible (g (P.horizontal z)) m ε := by
    let C := {z | Compatible (g (P.horizontal z)) m ε}
    have hclosed : IsClosed C := by
      unfold C Compatible
      rw [Set.setOf_and]
      exact (isClosed_le (by have := P.continuous; have := continuous_g; fun_prop)
        continuous_const).inter (isClosed_le continuous_const continuous_const)
    intro z hz
    refine closure_minimal (t:=C) ?_ hclosed (dense_facet M hf hc hB hz)
    intro y hy
    obtain ⟨v,hv,hd⟩ := he y hy
    exact compatible hv hd
  have hd : ∀ z ∈ S, dist z P.center ≤ M.maxDiameter := by
    obtain ⟨t,ht⟩ := face_in_topCell M hf
    have hsub : S ⊆ simplicialTopCellHull M.complex t :=
      convexHull_mono (Finset.coe_subset.mpr ht)
    intro z hz
    exact (dist_le_diam_of_mem (simplicialTopCellHull_isCompact M.complex t).isBounded
      (hsub hz) (hsub hx)).trans ((M.maxDiameter_isGreatest P.ne).2 (mem_range_self t))
  have hlam := lam_pos (n+1)
  have hfar : ∃ z ∈ S, 4 / lam (n+1) ≤ |P.horizontal z| := by
    by_contra! hn
    have hs := radius_on_face_shift P.center M P.ne hk P.shape hf hc
      (show (0 : Fin 2) ≠ 1 by decide) (show 0 ≤ L*(4 / lam (n+1)) by positivity)
      (by
        intro z hz
        have hz' : z ∈ S := subset_convexHull ℝ _ hz
        have hu := (P.secant z (hfr hz') (hd z hz')).trans
          (mul_le_mul_of_nonneg_left (hn z hz').le hl.le)
        exact ⟨(coord_dist _ _ _).trans hu, (coord_dist _ _ _).trans hu⟩)
    have ht := h.trans hs
    field_simp at ht
    nlinarith [mul_pos hk hl]
  obtain ⟨z,hz,hz'⟩ := hfar
  have pre : IsPreconnected S := (convex_convexHull _ _).isPreconnected
  have aux : ∀ t ∈ P.horizontal '' S, Compatible (g t) m ε := by
    rintro _ ⟨y,hy,rfl⟩
    exact hcomp y hy
  rcases le_abs.mp hz' with hpos|hneg
  · exact ⟨m,P.horizontal P.center,P.horizontal z,by rw [P.atCenter,sub_zero]; exact hpos,
      fun t ht => aux _ (pre.intermediate_value hx hz P.continuous.continuousOn ht)⟩
  · exact ⟨m,P.horizontal z,P.horizontal P.center,by rw [P.atCenter,zero_sub]; exact hneg,
      fun t ht => aux _ (pre.intermediate_value hz hx P.continuous.continuousOn ht)⟩

theorem Matched.window (P : Matched M κ L ε) (hk : 0 < κ) (hl : 0 < L)
    (n : ℕ) (h : 16*κ*L / lam (n+1) ≤ M.minDiameter) :
    a (n+1) ≤ 16*ε := by
  obtain ⟨m,b,c,hbc,hc⟩ := P.arc hk hl n h
  obtain ⟨x,hx,y,hy,_,hxy⟩ := oscillation n b c hbc
  exact hxy.trans (compatible_gap (hc x hx) (hc y hy))

end RitzPk.Obstacle.Sparse
