import RitzPk.FitV8Cells
import RitzPk.Completion.Geometry.ChamberConstruction
import RitzPk.Completion.Geometry.PrismLipCover
import RitzMain.Geometry.SimplicialComplexAffineTransport
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Completion.Geometry Completion.Geometry.Chamber
open Completion.Geometry.Transition (Mesh Cell)
open Set Metric
open scoped NNReal Classical
variable {d a b : ℕ} {K : Mesh d} {s t : Finset (Point d)}

abbrev hull (s : Finset (Point d)) := convexHull ℝ (s : Cell d)

theorem nodal (hs : s ∈ K.faces) (hc : s.card = d+1) (f : Point d → Point d) :
    ∃ A : Point d →ᵃ[ℝ] Point d, EqOn A f (s : Cell d) := by
  have hr : d+1 = Module.finrank ℝ (Point d) + 1 := by
    simpa only [Fintype.card_fin] using (chainBasis (Equiv.refl (Fin d))).card_eq_finrank_add_one
  have hc' : Fintype.card s = Module.finrank ℝ (Point d) + 1 := by
    simpa only [Fintype.card_coe] using hc.trans hr
  have htop := (K.indep hs).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hc'
  let B : AffineBasis s ℝ (Point d) := ⟨Subtype.val,K.indep hs,htop⟩
  let A : Point d →ᵃ[ℝ] Point d :=
    ∑ i : s, ((LinearMap.toSpanSingleton ℝ _ (f i)).toAffineMap.comp (B.coord i))
  refine ⟨A,?_⟩
  intro x hx
  let j : s := ⟨x,hx⟩
  change A (B j) = f j
  let ev : (Point d →ᵃ[ℝ] Point d) →+ Point d := ⟨⟨fun Z => Z (B j),rfl⟩,fun _ _ => rfl⟩
  change ev A = f j
  unfold A
  rw [map_sum,Finset.sum_eq_single j]
  · change B.coord j (B j) • f j = _
    rw [B.coord_apply_eq,one_smul]
  · intro i _ hij
    change B.coord i (B j) • f i = _
    rw [B.coord_apply_ne hij,zero_smul]
  · simp

theorem half_lip (A : Point d →ᵃ[ℝ] Point d)
    {x : Point d} {r : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ closedBall x r, dist (A y) (A x) ≤ r/2) :
    LipschitzWith (1/2) A := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  by_cases hu : u = v
  · simp [hu]
  let c := r / ‖u-v‖
  have hv : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have hc : 0 < c := div_pos hr hv
  have he : c * ‖u-v‖ = r := div_mul_cancel₀ r hv.ne'
  have h₁ : c • (u-v) + x ∈ closedBall x r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hc.le,he]
  have h₂ := h _ h₁
  rw [dist_eq_norm,← vsub_eq_sub,← A.linearMap_vsub,vsub_eq_sub,add_sub_cancel_right,
    map_smul,norm_smul,Real.norm_of_nonneg hc.le,← vsub_eq_sub,A.linearMap_vsub,
    vsub_eq_sub,← dist_eq_norm] at h₂
  rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,dist_eq_norm u v]
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith

theorem local_lip (A : Point d →ᵃ[ℝ] Point d)
    (hr : 0 < physicalInradius (hull s)) {M : ℝ} (hm : 0 < M)
    (hshape : diam (hull s) / physicalInradius (hull s) ≤ M)
    (hv : ∀ u ∈ s, ∀ v ∈ s, 8*M*dist (A u) (A v) ≤ dist u v) :
    LipschitzWith (1/2) A := by
  let R := physicalInradius (hull s)
  obtain ⟨r,⟨_,x,hx⟩,hr'⟩ := exists_lt_of_lt_csSup
    (show inscribedRadii (hull s) |>.Nonempty from by
      by_contra he
      rw [physicalInradius,not_nonempty_iff_eq_empty.mp he,Real.sSup_empty] at hr
      exact lt_irrefl _ hr) (show R/2 < sSup (inscribedRadii (hull s)) from half_lt_self hr)
  have hpos : 0 < r := (half_pos hr).trans hr'
  have hy := hx (mem_closedBall_self hpos.le)
  obtain ⟨v,hv'⟩ : (s : Cell d).Nonempty := by
    by_contra he
    simp [hull,not_nonempty_iff_eq_empty.mp he] at hy
  have hb : Bornology.IsBounded (hull s) := s.finite_toSet.isCompact_convexHull ℝ |>.isBounded
  have hA : A '' hull s ⊆ closedBall (A v) (r/4) := by
    rw [hull,A.image_convexHull]
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨u,hu,rfl⟩
    have h := (hv u hu v hv').trans ((dist_le_diam_of_mem hb
      (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv')).trans ((div_le_iff₀ hr).mp hshape))
    rw [mem_closedBall]
    apply (mul_le_mul_iff_right₀ (show 0 < 8*M by positivity)).mp
    change 8*M*dist (A u) (A v) ≤ M*R at h
    nlinarith [mul_lt_mul_of_pos_left hr' hm]
  apply half_lip A hpos
  intro y hy'
  linarith [dist_triangle_right (A y) (A x) (A v),
    mem_closedBall.mp (hA (mem_image_of_mem _ (hx hy'))),mem_closedBall.mp (hA (mem_image_of_mem _ hy))]

end RitzPk.FitV8.Step
