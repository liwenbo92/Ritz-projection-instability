import RitzPk.Completion.Geometry.PieceNormalBoundaryPaths
import RitzMain.Realization.BoundaryGraphShortPaths

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.P18
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric InnerProductSpace
open scoped Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {z : E d}

def chartDefect (G : BoundaryGraph (Ω:Set (E d)) z) (x : E d) : ℝ :=
  inner ℝ G.axis (x-z)-G.height (tangentPart G.axis (x-z))

theorem chartDefect_lipschitz (G : BoundaryGraph (Ω:Set (E d)) z)
    {M : ℝ≥0} (hG : LipschitzWith M G.height) :
    LipschitzWith (M+1) (chartDefect G) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hv : |inner ℝ G.axis (x-z)-inner ℝ G.axis (y-z)|≤dist x y := by
    rw [←inner_sub_right,sub_sub_sub_cancel_right]
    simpa only [Real.norm_eq_abs,G.axis_unit,one_mul,dist_eq_norm] using
      norm_inner_le_norm (𝕜:=ℝ) G.axis (x-y)
  have he : tangentPart G.axis (x-z)-tangentPart G.axis (y-z)=
      tangentPart G.axis (x-y) := by
    have h:=congrArg (fun v : tangentSubspace G.axis=>(v:E d))
      (map_sub (tangentProjection G.axis G.axis_unit) (x-z) (y-z))
    simpa only [tangentProjection_coe,Submodule.coe_sub,sub_sub_sub_cancel_right] using h.symm
  have hp : dist (tangentPart G.axis (x-z)) (tangentPart G.axis (y-z))≤dist x y := by
    rw [dist_eq_norm,he,dist_eq_norm]
    exact norm_tangentPart_le G.axis_unit (x-y)
  have hh : |G.height (tangentPart G.axis (x-z))-G.height (tangentPart G.axis (y-z))|≤
      (M:ℝ)*dist x y := by
    simpa only [Real.dist_eq] using
      (hG.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp M.coe_nonneg)
  rw [NNReal.coe_add,NNReal.coe_one,Real.dist_eq]
  calc
    |chartDefect G x-chartDefect G y|=
        |(inner ℝ G.axis (x-z)-inner ℝ G.axis (y-z))-
          (G.height (tangentPart G.axis (x-z))-G.height (tangentPart G.axis (y-z)))| := by
      congr 1
      dsimp only [chartDefect]
      ring
    _ ≤ |inner ℝ G.axis (x-z)-inner ℝ G.axis (y-z)|+
        |G.height (tangentPart G.axis (x-z))-G.height (tangentPart G.axis (y-z))| := abs_sub _ _
    _ ≤ dist x y+(M:ℝ)*dist x y := add_le_add hv hh
    _ = ((M:ℝ)+1)*dist x y := by ring

/-- The chart axis is a strict graph direction. It is not asserted to
be a classical normal at a Lipschitz corner. -/
theorem chartDefect_shift (G : BoundaryGraph (Ω:Set (E d)) z) (x : E d) (t : ℝ) :
    chartDefect G (x+t • G.axis)=chartDefect G x+t := by
  have hc : x+t • G.axis-z=(x-z)+t • G.axis := by abel
  have hp : tangentPart G.axis (x+t • G.axis-z)=tangentPart G.axis (x-z) := by
    unfold tangentPart
    rw [hc,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,G.axis_unit]
    simp only [one_pow,mul_one,add_smul]
    abel
  dsimp only [chartDefect]
  rw [hp,hc,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,G.axis_unit]
  simp only [one_pow,mul_one]
  ring

theorem chartDefect_frontier (G : BoundaryGraph (Ω:Set (E d)) z)
    {M : ℝ≥0} (hG : LipschitzWith M G.height) {x : E d}
    (hx : x∈frontier (Ω:Set (E d))) (hxball : x∈ball z G.radius) :
    chartDefect G x=0 := by
  exact sub_eq_zero.mpr ((G.frontier_iff_eq Ω.isOpen hG hxball).mp hx)

def coneAperture (M : ℝ≥0) : ℝ := 1/(2*((M:ℝ)+1))

theorem coneAperture_pos (M : ℝ≥0) : 0<coneAperture M := by
  unfold coneAperture
  positivity

theorem coneAperture_le_one (M : ℝ≥0) : coneAperture M≤1 := by
  unfold coneAperture
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*((M:ℝ)+1))).mpr
  nlinarith [M.coe_nonneg]

theorem coneAperture_mul (M : ℝ≥0) : ((M:ℝ)+1)*coneAperture M=1/2 := by
  unfold coneAperture
  have h : (M:ℝ)+1≠0 := ne_of_gt (by positivity)
  field_simp [h] <;> ring

/-- Every point of the closed cone ball stays inside the original
chart and has a quantitative defect of the same sign as the axis time. -/
theorem chart_cone_defect (G : BoundaryGraph (Ω:Set (E d)) z)
    {M : ℝ≥0} (hG : LipschitzWith M G.height) {x : E d}
    (hx : x∈frontier (Ω:Set (E d))) (hxball : x∈ball z (G.radius/4))
    (t : ℝ) (ht : |t|≤G.radius/4) {y : E d}
    (hy : y∈closedBall (x+t • G.axis) (coneAperture M*|t|)) :
    y∈ball z G.radius ∧ |chartDefect G y-t|≤|t|/2 := by
  have hxlarge : x∈ball z G.radius :=
    (ball_subset_ball (by linarith [G.radius_pos])) hxball
  have hzero := chartDefect_frontier G hG hx hxlarge
  have hshift : chartDefect G (x+t • G.axis)=t := by
    rw [chartDefect_shift,hzero,zero_add]
  have hcenter : dist (x+t • G.axis) x=|t| := by
    rw [dist_eq_norm,show x+t • G.axis-x=t • G.axis by abel,
      norm_smul,Real.norm_eq_abs,G.axis_unit,mul_one]
  have hsmall : coneAperture M*|t|≤|t| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (coneAperture_le_one M) (abs_nonneg t)
  have hnear : y∈ball z G.radius := by
    have h1:=dist_triangle y (x+t • G.axis) z
    have h2:=dist_triangle (x+t • G.axis) x z
    rw [hcenter] at h2
    change dist y (x+t • G.axis)≤coneAperture M*|t| at hy
    change dist x z<G.radius/4 at hxball
    change dist y z<G.radius
    linarith [G.radius_pos]
  refine ⟨hnear,?_⟩
  have hdist := (chartDefect_lipschitz G hG).dist_le_mul y (x+t • G.axis)
  rw [hshift,Real.dist_eq,NNReal.coe_add,NNReal.coe_one] at hdist
  calc
    |chartDefect G y-t|≤((M:ℝ)+1)*dist y (x+t • G.axis) := hdist
    _ ≤ ((M:ℝ)+1)*(coneAperture M*|t|) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    _ = |t|/2 := by rw [←mul_assoc,coneAperture_mul]; ring

/-- A buffered interior cone, on the actual occupied side. -/
theorem chart_interior_cone (G : BoundaryGraph (Ω:Set (E d)) z)
    {M : ℝ≥0} (hG : LipschitzWith M G.height) {x : E d}
    (hx : x∈frontier (Ω:Set (E d))) (hxball : x∈ball z (G.radius/4))
    (t : ℝ) (ht : 0<t) (htsmall : t≤G.radius/4) :
    closedBall (x-t • G.axis) (coneAperture M*t)⊆(Ω:Set (E d)) := by
  intro y hy
  have hy' : y∈closedBall (x+(-t) • G.axis) (coneAperture M*|-t|) := by
    simpa only [neg_smul,sub_eq_add_neg,abs_neg,abs_of_pos ht] using hy
  obtain ⟨hyball,hydef⟩ := chart_cone_defect G hG hx hxball (-t)
    (by simpa only [abs_neg,abs_of_pos ht] using htsmall) hy'
  rw [abs_neg,abs_of_pos ht] at hydef
  have hupper := (abs_le.mp hydef).2
  apply (G.mem_iff y hyball).mpr
  apply sub_neg.mp
  change chartDefect G y<0
  linarith

/-- The exterior cone avoids the closure, so it records the unoccupied
side rather than only avoiding the open domain. -/
theorem chart_exterior_cone (G : BoundaryGraph (Ω:Set (E d)) z)
    {M : ℝ≥0} (hG : LipschitzWith M G.height) {x : E d}
    (hx : x∈frontier (Ω:Set (E d))) (hxball : x∈ball z (G.radius/4))
    (t : ℝ) (ht : 0<t) (htsmall : t≤G.radius/4) :
    closedBall (x+t • G.axis) (coneAperture M*t)⊆(closure (Ω:Set (E d)))ᶜ := by
  intro y hy
  obtain ⟨hyball,hydef⟩ := chart_cone_defect G hG hx hxball t
    (by simpa only [abs_of_pos ht] using htsmall)
    (by simpa only [abs_of_pos ht] using hy)
  rw [abs_of_pos ht] at hydef
  have hlower := (abs_le.mp hydef).1
  intro hyclosure
  have hle := (G.mem_closure_iff_le Ω.isOpen hG hyball).mp hyclosure
  have hnonpos : chartDefect G y≤0 := sub_nonpos.mpr hle
  linarith

end RitzPk.Completion.Geometry.P18
