import RitzPk.Completion.Geometry.MatchedFacetNormal

/-! Uniqueness at a single boundary point. Stationarity of the normal scalar
on the entire frontier determines a derivative for any one-sided graph at
that point. The actual volume cell selects its positive coorientation. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.StationaryNormal
open Set Metric RitzMain.Analysis.Sobolev RitzMain.Geometry
open Completion Completion.Geometry
open scoped NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Transfer the one-point stationarity condition to the Lipschitz boundary
graph. The graph is only differentiated at its center. -/
theorem graph_derivative {x n : E d} (hn : ‖n‖ = 1)
    (hstat : HasFDerivWithinAt (fun y => inner ℝ n y) (0 : E d →L[ℝ] ℝ)
      (frontier (Ω : Set (E d))) x)
    (G : BoundaryGraph (Ω : Set (E d)) x) {M : ℝ≥0} (hG : LipschitzWith M G.height) :
    inner ℝ n G.axis ≠ 0 ∧
      HasFDerivAt (fun u : tangentSubspace G.axis => G.height u)
        (MixedJoin.projectedGraphSlope G.axis n) 0 := by
  let φ : tangentSubspace G.axis → E d :=
    fun u => chartPoint x G.axis u (G.height u)
  have hheight : LipschitzWith M (fun u : tangentSubspace G.axis => G.height u) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa only [Subtype.dist_eq] using hG.dist_le_mul (u : E d) (v : E d)
  have hφ : LipschitzWith (graphParameterFactor M) φ :=
    chartParameter_lipschitz x G.axis G.axis_unit hheight
  have hφ0 : φ 0 = x := by simp [φ,chartPoint,G.height_zero]
  let V : Set (tangentSubspace G.axis) := φ ⁻¹' ball x G.radius
  have hV : IsOpen V := isOpen_ball.preimage hφ.continuous
  have h0 : (0 : tangentSubspace G.axis) ∈ V := by
    change φ 0 ∈ ball x G.radius
    rw [hφ0]
    exact mem_ball_self G.radius_pos
  have hmaps : MapsTo φ V (frontier (Ω : Set (E d))) := by
    intro u hu
    apply (G.frontier_iff_eq Ω.isOpen hG (show φ u ∈ ball x G.radius from hu)).mpr
    change inner ℝ G.axis (chartPoint x G.axis u (G.height u)-x) =
      G.height (tangentPart G.axis (chartPoint x G.axis u (G.height u)-x))
    rw [normalCoord_chartPoint x G.axis G.axis_unit,
      ← tangentProjection_coe G.axis G.axis_unit,tangentProjection_chartPoint]
  have hC : 0 < (graphParameterFactor M : ℝ) :=
    zero_lt_one.trans_le (one_le_graphParameterFactor M)
  have hw : HasFDerivWithinAt (fun v => inner ℝ n (φ v))
      (0 : tangentSubspace G.axis →L[ℝ] ℝ) V 0 := by
    apply MixedJoin.hasFDerivWithinAt_zero_of_lipschitz_pullback
      (φ := φ) (x := x) (C := (graphParameterFactor M : ℝ)) h0
      hφ.continuous.continuousWithinAt hφ0 hmaps (fun _ _ => rfl) hstat hC
    intro v _
    simpa only [hφ0] using hφ.norm_sub_le v 0
  have hsta := hw.hasFDerivAt (hV.mem_nhds h0)
  have htrans := MixedJoin.graph_transverse_of_stationary_normal x G.axis n
    (fun u : tangentSubspace G.axis => G.height u) 0 hn hsta
  exact ⟨htrans,MixedJoin.graph_height_hasFDerivAt_of_stationary_normal x G.axis n
    (fun u : tangentSubspace G.axis => G.height u) 0 htrans hsta⟩

/-- The common defining function is continuous on the chart ball and has
a derivative at its center. The ray to the opposite vertex in this incident
cell forces the multiple of its actual outward normal to be positive. -/
theorem positive_multiple (P : BoundaryPresentation Ω q) (N : ClosedOriginalPieceNormals P)
    (i : Fin P.count) (x : E d)
    (hxi : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (hstat : HasFDerivWithinAt (fun y => inner ℝ (N.normal i x) y)
      (0 : E d →L[ℝ] ℝ) (frontier (Ω : Set (E d))) x)
    (G : BoundaryGraph (Ω : Set (E d)) x) {M : ℝ≥0} (hG : LipschitzWith M G.height) :
    ∃ a : ℝ, 0 < a ∧
      gradient (MixedJoin.projectedDefiningFunction x G.axis G.axis_unit
        (fun u : tangentSubspace G.axis => G.height u)) x = a • N.normal i x := by
  obtain ⟨htrans,hh⟩ := graph_derivative (N.unit i x hxi) hstat G hG
  let a : ℝ := (inner ℝ (N.normal i x) G.axis)⁻¹
  let f : E d → ℝ := MixedJoin.projectedDefiningFunction x G.axis G.axis_unit
    (fun u : tangentSubspace G.axis => G.height u)
  have hdf : HasFDerivAt f (a • innerSL ℝ (N.normal i x)) x :=
    MixedJoin.projectedDefiningFunction_hasFDerivAt x G.axis (N.normal i x)
      G.axis_unit (fun u : tangentSubspace G.axis => G.height u) htrans hh
  have hcont : Continuous f := by
    have hp : Continuous (fun y => tangentProjection G.axis G.axis_unit (y-x)) :=
      (tangentProjection G.axis G.axis_unit).continuous.comp (continuous_id.sub continuous_const)
    have hl : Continuous (fun y => inner ℝ G.axis (y-x)) :=
      (innerSL ℝ G.axis).continuous.comp (continuous_id.sub continuous_const)
    exact hl.sub (hG.continuous.comp (continuous_subtype_val.comp hp))
  have hfzero : f x = 0 := by
    simp [f,MixedJoin.projectedDefiningFunction,G.height_zero]
  have hside : ∀ y ∈ ball x G.radius, y ∈ (Ω : Set (E d)) ↔ f y < 0 := by
    intro y hy
    change y ∈ (Ω : Set (E d)) ↔ inner ℝ G.axis (y-x) -
      G.height (tangentProjection G.axis G.axis_unit (y-x) : E d) < 0
    rw [G.mem_iff y hy,tangentProjection_coe]
    exact sub_neg.symm
  have ha : 0 < a := Matched.piece_normal_factor_pos_of_actual_side P N i x hxi
    (ball x G.radius) isOpen_ball (mem_ball_self G.radius_pos) f a (inv_ne_zero htrans)
    hdf hcont.continuousOn hfzero hside
  exact ⟨a,ha,MixedJoin.projectedDefiningFunction_gradient x G.axis (N.normal i x)
    G.axis_unit (fun u : tangentSubspace G.axis => G.height u) htrans hh⟩

/-- Two incident pieces with stationary normal scalars on the actual
frontier have the same oriented unit normal, including at artificial joins. -/
theorem agree_at (P : BoundaryPresentation Ω q) (N : ClosedOriginalPieceNormals P)
    (i j : Fin P.count) (x : E d)
    (hxi : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (hxj : x ∈ P.realization.mesh.physicalFace (P.cell j) (P.face j))
    (hi : HasFDerivWithinAt (fun y => inner ℝ (N.normal i x) y)
      (0 : E d →L[ℝ] ℝ) (frontier (Ω : Set (E d))) x)
    (hj : HasFDerivWithinAt (fun y => inner ℝ (N.normal j x) y)
      (0 : E d →L[ℝ] ℝ) (frontier (Ω : Set (E d))) x) :
    N.normal i x = N.normal j x := by
  have hx : x ∈ frontier (Ω : Set (E d)) := by
    rw [← P.cover]
    exact mem_iUnion.mpr ⟨i,hxi⟩
  obtain ⟨G,M,hG⟩ := PieceNormal.exists_global_lipschitz_boundaryGraph P.oneSided hx
  obtain ⟨a,ha,hga⟩ := positive_multiple P N i x hxi hi G hG
  obtain ⟨b,hb,hgb⟩ := positive_multiple P N j x hxj hj G hG
  have he := hga.symm.trans hgb
  have hab : a = b := by
    have h := congrArg norm he
    rwa [norm_smul,norm_smul,N.unit i x hxi,N.unit j x hxj,
      mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb] at h
  subst b
  simpa only [inv_smul_smul₀ ha.ne'] using congrArg (fun z => a⁻¹ • z) he

end RitzPk.StationaryNormal
