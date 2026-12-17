import RitzPk.Completion.Geometry.HeightBestSelection
import RitzPk.Completion.Public.LipschitzR65Column
import RitzPk.Completion.Public.AnnularHeights

/-!
# One set of sheet constants for the body and all later layers

The previous annular height is evaluated on the finer facet by nesting
the actual surface trace space. No new interpolation at a seam is used.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry FixedFlowHeight Set Filter
open scoped NNReal Classical Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

/-- The body ends at time 1-H. There are 2^m-1 intervals of length H. -/
def bodySheet (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m i : ℕ) (x : E d) : ℝ :=
  dyadicTime m i / (1-heightScale m) * P.annularHeight Q m x

theorem bodySheet_zero (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) :
    bodySheet P Q m 0 = fun _ => 0 := by
  funext x
  simp [bodySheet,dyadicTime]

private theorem half_scale (hm : 0 < m) : heightScale m ≤ 1/2 := by
  cases m with
  | zero => exact (lt_irrefl 0 hm).elim
  | succ l =>
    rw [heightScale_succ]
    have hp : heightScale l ≤ 1 :=
      pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    exact div_le_div_of_nonneg_right hp (by norm_num)

theorem bodySheet_last (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hm : 0 < m) {i : ℕ} (hi : i+1 = 2^m) : bodySheet P Q m i = P.annularHeight Q m := by
  have h : dyadicTime m i = 1-heightScale m := by
    rw [eq_sub_iff_add_eq,← dyadicTime_step,hi,dyadicTime_end]
  have ht : 0 < 1-heightScale m := by linarith only [half_scale hm]
  funext x
  rw [bodySheet,h,div_self ht.ne',one_mul]

/-- The two affine pullbacks are always on the same level-m facet. -/
structure SheetBounds (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (L : ℝ≥0) (K : ℝ) (u v : E d → ℝ) : Prop where
  lowLip : LipschitzOnWith L u (frontier (P.proxy : Set (E d)))
  highLip : LipschitzOnWith L v (frontier (P.proxy : Set (E d)))
  gap : ∀ X ∈ frontier (P.proxy : Set (E d)), heightScale m / K ≤ v X - u X ∧
    v X - u X ≤ K * heightScale m
  lowAffine : ∀ F : SurfaceFacet (P := P) Q m, ∃ l : E d →ᵃ[ℝ] ℝ,
    ∀ z ∈ (Q.mesh m).referenceFace F.i F.s, u (((Q.mesh m).T F.i).forward z) = l z
  highAffine : ∀ F : SurfaceFacet (P := P) Q m, ∃ l : E d →ᵃ[ℝ] ℝ,
    ∀ z ∈ (Q.mesh m).referenceFace F.i F.s, v (((Q.mesh m).T F.i).forward z) = l z

theorem annular_affine (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) : BoundaryP1On (Q.mesh m) (P.annularHeight Q m) := by
  obtain ⟨hc,ha⟩ := Q.affine m P.height
  constructor
  · change ContinuousOn (fun x => Q.nodal m P.height x - (3*P.heightCost Q+2)*heightScale m)
      (frontier (P.proxy : Set (E d)))
    exact hc.sub continuousOn_const
  intro i s hs hf
  obtain ⟨l,hl⟩ := ha i s hs hf
  refine ⟨l - AffineMap.const ℝ (E d) ((3*P.heightCost Q+2)*heightScale m),?_⟩
  intro z hz
  rw [annularHeight,hl z hz] <;> rfl

theorem annular_affine_next (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) : BoundaryP1On (Q.mesh (m+1)) (P.annularHeight Q m) :=
  Q.nested m _ (annular_affine P Q m)

theorem bodySheet_affine (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m i : ℕ) (F : SurfaceFacet (P := P) Q m) : ∃ l : E d →ᵃ[ℝ] ℝ,
    ∀ z ∈ (Q.mesh m).referenceFace F.i F.s,
      bodySheet P Q m i (((Q.mesh m).T F.i).forward z) = l z := by
  obtain ⟨l,hl⟩ := (annular_affine P Q m).2 F.i F.s F.card F.side
  refine ⟨(dyadicTime m i / (1-heightScale m)) • l,?_⟩
  intro z hz
  rw [bodySheet,hl z hz] <;> rfl

private theorem body_lip {L : ℝ≥0}
    (hl : LipschitzOnWith L (P.annularHeight Q m) (frontier (P.proxy : Set (E d))))
    (hm : 0 < m) (i : ℕ) (hi : i < 2^m) :
    LipschitzOnWith L (bodySheet P Q m i) (frontier (P.proxy : Set (E d))) := by
  have ht : 0 < 1-heightScale m := by linarith only [half_scale hm]
  have hb : dyadicTime m i ≤ 1-heightScale m := by
    rw [le_sub_iff_add_le,← dyadicTime_step,← dyadicTime_end m]
    exact (dyadicTime_strict m).monotone hi
  have hn : 0 ≤ dyadicTime m i := mul_nonneg (Nat.cast_nonneg _) (heightScale_pos m).le
  have hu : dyadicTime m i / (1-heightScale m) ≤ 1 := (div_le_one ht).mpr hb
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  apply le_trans _ (hl.dist_le_mul _ hx _ hy)
  rw [Real.dist_eq,Real.dist_eq,bodySheet,bodySheet,← mul_sub,abs_mul,
    abs_of_nonneg (div_nonneg hn ht.le)]
  exact mul_le_of_le_one_left (abs_nonneg _) hu

private theorem body_gap {K : ℝ} (hlo : 1/(P.lower/2) ≤ K) (hup : 2*P.upper ≤ K)
    (hK : 0 < K) (hm : 0 < m) (i : ℕ) {x : E d}
    (hb : P.lower/2 ≤ P.annularHeight Q m x) (ht : P.annularHeight Q m x ≤ P.upper) :
    heightScale m / K ≤ bodySheet P Q m (i+1) x - bodySheet P Q m i x ∧
    bodySheet P Q m (i+1) x - bodySheet P Q m i x ≤ K * heightScale m := by
  have hH := heightScale_pos m
  have hr : 0 < 1-heightScale m := by linarith only [half_scale hm]
  have he : bodySheet P Q m (i+1) x - bodySheet P Q m i x =
      heightScale m * (P.annularHeight Q m x / (1-heightScale m)) := by
    rw [bodySheet,bodySheet,dyadicTime_step]
    ring
  have h₁ : 1/K ≤ P.lower/2 := by
    rw [div_le_iff₀ hK,mul_comm]
    exact (div_le_iff₀ (half_pos P.lower_pos)).mp hlo
  have h₂ := (half_pos P.lower_pos).le.trans hb
  rw [he,mul_comm K,show heightScale m / K = heightScale m * (1/K) by ring]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hH.le
    apply (h₁.trans hb).trans
    rw [le_div_iff₀ hr]
    exact mul_le_of_le_one_right h₂ (sub_le_self _ hH.le)
  · apply mul_le_mul_of_nonneg_left _ hH.le
    rw [div_le_iff₀ hr]
    have h := mul_le_mul_of_nonneg_left (half_scale hm) hK.le
    linarith only [h,ht,hup]

set_option maxHeartbeats 800000 in
theorem sheet_bounds (hd : 2 ≤ d) (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) :
    ∃ (L : ℝ≥0) (K : ℝ), 0 < K ∧ ∀ᶠ m in atTop,
      SheetBounds P Q (m+1) L K (P.annularHeight Q m) (P.annularHeight Q (m+1)) ∧
      ∀ i : ℕ, i+1 < 2^m →
        SheetBounds P Q m L K (bodySheet P Q m i) (bodySheet P Q m (i+1)) := by
  obtain ⟨L,hL⟩ := P.annular_uniform_lip Q hd
  let K := max (max 1 (2*(3*P.heightCost Q+1))) (max (1/(P.lower/2)) (2*P.upper))
  have hk₁ : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hk₂ : 2*(3*P.heightCost Q+1) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hk₃ : 1/(P.lower/2) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk₄ : 2*P.upper ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK := zero_lt_one.trans_le hk₁
  refine ⟨L,K,hK,?_⟩
  have ht : Tendsto (fun m => (4*P.heightCost Q+2)*heightScale m) atTop (𝓝 0) := by
    simpa only [mul_zero] using heightScale_tendsto_zero.const_mul (4*P.heightCost Q+2)
  filter_upwards [eventually_gt_atTop (0 : ℕ),P.annular_range Q hd,
    ht.eventually (Iio_mem_nhds (half_pos P.lower_pos))] with m hm hr hnear
  constructor
  · refine ⟨hL m,hL (m+1),?_,?_,?_⟩
    · intro x hx
      obtain ⟨ha,hb⟩ := P.annular_increment Q hd m hx
      have hh := heightScale_pos m
      constructor
      · rw [heightScale_succ,div_le_iff₀ hK]
        apply le_trans _ (mul_le_mul_of_nonneg_right ha hK.le)
        linarith only [hh,mul_le_mul_of_nonneg_left hk₁ hh.le]
      · rw [heightScale_succ]
        linarith only [hb,mul_le_mul_of_nonneg_right hk₂ hh.le]
    · exact fun F => (annular_affine_next P Q m).2 F.i F.s F.card F.side
    · exact fun F => (annular_affine P Q (m+1)).2 F.i F.s F.card F.side
  · intro i hi
    refine ⟨body_lip (hL m) hm i (by omega),body_lip (hL m) hm (i+1) hi,?_,
      bodySheet_affine P Q m i,bodySheet_affine P Q m (i+1)⟩
    intro x hx
    have he : (4*P.heightCost Q+2)*heightScale m < P.lower/2 := hnear
    have hb : P.lower/2 ≤ P.annularHeight Q m x := by
      linarith only [he,(P.annular_gap Q hd m hx).2,(P.heightRange x hx).1]
    exact body_gap hk₃ hk₄ hK hm i hb ((hr x hx).2.le.trans (P.heightRange x hx).2)

end RitzPk.Completion.Public.Annular
