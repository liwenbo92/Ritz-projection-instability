import RitzPk.Completion.Public.LipschitzR65Prepared
import RitzPk.Completion.Geometry.PlateauExterior

/-!
# Uniform raw frames after a change of vertical coordinates

Use one shape estimate on the ordered bases of the original mesh.
The reference coordinates of the body are already at resolution 2^m,
and the first strip is at the product resolution 2^m * 2^l.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Metric Filter
open RitzPk.Completion.Geometry PersistentReference
open scoped Classical Topology NNReal

variable {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {D : ℝ}

private def SizeAt (r B κ h : ℝ) (S : Set (E (n+1))) : Prop :=
  r*h ≤ diam S ∧ diam S ≤ B*h ∧ 0 < physicalInradius S ∧
    diam S / physicalInradius S ≤ κ

set_option maxHeartbeats 1000000 in
private theorem raw_sizes (X : OrderedBase P Q D) :
    ∃ r B κ : ℝ, 0 < r ∧ 0 < B ∧ 0 < κ ∧
      ∀ (m : ℕ) (i : Fin (X.raw m).mesh.n),
        SizeAt r B κ (heightScale m) (((X.raw m).mesh.T i).refCell) ∧
        ∀ (l : ℕ) (q : OrderedGridCellLabel (n+1) (2^l) (pow_pos (by norm_num) l)),
          SizeAt r B κ (heightScale (m+l)) (affineBasisHull
            (Grid.bases (X.raw m).mesh (X.order m) i (2^l) (pow_pos (by norm_num) l) q)) := by
  obtain ⟨r,B,κ,hr,hB,hκ,hg⟩ :=
    exists_macroGridCell_shape_bounds (orderedReferenceBasis X.R.mesh X.O)
  refine ⟨r,B,κ,hr,hB,hκ,?_⟩
  intro m i
  have hm : 0 < 2^m := by positivity
  let s := (Grid.enumeration X.R.mesh X.O (2^m) hm).symm i
  let t := Grid.chainLabel X.R.mesh X.O (2^m) hm s
  let b := orderedReferenceBasis X.R.mesh X.O s.1
  have he : orderedReferenceBasis (X.raw m).mesh (X.order m) i =
      macroGridBases b (2^m) hm t := by
    change orderedReferenceBasis (Grid.rawMesh X.R X.O (2^m) hm)
      (Grid.inheritedOrder X.R X.O (2^m) hm) i =
        Grid.bases X.R.mesh X.O s.1 (2^m) hm t
    simpa only [s,t,Equiv.apply_symm_apply] using
      Grid.inherited_orderedReferenceBasis X.R X.O (2^m) hm s
  have hdy (j N : ℕ) (hN : 0 < N) (u : OrderedGridCellLabel (n+1) N hN)
      (hj : N = 2^j) :
      SizeAt r B κ (heightScale j) (affineBasisHull (macroGridBases b N hN u)) := by
    have h : heightScale j = (N : ℝ)⁻¹ := by
      simp only [hj,heightScale,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
    rw [h]
    exact (hg s.1 N hN u.val.1 u.val.2).2.2
  constructor
  · rw [← orderedReferenceBasis_hull (X.raw m).mesh (X.order m) i,he]
    exact hdy m _ _ t rfl
  intro l q
  obtain ⟨u,hu⟩ := Plateau.macro_product b t q
  rw [Grid.bases,he,hu]
  exact hdy (m+l) _ _ u (pow_add _ _ _).symm

private theorem scaled_chart (R : FixedRealization Ω) (i : Fin R.mesh.n)
    {A : ℝ} (hle : R.chartBound i ≤ A) :
    Scaled (R.mesh.T i).forward (R.mesh.T i).refCell 1 A := by
  obtain ⟨ha,h⟩ := R.chartBiLipschitz i
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := h x hx y hy
  rw [one_mul,mul_one]
  have hi := (div_le_iff₀ ha).mp h₁
  rw [mul_comm _ (R.chartBound i)] at hi
  exact ⟨hi.trans (mul_le_mul_of_nonneg_right hle dist_nonneg),
    h₂.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩

set_option maxHeartbeats 2400000 in
theorem Prepared.frames (hd : 2 ≤ n+1) (hD : 0 < D) (W : Prepared P Q D) :
    HasRawFrames Ω := by
  let X := W.X
  let L := FixedChart.commonChartBound X.R
  have hL : 0 < L := FixedChart.commonChartBound_pos X.R
  have hcost := Reparam.cost_pos P W.K
  obtain ⟨r,B,κ,hr,hB,hκ,hsize⟩ := raw_sizes X
  obtain ⟨C,hC,hcore⟩ := core_model P (Nat.succ_pos n) hD hr hB hκ hL
  obtain ⟨J,_,hsl⟩ := raw_slope_models P Q hr hB hκ (mul_pos hcost hL)
  refine ⟨P,Q,max C J,hC.trans_le (le_max_left _ _),?_⟩
  intro N
  obtain ⟨m,hmN,ht,hm,h,H,F⟩ :=
    ((eventually_ge_atTop N).and ((fine_tail hd P Q 1 zero_lt_one).and W.producer)).exists
  let Y := X.cutting m hm
  let R := H.realization Y.R
  let O := H.order Y.R Y.O
  refine ⟨m,hmN,⟨⟨R,O,?_⟩⟩⟩
  intro p
  let T := R.mesh.T p
  have hs : Scaled T.forward T.refCell 1 (Reparam.cost P W.K * L) := by
    apply scaled_chart R p
    exact mul_le_mul_of_nonneg_left
      (FixedChart.chartBound_le_common X.R ((X.raw m).parent p)) hcost.le
  obtain ⟨⟨ha,hb,hρ,hk⟩,hchild⟩ := hsize m p
  have hm' := heightScale_pos m
  rcases F.classify p with ⟨S,hc,⟨i,rfl⟩,hsub,he⟩ | ⟨hslab,hbody⟩ | ⟨j,hj,hstrip⟩
  · have hs' := scaled_chart X.R i (FixedChart.chartBound_le_common X.R i)
    refine Or.inl ⟨?_,(hcore hm' _ hc hs' R.mesh p hsub he ha hb hρ hk).weaken
      (le_max_left _ _) hm'.le⟩
    intro x hx
    have hp := (X.R.mesh.T i).mapsForward (hsub (T.mapsInverse hx))
    have he' : T.forward (T.inverse x) = (X.R.mesh.T i).forward (T.inverse x) :=
      he (T.mapsInverse hx)
    rw [← he',T.rightInverse hx] at hp
    change x ∈ closure (domain P Q m 0)
    exact subset_closure (ht.inner 0 (hc.inside hp))
  · exact Or.inl ⟨hslab,(hsl _ hm' R.mesh p ha hb hρ hk hs (Or.inr hbody)).weaken
      (le_max_right _ _) hm'.le⟩
  refine Or.inr ⟨j,hj,?_⟩
  intro l q hq M i href hf
  have hdia : SizeAt r B κ (heightScale (m+l)) (M.T i).refCell := by
    rw [href]
    exact hchild l q
  have hsub : (M.T i).refCell ⊆ (R.mesh.T p).refCell := by
    rw [href,← orderedReferenceBasis_hull R.mesh O p]
    exact macroGridCellBasis_carrier_subset_macro (orderedReferenceBasis R.mesh O p)
      (2^l) (pow_pos (by norm_num) l) q.val.1 q.val.2 q.property
  have hs' : Scaled (M.T i).forward (M.T i).refCell 1 (Reparam.cost P W.K * L) := by
    rw [hf]
    exact fun x hx y hy => hs x (hsub hx) y (hsub hy)
  have hkind : BodySloped P Q (M.T i).forward (M.T i).refCell := by
    rw [hf,href]
    exact hstrip l q hq
  obtain ⟨ha',hb',hρ',hk'⟩ := hdia
  have hh := heightScale_pos (m+l)
  exact (hsl _ hh M i ha' hb' hρ' hk' hs' (Or.inr hkind)).weaken
    (le_max_right _ _) hh.le

end RitzPk.Completion.Public.Annular
