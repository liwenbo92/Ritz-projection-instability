import RitzPk.Completion.Public.RegularMovingCharts
import RitzPk.Completion.Public.RegularMovingFamily

/-! The H10 source lies in the moved sibling, which varies with the stage.
Fix one compact thickening before selecting the clock. Use the actual
post-insertion maximum in both occurrences of the old volume modulus. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d k m j p : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
  {I : Grid.InitialReservoir R} {B : SiblingBank I k} {A : BirthBudget I B}

variable {P : ClosedFaces Ω m}

structure Buffer (I : Grid.InitialReservoir R) where
  width : ℝ
  pos : 0 < width
  compact : IsCompact (cthickening width I.support)
  inside : cthickening width I.support ⊆ (Ω : Set (E d))

theorem buffer_exists (I : Grid.InitialReservoir R) : Nonempty (Buffer I) := by
  obtain ⟨a,ha,h⟩ := I.support_compact.exists_cthickening_subset_open Ω.isOpen I.support_inside
  obtain ⟨b,hb,hb'⟩ := I.support_compact.exists_isCompact_cthickening
  exact ⟨⟨min a b,lt_min ha hb,hb'.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right a b) I.support),
    (cthickening_mono (min_le_left a b) I.support).trans h⟩⟩

namespace Bounds
variable (D : Bounds A)
def floor := D.l / bound R
def upper := bound R * D.u
def fraction := D.floor / D.upper

theorem floor_pos : 0 < D.floor := div_pos D.hl (bound_pos R)
theorem upper_pos : 0 < D.upper := mul_pos (bound_pos R) D.hu
theorem fraction_pos : 0 < D.fraction := div_pos D.floor_pos D.upper_pos

def costs (K : Buffer I) : RitzPk.Completion.PersistentFixed.Constants Ω where
  support := cthickening K.width I.support
  compact := K.compact
  inside := K.inside
  a := min D.floor 1
  b := D.upper
  rho := B.rho
  beta := B.normBase^2
  signal := B.signal
  gamma := B.gamma
  reaction := B.reaction
  shape := 2*(bound R)^2*D.κ
  energy := B.energy
  a_pos := lt_min D.floor_pos zero_lt_one
  a_le_one := min_le_right _ _
  b_pos := D.upper_pos
  rho_pos := B.rho_pos
  rho_lt_one := B.rho_lt_one
  beta_nonneg := sq_nonneg _
  signal_pos := B.signal_pos
  gamma_gt_one := B.gamma_gt_one
  reaction_pos := B.reaction_pos
  shape_pos := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (bound_pos R))) D.hκ
  energy_nonneg := B.energy_pos.le

theorem fine_size (hd : 0 < d) (X : State A j p) (g : ℕ) :
    NodalImage.RefShape (X.fine g).mesh D.κ ∧
    (X.fine g).mesh.maxDiameter ≤ D.upper*dyadic (p+g) := by
  have h := D.control (X.children g) (X.invariant.grid g) (X.clean_children g)
  have hu := (raw_physical_bounds hd R (X.fine g) D.hκ.le
    (a := D.l*dyadic (p+g)*B.rho^j) (b := D.u*dyadic (p+g))
    (fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1⟩)).2.1
  refine ⟨fun i => (h i).2.2.1,hu.trans ?_⟩
  rw [upper,mul_assoc]
  exact mul_le_mul_of_nonneg_right (show FixedChart.commonChartBound R ≤ bound R by
    unfold bound
    linarith [FixedChart.commonChartBound_pos R]) (mul_pos D.hu (dyadic_pos _)).le

theorem measured {hd : 2 ≤ d} (K : Buffer I) (X : State A j p)
    (Y : Pair hd X.state.subdivision m) :
    let M := Y.V.mesh
    NodalImage.RefShape M D.κ ∧ M.ShapeBound (D.costs K).shape ∧
    (D.costs K).a * dyadic p * B.rho^j ≤ M.minDiameter ∧
    M.maxDiameter ≤ D.upper*dyadic p ∧
    ∀ i, ¬ M.WholeMapAffine i → D.fraction*M.maxDiameter ≤ diam (M.T i).cell := by
  let M := Y.V.mesh
  let V : FixedRealization Ω := { Y.V with
    chartBound := fun _ => bound R
    chartBiLipschitz := Y.metric }
  have h := D.control X.lineage X.invariant X.clean
  have hs : NodalImage.RefShape M D.κ := by
    intro i
    change 0 < physicalInradius (Y.V.mesh.T i).refCell ∧
      diam (Y.V.mesh.T i).refCell / physicalInradius (Y.V.mesh.T i).refCell ≤ D.κ
    rw [Y.ref]
    exact (h _).2.2.1
  have hsize (i : Fin M.n) :
      diam (X.state.subdivision.mesh.T (Y.index i)).refCell / bound R ≤ diam (M.T i).cell ∧
      diam (M.T i).cell ≤ bound R * diam (X.state.subdivision.mesh.T (Y.index i)).refCell := by
    have hh := FixedChart.image_diameter_bounds (Y.V.mesh.T i) (Y.metric i)
      (Set.Subset.refl _) (Host.chart_ref_compact _)
    rw [Host.chart_forward_image,Y.ref] at hh
    exact hh
  have hup : M.maxDiameter ≤ D.upper*dyadic p := by
    apply csSup_le M.diameterValues_nonempty
    rintro _ ⟨i,rfl⟩
    rw [upper,mul_assoc]
    exact (hsize i).2.trans (mul_le_mul_of_nonneg_left (h _).2.1 (bound_pos R).le)
  refine ⟨hs,?_,?_,hup,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := V.mesh.interiorsNonempty i
    have hn : (V.mesh.T i).refCell.Nonempty :=
      ⟨_,(V.mesh.T i).mapsInverse (interior_subset hx)⟩
    have hh := FixedChart.image_shape_bound (by omega : 0 < d) V i (Set.Subset.refl _)
      (Host.chart_ref_compact _) hn (hs i).1 (hs i).2
    rw [Host.chart_forward_image] at hh
    exact hh
  · apply le_csInf M.diameterValues_nonempty
    rintro _ ⟨i,rfl⟩
    calc
      _ ≤ D.floor*dyadic p*B.rho^j := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (dyadic_pos _).le)
        (pow_nonneg B.rho_pos.le _)
      _ = D.l*dyadic p*B.rho^j / bound R := by unfold floor; ring
      _ ≤ _ := (div_le_div_of_nonneg_right (h (Y.index i)).1 (bound_pos R).le).trans (hsize i).1
  · intro i hi
    apply size_fraction D.upper_pos D.floor_pos hup
    have hw := (h (Y.index i)).2.2.2 (Y.incidence i hi).2
    rw [floor,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hw (bound_pos R).le).trans (hsize i).1
end Bounds

def multiplier (P : ClosedFaces Ω m) (κ : ℝ) := 2*ProjectionAt.multiplier P κ

theorem multiplier_pos (P : ClosedFaces Ω m) {κ : ℝ} (hk : 0 < κ) :
    0 < multiplier P κ := mul_pos (by norm_num) (ProjectionAt.multiplier_pos P hk)

structure Rate (R : FixedRealization Ω) (Z : RegularChange Ω) (a H : ℝ) : Prop where
  value : ∀ x, ‖Z.displacement x‖ ≤ a*H*oldDerivativeModulus R (a*H)
  lip : ∀ x y, dist (Z.displacement x) (Z.displacement y) ≤
    a*oldDerivativeModulus R (a*H)*dist x y

theorem rate_after {S : RawSubdivision P.realization} {κ H : ℝ}
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1) (hk : 0 < κ)
    (Z : ProjectionAt P S (P.rate κ S.mesh.maxDiameter)) (hd : 2 ≤ d)
    (h : (Z.image hd).raw.maxDiameter / 2 ≤ H) :
    Rate P.realization Z.motion (multiplier P κ) H := by
  let a := ProjectionAt.multiplier P κ
  let t := (Z.image hd).raw.maxDiameter
  have ha : 0 < a := ProjectionAt.multiplier_pos P hk
  have ht : 0 < t := (FixedChart.diameters_pos (by omega : 0 < d) (Z.image hd).raw).2
  have harg : a*t ≤ multiplier P κ * H := by
    change a*t ≤ 2*a*H
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [show t/2 ≤ H from h]) ha.le
  have hnn := (mul_pos ha ht).le
  have hω := volumeVariation_monotone P.realization le_rfl reg (show a*t ∈ Ici 0 from hnn)
    (show multiplier P κ * H ∈ Ici 0 from hnn.trans harg) harg
  obtain ⟨hv,hl⟩ := ProjectionAt.compare_rate reg hk Z hd
  refine ⟨fun x => (hv x).trans (mul_le_mul harg hω (volumeVariation_nonnegative _ _)
    (hnn.trans harg)),?_⟩
  intro x y
  have hle : a ≤ multiplier P κ := by change a ≤ 2*a; linarith
  exact (hl x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hle hω (volumeVariation_nonnegative _ _) (multiplier_pos P hk).le) dist_nonneg)

end RitzPk.Completion.Public.RegularPhysical.Moving
