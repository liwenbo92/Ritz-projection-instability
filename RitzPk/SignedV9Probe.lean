import RitzPk.TangentV9Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar RitzMain.Geometry.SmoothCut
open RitzPk.Completion.Geometry PersistentReference PersistentFrozen PersistentFixed
open Inputs SeedGrid FaithfulLift NodalImage Set Filter MeasureTheory Metric
open scoped Classical Topology NNReal Distributions
variable {n q k r : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ} {seams U : Set (E (n+1))}
  {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k}
  {Y : Row I seams q k hd C G H ell Λ ν r}

theorem injective_level (D : Row I seams q k hd C G H ell Λ ν r) : Function.Injective D.level := by
  obtain ⟨t,ht⟩ := D.address_eq
  intro i j he
  rw [ht i,ht j] at he
  have eq : (retainedRow (fun _ => 0) r t,i) =
      (retainedRow (fun _ => 0) r t,j) := siblingLevel_pair_injective he
  exact congrArg Prod.snd eq

set_option maxHeartbeats 2500000 in
def packets (h : LocalRow Y U) (hc : C.support = I.support) (hd3 : 3 ≤ n+1) :
    DisjointPhysicalFamily B k where
  locality := Ω
  localityBounded := R.mesh.bounded
  localityInside := Y.motion.ambientContains
  stage := Y.family.stage
  inner := Y.family.inner
  source j := affineExtendTest (Y.probe j).inside (Y.probe j).profile
  dual j := (Y.probe j).reaction⁻¹ • (Y.probe j).dual
  host j := Centered.hostAt Y.chart (Y.level j)
  disjoint := fun i j hij => Centered.hostAt_disjoint Y.chart Y.chart (Y.high i) (Y.high j)
    ((injective_level Y).ne hij)
  hostCompact j := I.support_compact.image (by unfold physicalSectionScale; fun_prop)
  hostInside j := (Centered.hostAt_subset Y.chart (Y.high j)).trans
    (hc.symm.subset.trans (Y.family.supportInside j))
  common := C.support
  commonCompact := C.compact
  commonInside := C.inside
  commonLocal := Y.motion.supportOriginal
  hostCommon j := (Centered.hostAt_subset Y.chart (Y.high j)).trans hc.symm.subset
  sourceSupport := by
    intro j
    have e : (affineExtendTest (Y.probe j).inside (Y.probe j).profile : E (n+1) → ℝ) =
        Y.family.source j := funext fun x => (h.2.2 j x).symm
    rw [e]
    exact (h.2.1 j).trans (Y.contained j)
  sourceGradient := by
    intro j
    rw [affineExtendTest_H01]
    filter_upwards [(Y.probe j).source_supported.gradientZero] with x hx
    exact fun hn => hx fun hu => hn (Y.contained j hu)
  dualGradient := by
    intro j
    simp only [Submodule.coe_smul_of_tower,map_smul]
    filter_upwards [(Y.probe j).dual_gradient,Lp.coeFn_smul (Y.probe j).reaction⁻¹
      (H01_gradient B ((Y.probe j).dual : H01 B))] with x hx hs
    intro hn
    rw [hs]
    simp only [Pi.smul_apply,hx (fun hu => hn (Y.contained j hu)),smul_zero]
  sourceRange j := (Y.probe j).bounds
  sourcePeak j := (Y.probe j).peak
  accumulation := Centered.centerLimit Y.chart
  accumulationInside := Y.motion.ambientContains (Centered.limit_inside Y.chart)
  sourceAtAccumulation := by
    intro j
    change (Y.probe j).profile _ = 0
    rw [← h.2.2]
    by_contra hn
    exact Centered.limit_misses Y.chart Y.chart (Y.high j)
      (Y.contained j (h.2.1 j (subset_tsupport _ hn)))
  locallyFiniteOff := by
    intro x hx
    obtain ⟨V,hV,hxV,hf⟩ := h.sites.2.2 x hx
    refine ⟨V,hV,hxV,hf.subset ?_⟩
    rintro j ⟨y,hy,hn⟩
    exact ⟨y,hy,subset_tsupport _ (by change Y.family.source j y ≠ 0; rw [h.2.2]; exact hn)⟩
  c := C.signal/C.growth
  γ := C.growth
  reaction := 1
  CE := 2 * (C.sourceEnergy + ‖H01_gradient (Y.V 0) (H01_test _ (Y.probe 0).profile)‖)
  c_pos := div_pos C.signal_pos (zero_lt_one.trans C.growth_gt_one)
  γ_gt_one := C.growth_gt_one
  reaction_pos := one_pos
  CE_nonneg := by have := C.sourceEnergy_nonneg; positivity
  energy := by
    intro j
    rw [affineExtendTest_gradient, pow_succ]
    cases j with
    | zero => simp only [pow_zero]; linarith [C.sourceEnergy_nonneg]
    | succ j =>
      apply ((Y.probe _).energy hd3 (by omega)).trans
      nlinarith [mul_nonneg (norm_nonneg (H01_gradient (Y.V 0) (H01_test _ (Y.probe 0).profile)))
        (by positivity : 0 ≤ (1/2 : ℝ)^(j+1))]
  signal := by
    intro j
    have hγ := zero_lt_one.trans C.growth_gt_one
    have hp := (Y.probe j).reaction_pos
    have ht := (Y.probe j).signal
    unfold H01_dirichlet at ht
    rw [affineExtendTest_H01,Submodule.coe_smul_of_tower,H01_dirichlet,map_smul,
      real_inner_smul_right,ht,pow_succ]
    apply le_trans _ (le_abs_self _)
    exact le_of_eq (by field_simp)
  fullReaction := by
    intro j v
    have hp := (Y.probe j).reaction_pos
    have ht := (Y.probe j).allProbe v
    unfold H01_dirichlet at ht
    rw [Submodule.coe_smul_of_tower,H01_dirichlet,map_smul,real_inner_smul_right,
      abs_mul,abs_of_pos (inv_pos.mpr hp),one_mul,inv_mul_le_iff₀ hp]
    exact ht

end RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
end
