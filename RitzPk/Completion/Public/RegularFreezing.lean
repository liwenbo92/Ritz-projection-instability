import RitzPk.Completion.Public.RegularTransportPieces
import RitzPk.Completion.Public.RegularVolumeModulus
import RitzPk.Completion.Public.IntrinsicFixed
import RitzPk.Completion.Geometry.SuppliedFamilyPreparation

/-! Extract a fixed preparation from a single sufficiently late stage. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal Classical
variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} {G : RegularGeometryConstants}

namespace RegularTransportExtras

theorem mesh_tends_zero (X : RegularTransportExtras R m k hd C ell Λ ν F) :
    Tendsto (fun J => (X.mesh J).maxDiameter) atTop (𝓝 0) := by
  apply F.maximumTendsToZero.congr'
  filter_upwards [] with J
  change (F.stage J).maximum = _
  rw [X.stage J]
  rfl

theorem eventual_affine_host (X : RegularTransportExtras R m k hd C ell Λ ν F)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∀ᶠ J in atTop, ∃ i, (X.mesh J).WholeMapAffine i := by
  obtain ⟨x,hx⟩ := hne
  filter_upwards [X.layer.eventuallyAffine {x} isCompact_singleton
    (singleton_subset_iff.mpr hx)] with J hJ
  have h := subset_closure hx
  rw [(X.mesh J).cover] at h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact ⟨i,hJ i (Set.nonempty_iff_ne_empty.mp ⟨x,hi,rfl⟩)⟩

end RegularTransportExtras

namespace DirectRegularFullExtras
variable (X : DirectRegularFullExtras R m k hd C ell Λ ν F G)

def atStage (J : ℕ) : RegularRealization Ω m where
  mesh := X.mesh J
  faceToFace := (X.compatible J).1
  compatible := (X.compatible J).2.1
  boundaryFitted := (X.compatible J).2.2
  chartBound i := G.metric*diam ((X.mesh J).T i).cell+G.metric/diam ((X.mesh J).T i).cell
  chartBiLipschitz := Geometry.SuppliedFamily.closedCell_of_normalized
    (by omega : 0 < d) _ (X.normalized.metric J)
  regularCell := X.regular J

theorem small_stage (hne : (Ω : Set (E d)).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ J, (∃ i, (X.mesh J).WholeMapAffine i) ∧
      (∀ x ∈ (Ω : Set (E d)), dist ((X.initial J).forward x) x < ε) ∧
      ∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist ((X.initial J).forward x-x) ((X.initial J).forward y-y) ≤ ε*dist x y := by
  let s (J : ℕ) := X.rateConstant * (X.mesh J).maxDiameter
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [mul_zero] using X.toRegularTransportExtras.mesh_tends_zero.const_mul X.rateConstant
  have hp : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hs,Eventually.of_forall (fun J => mul_pos X.rateConstant_pos
      (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (X.mesh J)).2)⟩
  have hmod : Tendsto (fun J => X.modulus (s J)) atTop (𝓝 0) := X.modulus_tends_zero.comp hp
  have hv := (hs.mul hmod).eventually (gt_mem_nhds (show (0:ℝ)*0 < ε by simpa using hε))
  have hl := (hmod.const_mul X.rateConstant).eventually
    (gt_mem_nhds (show X.rateConstant*0 < ε by simpa using hε))
  obtain ⟨J,hJ,hA,hv',hl'⟩ := ((eventually_ge_atTop 1).and
    ((X.toRegularTransportExtras.eventual_affine_host hne).and (hv.and hl))).exists
  exact ⟨J,hA,fun x hx => (X.valueRate J hJ x hx).trans_lt hv',fun x hx y hy =>
    (X.lipschitzRate J hJ x hx y hy).trans (mul_le_mul_of_nonneg_right (le_of_lt hl') dist_nonneg)⟩

end DirectRegularFullExtras

structure FrozenStage (R : FixedRealization Ω) (m : ℕ) where
  base : RegularRealization Ω m
  core : AffineRealizationReservoir base.toFixedRealization
  step : FullSpaceTransport R.mesh base.mesh 1
  subdivision : TransportedMeshRefinement R.mesh base.mesh step.forward
  L : ℝ≥0
  lip : LipschitzWith L step.forward
  invLip : LipschitzWith L step.inverse
  image : step.forward '' (Ω : Set (E d)) = (Ω : Set (E d))
  boundary : ∀ x ∈ frontier (Ω : Set (E d)), step.forward x = x
  outside : ∀ x ∉ (Ω : Set (E d)), step.forward x = x

namespace FrozenStage

theorem of_direct {U : StrongFamily Ω 1 hd .nonnegative C ell Λ ν}
    (X : DirectRegularFullExtras R m 1 hd C ell Λ ν U G)
    (hne : (Ω : Set (E d)).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FrozenStage R m,
      (∀ x ∈ (Ω : Set (E d)), dist (B.step.forward x) x < ε) ∧
      ∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist (B.step.forward x-x) (B.step.forward y-y) ≤ ε*dist x y := by
  obtain ⟨J,⟨i,hi⟩,hv,hl⟩ := X.small_stage hne hε
  obtain ⟨K⟩ := reservoir_of_whole_cell (X.atStage J).toFixedRealization i hi
  obtain ⟨S⟩ := X.geometry.initialSubdivision J
  obtain ⟨L,hL,hI⟩ := X.geometry.initialBiLipschitz J
  exact ⟨⟨X.atStage J,K,X.initial J,S,L,hL,hI,X.geometry.initialDomain J,
    X.geometry.initialBoundary J,X.geometry.initialOutside J⟩,hv,hl⟩

def preparation (B : FrozenStage R m) (hm : 1 ≤ m) (a : ℕ → ℝ) (ha : ∀ r, 0 < a r) :
    FixedPreparation R m where
  prepared := B.base
  homeomorphism := RegularTransfer.ambient B.step B.lip B.invLip
  domainImage := B.image
  boundaryFixed := B.boundary
  transport := RegularTransfer.changeDegree B.step B.subdivision B.lip
  forward_eq _ := rfl
  inverse_eq _ := rfl
  piecewiseC1 := B.subdivision.pieces (R := R) B.step.inverse_forward B.invLip B.base.regularCell hm
  reservoir := B.core.reservoir
  reservoirCompact := B.core.compact
  reservoirInterior := B.core.interior_nonempty
  reservoirInside := B.core.inside
  affineCore := B.core
  reservoir_eq := rfl
  modulus_nonneg := volumeVariation_nonnegative _
  modulus_tends_zero := (volumeVariation_tends_zero _ hm B.base.regularCell).mono_left
    nhdsWithin_le_nhds
  rateConstant := a
  rateConstant_pos := ha

end FrozenStage
end RitzPk.Completion.Public
