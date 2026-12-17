import RitzPk.Completion.Public.RegularSecondFamily
import RitzPk.Completion.Geometry.SuppliedChildAffineDerivatives
import RitzPk.Completion.Geometry.SuppliedFamilyPreparation

/-!
# Normalizing an entire hierarchy with bounded raw forward derivatives

Every derivative of order r gains r powers of the physical cell
diameter. The source and full physical trial space are unchanged.
The same stages retain the ambient motions and both C^m extensions.
The first inverse bound comes from the normalized metric estimate.
A separate consumer takes only the remaining higher inverse estimates.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev Set Metric
open RitzPk.Completion.Geometry
open PolynomialHistory.NodalImage
open scoped Classical NNReal

variable {d k m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν a b κ D B K L : ℝ}
  {R : FixedRealization Ω} {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
  {G : RegularGeometryConstants}

/-- The first-order component includes the metric, determinant and
inverse estimate. Both extensions below keep the given order m. -/
structure ForwardMaps (mesh : ℕ → MappedMesh Ω) (m : ℕ)
    (G : RegularGeometryConstants) where
  first : NormalizedRegularMaps mesh 1 G
  forwardRegular : ∀ j i, RegularCellExtension ((mesh j).T i) m
  inverseRegular : ∀ j i, InverseRegularCellExtension ((mesh j).T i) m
  forwardBound : ∀ r, 1 ≤ r → r ≤ m → ∀ j i x, x ∈ ((mesh j).T i).refCell →
    ‖iteratedFDeriv ℝ r ((mesh j).T i).forward x‖ ≤ G.forward r * diam ((mesh j).T i).cell ^ r

/-- The canonical parametrization uses the original cell enumeration. -/
def Stages.canonical (Y : Stages R m F a b) (hm : 1 ≤ m)
    (metric : ∀ j, (normal (Y.mesh j)).MetricBounds L)
    (U : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (hu : ∀ j, U.stage j = .mapped Ω (normal (Y.mesh j))) :
    Stages R m U a b where
  mesh j := normal (Y.mesh j)
  stage := hu
  compatible j := conformity (Y.realization j)
  regular j i := normal_forward_atOrder (Y.mesh j) i hm (Y.regular j i)
  inverse j i := normal_inverse_atOrder (Y.mesh j) i (Y.inverse j i)
  small := Y.small
  chartBound j i := L * diam ((Y.mesh j).T i).cell + L / diam ((Y.mesh j).T i).cell
  chartBiLipschitz j := SuppliedFamily.closedCell_of_normalized (by omega : 0 < d)
    (normal (Y.mesh j)) (metric j)
  vertex := by
    intro j i hi
    have hn := fun h => hi ((normal_whole_iff (Y.mesh j) i).mpr h)
    obtain ⟨v,hv⟩ := Y.vertex j i hn
    exact ⟨v,by rw [normal_vertex]; exact hv⟩
  size j hj i hi := Y.size j hj i (fun h => hi ((normal_whole_iff (Y.mesh j) i).mpr h))
  changeMap := Y.changeMap
  start := normalizeChild Y.start
  step j := normalizeParent (normalizeChild (Y.step j))
  positive := Y.positive
  value := Y.value
  lip := Y.lip

/-- Each physical diameter is used separately. This estimate applies
also to cells on which the raw map is a restriction of an older chart. -/
theorem forward_scale (M : MappedMesh Ω) (i : Fin M.n) (r : ℕ)
    (hB : 0 ≤ B) (hK : 0 < K)
    (scale : ∀ x y, dist (toRaw M i x) (toRaw M i y) ≤ K * diam (M.T i).cell * dist x y)
    (bound : ∀ x ∈ (M.T i).refCell, ‖iteratedFDeriv ℝ r (M.T i).forward x‖ ≤ B)
    {x : E d} (hx : x ∈ ((normal M).T i).refCell) :
    ‖iteratedFDeriv ℝ r ((normal M).T i).forward x‖ ≤ B * K^r * diam (M.T i).cell ^ r := by
  let A := toRaw M i
  have hv := (Host.reparametrizeCell_parent (M.T i) A).1.mapsTo hx
  have hl := ChildAffine.linear_norm_of_dist A
    (mul_nonneg hK.le (show 0 ≤ diam (M.T i).cell from diam_nonneg)) scale
  apply (ChildAffine.iteratedFDeriv_comp_affine_norm (M.T i).forward A r x).trans
  calc
    _ ≤ B * (K * diam (M.T i).cell)^r := mul_le_mul (bound _ hv)
      (pow_le_pow_left₀ (norm_nonneg _) hl r) (pow_nonneg (norm_nonneg _) _) hB
    _ = _ := by rw [mul_pow,← mul_assoc]

def forwardConstants (ha : 0 < a) (hL : 0 < L) (hK : 0 < K) (hB : 0 ≤ B) :
    RegularGeometryConstants where
  metric := L
  transport := 12*a
  layer := 1
  forward r := L + B * K^r
  inverse _ := L
  metric_pos := hL
  transport_pos := by positivity
  layer_pos := zero_lt_one
  forward_pos r := add_pos_of_pos_of_nonneg hL (mul_nonneg hB (pow_nonneg hK.le r))
  inverse_pos _ := hL

/-- All normalized constants precede the family. Only raw derivatives
of order at least two enter the new hypothesis. -/
theorem forward_package (hd : 2 ≤ d) (hm : 1 ≤ m) (ha : 0 < a) (hκ : 0 < κ)
    (hD : 0 < D) (hB : 0 ≤ B) :
    ∃ G : RegularGeometryConstants, 12*a ≤ G.transport ∧
      ∀ {Ω : TopologicalSpace.Opens (E d)} {k : ℕ} {C : StructuralConstants d Ω}
        {ell Λ ν : ℝ} {R : FixedRealization Ω} {b : ℝ}
        {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} (Y : Stages R m F a b),
        (∀ j, RefShape (Y.mesh j) κ) →
        (∀ j i, ClosedCellBiLipschitz ((Y.mesh j).T i) D) →
        (∀ j i r, 2 ≤ r → r ≤ m → ∀ x ∈ ((Y.mesh j).T i).refCell,
          ‖iteratedFDeriv ℝ r ((Y.mesh j).T i).forward x‖ ≤ B) →
        ∃ U : StrongFamily Ω k hd .nonnegative C ell Λ ν, ∃ X : Stages R m U a b,
          X.changeMap = Y.changeMap ∧ X.mesh = (fun j => normal (Y.mesh j)) ∧
          Nonempty (ForwardMaps X.mesh m G) := by
  have hd' : 0 < d := by omega
  obtain ⟨L,hL,hmetric⟩ := normal_metric hd' hκ hD
  obtain ⟨K,hK,hscale⟩ := reparametrization_bound hd' hκ hD
  let G := forwardConstants ha hL hK hB
  refine ⟨G,le_rfl,?_⟩
  intro Ω k C ell Λ ν R b F Y hs hbi hraw
  obtain ⟨U,hu⟩ := Y.normalStrong
  have hme (j : ℕ) := hmetric (Y.mesh j) (hs j) (hbi j)
  let X := Y.canonical hm hme U hu
  have hg : G.metric ≤ G.forward 1 :=
    le_add_of_nonneg_right (mul_nonneg hB (pow_nonneg hK.le 1))
  let N := first_bounds hd' X.mesh G hme
    (fun j i => first_extension (X.regular j i) hm)
    (fun j i => inverse_first_extension (X.inverse j i) hm) hg le_rfl
  refine ⟨U,X,rfl,rfl,⟨⟨N,X.regular,X.inverse,?_⟩⟩⟩
  intro r hr hrm j i x hx
  by_cases h : r = 1
  · subst r
    exact N.forwardBound 1 le_rfl le_rfl j i x hx
  have h2 : 2 ≤ r := by omega
  have ht := forward_scale (Y.mesh j) i r hB hK (hscale (Y.mesh j) (hs j) (hbi j) i)
    (hraw j i r h2 hrm) hx
  exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le)
    (pow_nonneg diam_nonneg _))

/-- Allocate higher inverse constants independently of the proved
forward constants. The maximum keeps the first inverse estimate. -/
def inverseBudget (G : RegularGeometryConstants) (I : ℕ → ℝ) : RegularGeometryConstants :=
  { G with
    inverse := fun r => max (G.inverse r) (I r)
    inverse_pos := fun r => (G.inverse_pos r).trans_le (le_max_left _ _) }

def ForwardMaps.complete {M : ℕ → MappedMesh Ω} (X : ForwardMaps M m G) (I : ℕ → ℝ)
    (hi : ∀ r, 2 ≤ r → r ≤ m → ∀ j i x, x ∈ ((M j).T i).cell →
      ‖iteratedFDeriv ℝ r ((M j).T i).inverse x‖ ≤ I r * diam ((M j).T i).cell ^ (-(r : ℝ))) :
    NormalizedRegularMaps M m (inverseBudget G I) where
  forwardRegular := X.forwardRegular
  inverseRegular := X.inverseRegular
  metric := X.first.metric
  jacobian := X.first.jacobian
  forwardBound := X.forwardBound
  inverseBound := by
    intro r hr hrm j i x hx
    have hp := Real.rpow_nonneg (show 0 ≤ diam ((M j).T i).cell from diam_nonneg) (-(r : ℝ))
    by_cases h : r = 1
    · subst r
      exact (X.first.inverseBound 1 le_rfl le_rfl j i x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    exact (hi r (by omega) hrm j i x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

/-- Supply the remaining estimates on this exact collection of charts.
The output reuses the stage function, source, motion and restrictions. -/
def Stages.finishForward (Y : Stages R m F a b) (X : ForwardMaps Y.mesh m G)
    (ht : 12*a ≤ G.transport) (I : ℕ → ℝ)
    (hi : ∀ r, 2 ≤ r → r ≤ m → ∀ j i x, x ∈ ((Y.mesh j).T i).cell →
      ‖iteratedFDeriv ℝ r ((Y.mesh j).T i).inverse x‖ ≤
        I r * diam ((Y.mesh j).T i).cell ^ (-(r : ℝ))) :
    LocalReconstruction R m F (inverseBudget G I) a b where
  mesh := Y.mesh
  stage := Y.stage
  compatible := Y.compatible
  normalized := X.complete I hi
  vertex := Y.vertex
  size := Y.size
  changeMap := Y.changeMap
  start := Y.start
  step := Y.step
  positive := Y.positive
  transportBound := ht
  value := Y.value
  lip := Y.lip

end RitzPk.Completion.Public.RegularPhysical
