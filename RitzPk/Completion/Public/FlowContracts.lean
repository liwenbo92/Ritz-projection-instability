import RitzPk.Completion.Geometry.SurfaceLipHierarchy
import RitzPk.Completion.Geometry.MacroTrace
import RitzPk.Completion.Core.ExactClearanceFamilies
import RitzPk.Completion.Public.InnerDomains
import RitzPk.Completion.Public.SuppliedMeshes
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.Normed.Group.Tannery
import RitzPk.Completion.Core.CompactClearance
import RitzMain.Geometry.FirstOrderRemainder
import RitzPk.Completion.Geometry.CoarseBoundaryBalls

/-! Fixed-height contracts and conditional rate estimates. These precede the collar construction. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric MeasureTheory
open RitzPk.Completion.Geometry
open scoped Topology NNReal ENNReal Classical

variable {d : ℕ} {Ω D : TopologicalSpace.Opens (E d)}

/-! ## G14/G15: one fixed flow representation and faithful inner domains -/

/-- One fixed smooth embedded flow cylinder with a positive Lipschitz
height.  The actual domain is the core plus its subgraph; a set of
boundary points alone would not specify the occupied side. -/
structure FixedFlowHeight (Ω : TopologicalSpace.Opens (E d)) where
  proxy : TopologicalSpace.Opens (E d)
  proxyBounded : Bornology.IsBounded (proxy : Set (E d))
  proxyNonempty : (proxy : Set (E d)).Nonempty
  proxySmooth : ∀ m : ℕ, HasOneSidedRegularBoundary (proxy : Set (E d)) m
  core : TopologicalSpace.Opens (E d)
  coreCompact : IsCompact (closure (core : Set (E d)))
  coreNonempty : (core : Set (E d)).Nonempty
  coreInside : closure (core : Set (E d)) ⊆ (proxy : Set (E d))
  (a R lower upper : ℝ)
  a_pos : 0 < a
  lower_pos : 0 < lower
  lower_upper : lower ≤ upper
  upper_R : upper < R
  flow : E d × ℝ → E d
  smoothNeighborhood : Set (E d × ℝ)
  smoothNeighborhood_open : IsOpen smoothNeighborhood
  smoothNeighborhood_contains : frontier (proxy : Set (E d)) ×ˢ Icc (-a) R ⊆ smoothNeighborhood
  smooth : ContDiffOn ℝ (↑(⊤ : ℕ∞)) flow smoothNeighborhood
  initial : ∀ p ∈ frontier (proxy : Set (E d)), flow (p,0) = p
  metricConstant : ℝ
  metricConstant_pos : 0 < metricConstant
  metric : ∀ x ∈ frontier (proxy : Set (E d)) ×ˢ Icc (-a) R,
    ∀ y ∈ frontier (proxy : Set (E d)) ×ˢ Icc (-a) R,
      dist x y/metricConstant ≤ dist (flow x) (flow y) ∧
      dist (flow x) (flow y) ≤ metricConstant*dist x y
  height : E d → ℝ
  heightLip : ℝ≥0
  heightLipschitz : LipschitzOnWith heightLip height (frontier (proxy : Set (E d)))
  heightRange : ∀ p ∈ frontier (proxy : Set (E d)), lower ≤ height p ∧ height p ≤ upper
  proxy_eq : (proxy : Set (E d)) = closure (core : Set (E d)) ∪
    flow '' {x | x.1 ∈ frontier (proxy : Set (E d)) ∧ -a < x.2 ∧ x.2 < 0}
  domain_eq : (Ω : Set (E d)) = closure (core : Set (E d)) ∪
    flow '' {x | x.1 ∈ frontier (proxy : Set (E d)) ∧ -a < x.2 ∧ x.2 < height x.1}
  boundary_eq : frontier (Ω : Set (E d)) =
    (fun p => flow (p,height p)) '' frontier (proxy : Set (E d))

def FixedFlowHeight.subgraph (P : FixedFlowHeight Ω) (h : E d → ℝ) : Set (E d) :=
  closure (P.core : Set (E d)) ∪ P.flow ''
    {x | x.1 ∈ frontier (P.proxy : Set (E d)) ∧ -P.a < x.2 ∧ x.2 < h x.1}

/-- All geometric constants precede the grading request. -/
structure FaithfulGeometryBounds where
  (rate secant a b chartRadius : ℝ)
  chartLip : ℝ≥0
  heightLip : ℝ≥0
  mapLip : ℝ
  rate_pos : 0 < rate
  secant_pos : 0 < secant
  a_pos : 0 < a
  b_pos : 0 < b
  chartRadius_pos : 0 < chartRadius
  mapLip_pos : 0 < mapLip

structure FaithfulInnerExtras (P : FixedFlowHeight Ω) (error : ℕ → ℝ)
    (B : FaithfulGeometryBounds) (k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d Ω)
    (ell Λ ν : ℝ) (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    extends InnerExtras k hd C ell Λ ν F where
  level : ℕ → ℕ
  level_mono : Monotone level
  level_cofinal : Tendsto level atTop atTop
  domainAtSameLevel : ∀ i j, level i = level j →
    (F.stage i).trial.D = (F.stage j).trial.D
  scale : ∀ J, B.a*heightScale (level J) ≤ (F.stage J).maximum ∧
    (F.stage J).maximum ≤ B.b*heightScale (level J)
  strictWhenAdvanced : ∀ i j, level i < level j →
    closure ((F.stage i).trial.D : Set (E d)) ⊆ ((F.stage j).trial.D : Set (E d))
  homeomorphism : ℕ → E d ≃ₜ E d
  domainImage : ∀ J, (homeomorphism J) '' (Ω : Set (E d)) = ((F.stage J).trial.D : Set (E d))
  displacement : ∀ J x, dist ((homeomorphism J) x) x ≤ B.rate*error (level J)
  inverseDisplacement : ∀ J x, dist ((homeomorphism J).symm x) x ≤ B.rate*error (level J)
  mapLipschitz : ∀ J x y, dist ((homeomorphism J) x) ((homeomorphism J) y) ≤ B.mapLip*dist x y
  inverseLipschitz : ∀ J x y,
    dist ((homeomorphism J).symm x) ((homeomorphism J).symm y) ≤ B.mapLip*dist x y
  charts : ∀ J, HasUniformLipschitzBoundary ((F.stage J).trial.D : Set (E d)) B.chartRadius B.chartLip
  hausdorff : ∀ J, hausdorffDist (frontier ((F.stage J).trial.D : Set (E d)))
    (frontier (Ω : Set (E d))) ≤ B.rate*error (level J)
  coreInclusion : ∀ J, deepInterior (Ω : Set (E d)) (B.rate*error (level J)) ⊆ (F.stage J).trial.D
  mesh : ∀ J, BoundaryFittedMesh (F.stage J).trial.D
  actualMesh : ∀ J, F.stage J = .affine (F.stage J).trial.D (F.stage J).trial.bounded (mesh J)
  boundaryCellsCoarse : ∀ J (s : simplicialTopCells (mesh J).complex),
    (simplicialTopCellHull (mesh J).complex s ∩ frontier ((F.stage J).trial.D : Set (E d))).Nonempty →
      B.a*heightScale (level J) ≤ Metric.diam (simplicialTopCellHull (mesh J).complex s)
  intermediate : ℕ → TopologicalSpace.Opens (E d)
  height : ℕ → E d → ℝ
  heightRange : ∀ J p, p ∈ frontier (P.proxy : Set (E d)) →
    0 < height J p ∧ height J p ≤ P.upper
  heightLipschitz : ∀ J, LipschitzOnWith B.heightLip (height J)
    (frontier (P.proxy : Set (E d)))
  intermediate_eq : ∀ J, (intermediate J : Set (E d)) = P.subgraph (height J)
  secant : ℕ → E d ≃ₜ E d
  secantImage : ∀ J, (secant J) '' (intermediate J : Set (E d)) = ((F.stage J).trial.D : Set (E d))
  secantDisplacement : ∀ J x, dist ((secant J) x) x ≤ B.secant*(heightScale (level J))^2
  secantLipschitz : ∀ J x y,
    dist ((secant J) x-x) ((secant J) y-y) ≤ B.secant*heightScale (level J)*dist x y
  wholeIntermediateClearance : ∀ J x, x ∈ closure (intermediate J : Set (E d)) →
    2*B.secant*(heightScale (level J))^2 < infDist x (Ω : Set (E d))ᶜ
  lifted : ℕ → MappedMesh Ω
  toComputed : ∀ J, H01 Ω ≃L[ℝ] H01 (F.stage J).trial.D
  transportedValue : ∀ J u, H01_value (F.stage J).trial.D (toComputed J u) =ᵐ[volume]
    (H01_value Ω u) ∘ ((homeomorphism J).symm : E d → E d)
  fullSpaceEquality : ∀ J u, u ∈ ((lifted J).pkStage k).V ↔
    toComputed J u ∈ (F.stage J).trial.V

namespace FaithfulInnerExtras
variable {P : FixedFlowHeight Ω} {error : ℕ → ℝ} {B : FaithfulGeometryBounds}
  {k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
  (X : FaithfulInnerExtras P error B k hd C ell Λ ν F)

include X in
/-- Actual original-domain ambient Ritz convergence follows from full
approximation.  No transported-space identity is used in this proof. -/
theorem actual_gradient_convergence : F.GradientConverges :=
  gradientConverges_of_H01Approximation F X.approximation

include X in
theorem actual_H01_convergence (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    F.H01Converges := H01Converges_of_H01Approximation F hΩ X.approximation

def liftedIsotropicOperator (J : ℕ) : H01 Ω →L[ℝ] H01 Ω :=
  ((X.lifted J).pkStage k).ritz hd

def computedTransportedOperator (J : ℕ) (u : H01 Ω) : H01 (F.stage J).trial.D :=
  (F.stage J).trial.ritz hd (X.toComputed J u)

theorem lifted_isotropic_variational (J : ℕ) (u : H01 Ω)
    (v : ((X.lifted J).pkStage k).V) :
    H01_dirichlet Ω (X.liftedIsotropicOperator J u) v.val = H01_dirichlet Ω u v.val :=
  ((X.lifted J).pkStage k).ritz_variational hd u v

theorem computed_isotropic_variational (J : ℕ) (u : H01 Ω)
    (v : (F.stage J).trial.V) :
    H01_dirichlet (F.stage J).trial.D (X.computedTransportedOperator J u) v =
      H01_dirichlet (F.stage J).trial.D (X.toComputed J u) v :=
  (F.stage J).trial.ritz_variational hd (X.toComputed J u) v

end FaithfulInnerExtras

/-- Only the four error-dependent consequences are relaxed. All stages,
levels, lifts, isotropic spaces, height and secant data remain unchanged. -/
def FaithfulGeometryBounds.enlarge (B : FaithfulGeometryBounds) (A : ℝ) (hA : 0 < A) :
    FaithfulGeometryBounds :=
  { B with rate := B.rate*A, rate_pos := mul_pos B.rate_pos hA }

def FaithfulInnerExtras.reclock {P : FixedFlowHeight Ω} {e r : ℕ → ℝ}
    {B : FaithfulGeometryBounds} {k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d Ω}
    {ell Λ ν : ℝ} {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (X : FaithfulInnerExtras P e B k hd C ell Λ ν F) (A : ℝ) (hA : 0 < A)
    (h : ∀ m, e m ≤ A*r m) :
    FaithfulInnerExtras P r (B.enlarge A hA) k hd C ell Λ ν F := by
  have hh (J : ℕ) : B.rate*e (X.level J) ≤ (B.enlarge A hA).rate*r (X.level J) :=
    (mul_le_mul_of_nonneg_left (h _) B.rate_pos.le).trans_eq (mul_assoc _ _ _).symm
  exact {
    toInnerExtras := X.toInnerExtras
    level := X.level
    level_mono := X.level_mono
    level_cofinal := X.level_cofinal
    domainAtSameLevel := X.domainAtSameLevel
    scale := X.scale
    strictWhenAdvanced := X.strictWhenAdvanced
    homeomorphism := X.homeomorphism
    domainImage := X.domainImage
    displacement := fun J x => (X.displacement J x).trans (hh J)
    inverseDisplacement := fun J x => (X.inverseDisplacement J x).trans (hh J)
    mapLipschitz := X.mapLipschitz
    inverseLipschitz := X.inverseLipschitz
    charts := X.charts
    hausdorff := fun J => (X.hausdorff J).trans (hh J)
    coreInclusion := fun J _ hx => X.coreInclusion J ⟨hx.1,(hh J).trans_lt hx.2⟩
    mesh := X.mesh
    actualMesh := X.actualMesh
    boundaryCellsCoarse := X.boundaryCellsCoarse
    intermediate := X.intermediate
    height := X.height
    heightRange := X.heightRange
    heightLipschitz := X.heightLipschitz
    intermediate_eq := X.intermediate_eq
    secant := X.secant
    secantImage := X.secantImage
    secantDisplacement := X.secantDisplacement
    secantLipschitz := X.secantLipschitz
    wholeIntermediateClearance := X.wholeIntermediateClearance
    lifted := X.lifted
    toComputed := X.toComputed
    transportedValue := X.transportedValue
    fullSpaceEquality := X.fullSpaceEquality }

/-- A uniform comparison before grading suffices. This lemma is
independent of any particular construction of the original family. -/
theorem faithful_rate_transfer (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (e r : ℕ → ℝ) (A : ℝ) (hA : 0 < A) (h : ∀ m, e m ≤ A*r m)
    (k : ℕ) (ell : ℝ)
    (old : ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
      (fun C Λ ν F => ∃ X : FaithfulInnerExtras P e B k hd C ell Λ ν F,
        StrictMono X.level)) :
    ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
      (fun C Λ ν F => ∃ X : FaithfulInnerExtras P r B k hd C ell Λ ν F,
        StrictMono X.level) := by
  obtain ⟨B,C,hold⟩ := old
  refine ⟨B.enlarge A hA,C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,hX⟩ := hold Λ ν hΛ hν
  exact ⟨F,X.reclock A hA h,hX⟩

/-- The common input for all three rates. It can be filled directly
from fitted volume data before invoking either G15 theorem. -/
def SurplusFamilies (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
    ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
      (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
        (fun m => Q.surplusTail P.height m+(heightScale m)^2) B k hd C ell Λ ν F,
        StrictMono X.level)

theorem faithful_surplus_rate (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) (base : SurplusFamilies hd P Q) (r : ℕ → ℝ)
    (h : ∃ A : ℝ, 0 < A ∧ ∀ m, Q.surplusTail P.height m+(heightScale m)^2 ≤ A*r m) :
    ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
        (fun C Λ ν F => ∃ X : FaithfulInnerExtras P r B k hd C ell Λ ν F,
          StrictMono X.level) := by
  obtain ⟨A,hA,hbound⟩ := h
  intro k hk ell hell
  exact faithful_rate_transfer hd P (fun m => Q.surplusTail P.height m+(heightScale m)^2) r A hA hbound k ell (base k hk ell hell)

theorem faithful_linear_rate (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) (base : SurplusFamilies hd P Q)
    (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) (hell : 0 < ell) :
    ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
      (fun C Λ ν F => ∃ X : FaithfulInnerExtras P heightScale B k hd C ell Λ ν F,
        StrictMono X.level) := by
  have hK : 0 < (P.heightLip:ℝ)*Q.b+1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg P.heightLip.coe_nonneg Q.b_pos.le) zero_lt_one
  refine faithful_surplus_rate hd P Q base heightScale ?_ k hk ell hell
  refine Q.surplusTail_rate P.proxyBounded P.proxyNonempty (by omega) P.height
    P.heightLipschitz.continuousOn heightScale ?_ (fun m => (heightScale_succ m).le) _ hK ?_
  · intro m
    rw [sq]
    have h : heightScale m ≤ 1 := by
      unfold heightScale
      exact pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_of_le_one_right (heightScale_pos m).le h
  · intro m
    exact (le_add_of_nonneg_right (sq_nonneg ((heightScale m)))).trans
      (Q.bestWithSafety_lipschitz P.height P.heightLipschitz m)

/-- A closed macro-face regular extension of the actual flow height,
separate from regularity of the volume maps and from smoothness across
macro seams. -/
structure HeightC1Extension (T : MappedCell d) (face : Set (E d)) (b : E d → ℝ) where
  value : E d → ℝ
  neighborhood : Set (E d)
  neighborhood_open : IsOpen neighborhood
  contains : face ⊆ neighborhood
  regular : ContDiffOn ℝ 1 value neighborhood
  agrees : ∀ x ∈ face, value x = b (T.forward x)

def MacroHeightC1 (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) : Prop :=
  ∀ i s, (Q.initial.mesh).physicalFace i s ⊆ frontier (P.proxy : Set (E d)) →
    Nonempty (HeightC1Extension (Q.initial.mesh.T i) (Q.initial.mesh.referenceFace i s) P.height)

def MacroHeightHolder (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (α : ℝ) : Prop :=
  ∀ i s, (Q.initial.mesh).physicalFace i s ⊆ frontier (P.proxy : Set (E d)) →
    ∃ h : HeightC1Extension (Q.initial.mesh.T i) (Q.initial.mesh.referenceFace i s) P.height,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Q.initial.mesh.referenceFace i s,
        ∀ y ∈ Q.initial.mesh.referenceFace i s,
          ‖fderiv ℝ h.value x-fderiv ℝ h.value y‖ ≤ C*(dist x y)^α

theorem G14_C1_height_of_surplus (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy)
    (base : SurplusFamilies hd P Q) (hreg : MacroHeightC1 P Q) :
    ∃ ω : ℝ → ℝ, Monotone ω ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ ω t) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
          (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
            (fun m => heightScale m*ω (heightScale m)) B k hd C ell Λ ν F,
              StrictMono X.level) := by
  let H := fun z : Q.Flag => Classical.choice (hreg z.val.1 z.val.2 z.property)
  let g : Q.Flag → E d → ℝ := fun z => (H z).value
  have hg : Q.ExtendsHeight P.height g := fun z x hx => (H z).agrees x hx
  have hdiff : ∀ z x, x ∈ Q.patch z → ContDiffAt ℝ 1 (g z) x :=
    fun z _ hx => (H z).regular.contDiffAt
      ((H z).neighborhood_open.mem_nhds ((H z).contains hx))
  obtain ⟨ω,hm,ht,hl,he⟩ := Q.macro_c1_rate P.proxyBounded P.proxyNonempty (by omega)
    P.height P.heightLipschitz.continuousOn g hg hdiff
  exact ⟨ω,hm,ht,hl,faithful_surplus_rate hd P Q base
    (fun m => heightScale m*ω (heightScale m)) he⟩

theorem G14_holder_height_of_surplus (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)

    (base : SurplusFamilies hd P Q) (hreg : MacroHeightHolder P Q α) :
    ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
        (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
          (fun m => (heightScale m)^(1+α)) B k hd C ell Λ ν F,
            StrictMono X.level) := by
  have hw (z : Q.Flag) := hreg z.val.1 z.val.2 z.property
  let H := fun z : Q.Flag => (hw z).choose
  let g : Q.Flag → E d → ℝ := fun z => (H z).value
  have hg : Q.ExtendsHeight P.height g := fun z x hx => (H z).agrees x hx
  have hdiff : ∀ z x, x ∈ Q.patch z → ContDiffAt ℝ 1 (g z) x :=
    fun z _ hx => (H z).regular.contDiffAt
      ((H z).neighborhood_open.mem_nhds ((H z).contains hx))
  have he := Q.macro_holder_rate P.proxyBounded P.proxyNonempty (by omega)
    P.height P.heightLipschitz.continuousOn g hg hdiff α hα hα1
    (fun z => (hw z).choose_spec)
  exact faithful_surplus_rate hd P Q base (fun m => (heightScale m)^(1+α)) he

end RitzPk.Completion.Public
