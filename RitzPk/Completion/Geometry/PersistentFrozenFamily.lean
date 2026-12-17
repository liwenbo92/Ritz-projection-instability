import RitzPk.Completion.Geometry.PersistentFrozenClocks
import RitzPk.Completion.Inputs.CatalogueRetainedRowEnergy
import RitzPk.Completion.Public.FixedRealizations

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter
open PersistentReference PersistentFixed
open scoped Topology ENNReal Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R} {Seed : EnclosedSeed d k}

/-- Produced finite geometric constants. The envelopes quantify over
every later row clock and contain no Ritz-growth or approximation
conclusion. `familyData_exists` supplies them from the actual recursion. -/
structure FamilyData (hd : 2≤d) (G : PacketBank I Seed)
    (A : BirthBudget I (G.toSiblingBank hd)) where
  (a b shape : ℝ)
  a_pos : 0<a
  a_le_one : a≤1
  b_pos : 0<b
  shape_pos : 0<shape
  minimum : ∀C : RowClock,∀J,
    a*dyadic (C.level J)*G.frozen.rho^(C.depth J)≤(raw hd G A C J).mesh.minDiameter
  maximum : ∀C : RowClock,∀J,
    (raw hd G A C J).mesh.maxDiameter≤b*dyadic (C.level J)
  shapeBound : ∀C : RowClock,∀J,(raw hd G A C J).mesh.ShapeBound shape

theorem familyData_exists (hd : 2≤d) (G : PacketBank I Seed)
    (A : BirthBudget I (G.toSiblingBank hd)) : Nonempty (FamilyData hd G A) := by
  obtain ⟨a,b,κp,κr,ha,hb,hκp,hκr,hbounds⟩ := exists_geometry_bounds hd G A
  refine ⟨{
    a:=min a 1,b:=b,shape:=κp,a_pos:=lt_min ha (by norm_num),
    a_le_one:=min_le_right _ _,b_pos:=hb,shape_pos:=hκp,
    minimum:=?_,maximum:=fun C J=>(hbounds C J).2.1,
    shapeBound:=fun C J=>(hbounds C J).2.2.1 }⟩
  intro C J
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left a 1) (dyadic_pos _).le)
    (pow_nonneg G.frozen.rho_pos.le _)).trans (hbounds C J).1

namespace FamilyData
variable {hd : 2≤d} {G : PacketBank I Seed}
  {A : BirthBudget I (G.toSiblingBank hd)} (P : FamilyData hd G A)

/-- These constants precede Lambda, nu, the retained row, and its tail.
Their signal and exponential base are exactly those used later for the
fixed common input. -/
def constants : StructuralConstants d D where
  support:=I.support
  compact:=I.support_compact
  inside:=I.support_inside
  signal:=G.frozen.signal/G.frozen.reaction
  growth:=G.frozen.gamma
  shape:=P.shape
  sourceEnergy:=1
  signal_pos:=div_pos G.frozen.signal_pos G.frozen.reaction_pos
  growth_gt_one:=G.frozen.gamma_gt_one
  shape_pos:=P.shape_pos
  sourceEnergy_nonneg:=by norm_num

/-- The same concrete row satisfies the unit source-energy coefficient
from its numerical retained-row budget. Dimension two is left to the
ordinary conditional energy field of `StrongFamily`. -/
theorem source_energy (row N : ℕ) (ε₀ : ℝ)
    (hε₀ : 0≤ε₀) (hε₀one : ε₀≤1)
    (hrow : Inputs.RowEnergyAdmissible G.frozen.energy G.frozen.normBase ε₀ row)
    (hd3 : 3≤d) (J : ℕ) :
    ‖H01_gradient D (H01_test D (states hd G A (tailClock row N) J).certificate.input)‖≤
      (1/2:ℝ)^J := by
  rw [states_input]
  have he := G.input_energySquared hd ((tailClock row N).level J)
    ((tailClock row N).level_pos J) ((tailClock row N).depth J)
  have hbound := Inputs.row_norm_budget_of_squared_scaling d row (2*J+N) hd3
    _ G.frozen.energy G.frozen.normBase ε₀ (norm_nonneg _)
    G.frozen.energy_pos.le (zero_lt_one.trans G.frozen.normBase_gt_one).le
    hε₀ hε₀one hrow he
  have hpow : (1/2:ℝ)^(row+1)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcoeff : ε₀*(1/2:ℝ)^(row+1)≤1 :=
    (mul_le_mul_of_nonneg_right hε₀one (by positivity)).trans (by simpa using hpow)
  have htail : (1/2:ℝ)^(2*J+N+1)≤(1/2:ℝ)^J :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ Inputs.catalogueNormBudget ε₀ (row,2*J+N) := hbound
    _ = (ε₀*(1/2:ℝ)^(row+1))*(1/2:ℝ)^(2*J+N+1) := rfl
    _ ≤ 1*(1/2:ℝ)^J :=
      mul_le_mul hcoeff htail (by positivity) (by norm_num)
    _ = _ := one_mul _

theorem source_growth (row N J : ℕ) :
    P.constants.signal*P.constants.growth^J≤
      ((states hd G A (tailClock row N) J).certificate.output hd).toReal := by
  have hcert := ((states hd G A (tailClock row N) J).certificate.output_bound
    hd G.frozen.reaction_pos).2
  have hpow : G.frozen.gamma^J≤G.frozen.gamma^((tailClock row N).depth J) :=
    pow_le_pow_right₀ G.frozen.gamma_gt_one.le (by simp only [tailClock_depth]; omega)
  change (G.frozen.signal/G.frozen.reaction)*G.frozen.gamma^J≤_
  calc
    _ ≤ (G.frozen.signal/G.frozen.reaction)*G.frozen.gamma^((tailClock row N).depth J) :=
      mul_le_mul_of_nonneg_left hpow (div_pos G.frozen.signal_pos G.frozen.reaction_pos).le
    _ = (G.frozen.signal*G.frozen.gamma^((tailClock row N).depth J))/G.frozen.reaction := by ring
    _ ≤ _ := hcert

/-- A selected family remains tied to the literal row mesh and its
fresh certificate source. This is an output record, constructed below. -/
structure Selected (row N : ℕ) (ell Λ ν : ℝ) where
  family : StrongFamily D k hd .nonnegative P.constants ell Λ ν
  stage_eq : ∀J,family.stage J=PhysicalStage.mapped D (raw hd G A (tailClock row N) J).mesh
  source_eq : ∀J,HEq (family.source J) (states hd G A (tailClock row N) J).certificate.input

/-- Actual strong-family assembly. The row's energy condition is the
numerical one used to retain it in the global catalogue, and every
source/dual/mesh in the proof is generated by the frozen recursion. -/
theorem selected_exists (row N mStar : ℕ) (ell Λ ν ε₀ : ℝ)
    (hell : 0<ell) (hΛ : 0<Λ) (hν : 1<ν)
    (hε₀ : 0≤ε₀) (hε₀one : ε₀≤1)
    (hrow : Inputs.RowEnergyAdmissible G.frozen.energy G.frozen.normBase ε₀ row)
    (hStar : P.b*dyadic mStar≤1/2)
    (hthreshold : ∀J,selectedScale P.a P.b G.frozen.rho Λ ν mStar
      ((tailClock row N).depth J)≤(tailClock row N).level J) :
    Nonempty (P.Selected row N ell Λ ν) := by
  obtain ⟨L,hL,hmesh⟩ := tail_mesh_finish P.a_pos P.a_le_one P.b_pos
    G.frozen.rho_pos G.frozen.rho_lt_one hΛ hν ell hell mStar row N hStar hthreshold
    (fun J=>(raw hd G A (tailClock row N) J).mesh.minDiameter)
    (fun J=>(raw hd G A (tailClock row N) J).mesh.maxDiameter)
    (fun J=>⟨(raw hd G A (tailClock row N) J).mesh.minDiameter_le_maxDiameter,
      P.minimum _ J,P.maximum _ J⟩)
  let F : StrongFamily D k hd .nonnegative P.constants ell Λ ν := {
    stage J:=PhysicalStage.mapped D (raw hd G A (tailClock row N) J).mesh
    inner _:=le_refl D
    source J:=(states hd G A (tailClock row N) J).certificate.input
    sourceSupport J:=(states hd G A (tailClock row N) J).certificate.support
    supportInside _:=I.support_inside
    sourceSign _ J:=(states hd G A (tailClock row N) J).positive
    sourceUnit J:=(states hd G A (tailClock row N) J).certificate.unit
    shape J:=P.shapeBound _ J
    minimumPos J _ :=(hmesh J).1
    grading J _ :=(hmesh J).2.1
    maximumTendsToZero:=maximum_tends hd G A (tailClock row N)
    logConstant:=L
    logConstant_pos:=hL
    linearLog J _ :=(hmesh J).2.2
    growth J _ :=P.source_growth row N J
    energy hd3 J _ :=by
      simpa only [constants,one_mul] using!
        source_energy (hd:=hd) (G:=G) (A:=A) row N ε₀ hε₀ hε₀one hrow hd3 J
    allLogPowers:=by
      intro p hp
      have h := same_sequence_polylog (γ:=P.constants.growth)
        (c:=P.constants.signal) (B:=L)
        (hMin:=fun J=>(raw hd G A (tailClock row N) J).mesh.minDiameter/ell)
        (inputNorm:=fun _=>1)
        (outputNorm:=fun J=>((states hd G A (tailClock row N) J).certificate.output hd).toReal)
        P.constants.growth_gt_one P.constants.signal_pos hL
        (fun _ _=>rfl) (fun J _=>(hmesh J).2.2)
        (fun J _=>P.source_growth row N J) p hp
      simpa only [logScale,mul_one] using! h.1 }
  exact ⟨⟨F,fun _=>rfl,fun _=>HEq.rfl⟩⟩

namespace Selected
variable {P : FamilyData hd G A} {row N : ℕ} {ell Λ ν : ℝ}
  (S : P.Selected row N ell Λ ν)

theorem ambientSpace_eq (J : ℕ) :
    (S.family.stage J).ambientSpace D (S.family.inner J)=
      ((raw hd G A (tailClock row N) J).mesh.pkStage k).V :=
  RitzPk.Completion.PersistentFixed.ambientSpace_eq_of_mapped
    (S.family.inner J) (raw hd G A (tailClock row N) J).mesh (S.stage_eq J)

theorem approximation (hk : 1≤k) : S.family.H01Approximation := by
  intro u ε hε
  filter_upwards [allLater_H01Approximation hd G A (tailClock row N) k hk u ε hε] with J hJ
  obtain ⟨v,hv⟩ := hJ
  refine ⟨⟨v.val,?_⟩,hv⟩
  rw [S.ambientSpace_eq J]
  exact v.property

/-- The public extras are proved on exactly the returned family. No
canonical-grid proxy or old dual membership is used for convergence. -/
def extras (hk : 1≤k) : Public.FixedFamilyExtras R k hd P.constants ell Λ ν S.family where
  mesh J:=(raw hd G A (tailClock row N) J).mesh
  stage:=S.stage_eq
  unchanged J:=(raw hd G A (tailClock row N) J).fixedRefinement
  referenceRefinement J:=subdivision hd G A (tailClock row N) J k
  approximation:=S.approximation hk
  gradientConvergence:=Geometry.gradientConverges_of_H01Approximation S.family (S.approximation hk)
  H01Convergence:=Geometry.H01Converges_of_H01Approximation S.family R.mesh.bounded (S.approximation hk)

end Selected
end FamilyData
end RitzPk.Completion.Geometry.PersistentFrozen
