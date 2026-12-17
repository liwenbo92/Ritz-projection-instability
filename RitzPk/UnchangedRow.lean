import RitzPk.ClosedSiblingHosts

/-!
# Full fixed-map histories with literal positive source depth

The bank is frozen first. The new clock still has the original slope
and intercept estimates. The seed generation is exactly j+1, and its
first factor is absorbed in each of the structural constants.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.AffineInterpolation RitzMain.Analysis.ScaleSelection Set Metric Filter
open PersistentReference PersistentFixed
open scoped Classical Topology Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R} {Seed : EnclosedSeed d k}
namespace FamilyData
open scoped ENNReal
variable {hd : 2 ≤ d} {G : PacketBank I Seed}
  {A : BirthBudget I (G.toSiblingBank hd)} (P : FamilyData hd G A)
  {Λ ν ell : ℝ}

def scheduled : RitzPk.Completion.PersistentFixed.Constants D where
  support := I.support
  compact := I.support_compact
  inside := I.support_inside
  a := P.a*G.frozen.rho
  b := P.b
  rho := G.frozen.rho
  beta := G.frozen.normBase^2
  signal := G.frozen.signal*G.frozen.gamma
  gamma := G.frozen.gamma
  reaction := G.frozen.reaction
  shape := P.shape
  energy := G.frozen.energy*G.frozen.normBase
  a_pos := mul_pos P.a_pos G.frozen.rho_pos
  a_le_one := mul_le_one₀ P.a_le_one G.frozen.rho_pos.le G.frozen.rho_lt_one.le
  b_pos := P.b_pos
  rho_pos := G.frozen.rho_pos
  rho_lt_one := G.frozen.rho_lt_one
  beta_nonneg := sq_nonneg _
  signal_pos := mul_pos G.frozen.signal_pos (one_pos.trans G.frozen.gamma_gt_one)
  gamma_gt_one := G.frozen.gamma_gt_one
  reaction_pos := G.frozen.reaction_pos
  shape_pos := P.shape_pos
  energy_nonneg := mul_nonneg G.frozen.energy_pos.le (one_pos.trans G.frozen.normBase_gt_one).le

variable (W : RitzPk.Completion.PersistentFixed.Clock P.scheduled Λ ν 0)

def scheduledCertificate (j : ℕ) :
    SignedStageCertificate ((raw hd G A W.unitRow j).mesh.pkStage k)
      P.scheduled.support (P.scheduled.signal*P.scheduled.gamma^j) P.scheduled.reaction where
  input := (states hd G A W.unitRow j).certificate.input
  support := (states hd G A W.unitRow j).certificate.support
  unit := (states hd G A W.unitRow j).certificate.unit
  dual := (states hd G A W.unitRow j).certificate.dual
  allProbe := (states hd G A W.unitRow j).certificate.allProbe
  signal_bound := by
    apply le_trans _ (states hd G A W.unitRow j).certificate.signal_bound
    change G.frozen.signal*G.frozen.gamma*G.frozen.gamma^j ≤
      G.frozen.signal*G.frozen.gamma^(j+1)
    rw [pow_succ',mul_assoc]

set_option maxHeartbeats 1200000 in
def scheduledHistory : RitzPk.Completion.PersistentFixed.History R k P.scheduled W.level where
  mesh j := (raw hd G A W.unitRow j).mesh
  unchanged j := (raw hd G A W.unitRow j).fixedRefinement
  refinement := subdivision hd G A W.unitRow
  shape := P.shapeBound W.unitRow
  minimum j := by
    apply le_trans _ (P.minimum W.unitRow j)
    change P.a*G.frozen.rho*dyadic (W.level j)*G.frozen.rho^j ≤
      P.a*dyadic (W.level j)*G.frozen.rho^(j+1)
    rw [pow_succ]
    exact le_of_eq (by ring)
  maximum := P.maximum W.unitRow
  certificate := P.scheduledCertificate W
  positive j := (states hd G A W.unitRow j).positive
  energySquared j := by
    apply (states hd G A W.unitRow j).energySquared.trans
    change dyadic (W.level j)^(d-2)*(G.frozen.energy*G.frozen.normBase^(j+1))^2 ≤
      (G.frozen.energy*G.frozen.normBase)^2*dyadic (W.level j)^(d-2)*(G.frozen.normBase^2)^j
    rw [pow_succ,pow_right_comm]
    exact le_of_eq (by ring)

def scheduledSeries (hd3 : 3 ≤ d) :
    LocalizedSeries (P.scheduledHistory W).mesh k I.support G.frozen.signal G.frozen.gamma
      G.frozen.reaction (2*P.scheduled.energy) where
  compact := I.support_compact
  inside := I.support_inside
  body j := (anchorCell I (W.level j) (W.level_positive j)).cell
  hosts := separatedSiblings I (by omega) W.level W.level_positive W.two_gap
  openSet j := G.localHost (W.level j) (W.level_positive j)
  localSubset j := by rw [G.localHost_eq_anchor]; exact interior_subset
  cert j := (states hd G A W.unitRow j).certificate
  here j := {
    inside := G.inside _ _
    profile := G.localInput (W.level j) (W.level_positive j) (j+1)
    localDual := G.localDual (W.level j) (W.level_positive j) (j+1)
    input_eq := states_input hd G A W.unitRow j
    dual_eq := states_dual hd G A W.unitRow j
    positive := G.localInput_nonnegative _ _ _ }
  c_pos := G.frozen.signal_pos
  growth := G.frozen.gamma_gt_one
  reaction_pos := G.frozen.reaction_pos
  energy_nonneg := mul_nonneg (by norm_num) P.scheduled.energy_nonneg
  energy j := by
    apply (W.energy_decay (P.scheduledHistory W) hd3 j).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

end FamilyData
end RitzPk.Completion.Geometry.PersistentFrozen
