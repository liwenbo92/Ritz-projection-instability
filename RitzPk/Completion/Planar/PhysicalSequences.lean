import RitzPk.Completion.Planar.GeometryData
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open Set Filter
open scoped Topology

variable {alpha : ℝ}

structure PhysicalSequence (alpha : ℝ) where
  parameters : ℕ → Parameters
  model : ∀ j, PhysicalModel alpha (parameters j)
  u_zero : Tendsto (fun j => (parameters j).u) atTop (𝓝 0)
  eta_over_u_zero : Tendsto (fun j => (parameters j).eta/(parameters j).u) atTop (𝓝 0)
  epsilon_zero : Tendsto (fun j => (parameters j).epsilon) atTop (𝓝 0)

def PhysicalSequence.reindex (Q : PhysicalSequence alpha) (σ : ℕ → ℕ)
    (hσ : Tendsto σ atTop atTop) : PhysicalSequence alpha where
  parameters j := Q.parameters (σ j)
  model j := Q.model (σ j)
  u_zero := Q.u_zero.comp hσ
  eta_over_u_zero := Q.eta_over_u_zero.comp hσ
  epsilon_zero := Q.epsilon_zero.comp hσ

/-- Tolerances are evaluated only after their preceding parameters have
been chosen. Index dependence allows a different finite error budget at
every stage without assuming a common positive lower bound. -/
structure OrderedPhysicalTolerances where
  uTol : ℕ → ℝ
  uTol_pos : ∀ j, 0 < uTol j
  etaTol : ℕ → ℝ → ℝ
  etaTol_pos : ∀ j u, 0 < u → 0 < etaTol j u
  zetaTol : ℕ → ℝ → ℝ → ℝ
  zetaTol_pos : ∀ j u eta, 0 < u → 0 < eta → 0 < zetaTol j u eta
  epsilonTol : ℕ → ℝ → ℝ → ℝ → ℝ
  epsilonTol_pos : ∀ j u eta zeta, 0 < u → 0 < eta → 0 < zeta →
    0 < epsilonTol j u eta zeta

/-- A harmless default for the bare physical-sequence existence theorem. -/
def OrderedPhysicalTolerances.unit : OrderedPhysicalTolerances where
  uTol := fun _ => 1
  uTol_pos := fun _ => by norm_num
  etaTol := fun _ _ => 1
  etaTol_pos := fun _ _ _ => by norm_num
  zetaTol := fun _ _ _ => 1
  zetaTol_pos := fun _ _ _ _ _ => by norm_num
  epsilonTol := fun _ _ _ _ => 1
  epsilonTol_pos := fun _ _ _ _ _ _ _ => by norm_num

def physicalSequenceScale (j : ℕ) : ℝ := 1/((j : ℝ)+1)

theorem physicalSequenceScale_pos (j : ℕ) : 0 < physicalSequenceScale j := by
  unfold physicalSequenceScale
  positivity

theorem physicalSequenceScale_zero :
    Tendsto physicalSequenceScale atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Literal all-index inequalities for one chosen tuple. The rate for
eta/u is imposed before zeta and epsilon are chosen. -/
structure OrderedPhysicalBounds (T : OrderedPhysicalTolerances)
    (j : ℕ) (p : Parameters) : Prop where
  u_tol : p.u < T.uTol j
  eta_tol : p.eta < T.etaTol j p.u
  zeta_tol : p.zeta < T.zetaTol j p.u p.eta
  epsilon_tol : p.epsilon < T.epsilonTol j p.u p.eta p.zeta
  u_scale : p.u < physicalSequenceScale j
  eta_ratio_scale : p.eta/p.u < physicalSequenceScale j
  zeta_scale : p.zeta < physicalSequenceScale j
  epsilon_scale : p.epsilon < physicalSequenceScale j

/-- One fully positive tuple and one actual model satisfying the whole
ordered budget. Later windows and tolerances are evaluated at the earlier
values already chosen in this proof. -/
theorem physicalModel_with_ordered_tolerances
    (hgeometry : GeometryCenter alpha) (T : OrderedPhysicalTolerances) (j : ℕ) :
    ∃ p : Parameters, ∃ R : PhysicalModel alpha p, OrderedPhysicalBounds T j p := by
  classical
  have hr := physicalSequenceScale_pos j
  obtain ⟨U, hU, _, huChoose⟩ := hgeometry.windows
  obtain ⟨u, hu, huB⟩ :=
    exists_between (lt_min hU (lt_min (T.uTol_pos j) hr))
  have huU : u < U := huB.trans_le (min_le_left _ _)
  have huT : u < T.uTol j :=
    (huB.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hur : u < physicalSequenceScale j :=
    (huB.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨H, hH, hetaChoose⟩ := huChoose u hu huU
  obtain ⟨eta, heta, hetaB⟩ :=
    exists_between (lt_min hH (lt_min (T.etaTol_pos j u hu) (mul_pos hu hr)))
  have hetaH : eta < H := hetaB.trans_le (min_le_left _ _)
  have hetaT : eta < T.etaTol j u :=
    (hetaB.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hetaUr : eta < u*physicalSequenceScale j :=
    (hetaB.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hetar : eta/u < physicalSequenceScale j :=
    (div_lt_iff₀ hu).mpr (by simpa only [mul_comm] using hetaUr)
  obtain ⟨Z, hZ, hzetaChoose⟩ := hetaChoose eta heta hetaH
  obtain ⟨zeta, hzeta, hzetaB⟩ :=
    exists_between (lt_min hZ (lt_min (T.zetaTol_pos j u eta hu heta) hr))
  have hzetaZ : zeta < Z := hzetaB.trans_le (min_le_left _ _)
  have hzetaT : zeta < T.zetaTol j u eta :=
    (hzetaB.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hzetar : zeta < physicalSequenceScale j :=
    (hzetaB.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨B, hB, hepsilonChoose⟩ := hzetaChoose zeta hzeta hzetaZ
  obtain ⟨epsilon, hepsilon, hepsilonB⟩ :=
    exists_between (lt_min hB
      (lt_min (T.epsilonTol_pos j u eta zeta hu heta hzeta) hr))
  have hepsilonE : epsilon < B := hepsilonB.trans_le (min_le_left _ _)
  have hepsilonT : epsilon < T.epsilonTol j u eta zeta :=
    (hepsilonB.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hepsilonr : epsilon < physicalSequenceScale j :=
    (hepsilonB.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨R⟩ := hepsilonChoose epsilon hepsilon hepsilonE
  exact ⟨⟨u, eta, zeta, epsilon⟩, R,
    ⟨huT, hetaT, hzetaT, hepsilonT, hur, hetar, hzetar, hepsilonr⟩⟩

/-- A single physical sequence meets arbitrary positive ordered budgets
at every index, with all three required limits proved from the same
tuple-wise choices. No separately chosen geometry is substituted in the
limit fields. -/
theorem physicalSequence_of_geometryCenter_ordered
    (hgeometry : GeometryCenter alpha) (T : OrderedPhysicalTolerances) :
    ∃ Q : PhysicalSequence alpha,
      ∀ j, OrderedPhysicalBounds T j (Q.parameters j) := by
  classical
  choose p R hb using physicalModel_with_ordered_tolerances hgeometry T
  let Q : PhysicalSequence alpha := {
    parameters := p
    model := R
    u_zero := squeeze_zero (fun j => (R j).positive.u_pos.le)
      (fun j => (hb j).u_scale.le) physicalSequenceScale_zero
    eta_over_u_zero := squeeze_zero
      (fun j => div_nonneg (R j).positive.eta_pos.le (R j).positive.u_pos.le)
      (fun j => (hb j).eta_ratio_scale.le) physicalSequenceScale_zero
    epsilon_zero := squeeze_zero (fun j => (R j).positive.epsilon_pos.le)
      (fun j => (hb j).epsilon_scale.le) physicalSequenceScale_zero }
  exact ⟨Q, hb⟩

/-- Bare geometric-sequence existence, with no cap or asymptotic premise. -/
theorem physicalSequence_of_geometryCenter (hgeometry : GeometryCenter alpha) :
    Nonempty (PhysicalSequence alpha) := by
  obtain ⟨Q, _⟩ := physicalSequence_of_geometryCenter_ordered hgeometry
    OrderedPhysicalTolerances.unit
  exact ⟨Q⟩

/-- The optional zeta rate supplied by the ordered constructor is also a
genuine limit; the historical PhysicalSequence record remains unchanged. -/
theorem PhysicalSequence.zeta_zero_of_ordered (Q : PhysicalSequence alpha)
    (T : OrderedPhysicalTolerances)
    (hbounds : ∀ j, OrderedPhysicalBounds T j (Q.parameters j)) :
    Tendsto (fun j => (Q.parameters j).zeta) atTop (𝓝 (0 : ℝ)) :=
  squeeze_zero (fun j => (Q.model j).positive.zeta_pos.le)
    (fun j => (hbounds j).zeta_scale.le) physicalSequenceScale_zero

/-- The literal contact-target bias is bounded before any zeta, epsilon
or physical model is selected. This estimate uses only the earlier u,eta
parameters and the whole interval of contact positions. -/
theorem contactTarget_bias_le_eta (u eta : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (heta : 0 ≤ eta) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |(eta/3)*(11/4-2*(u+(1-u)*t))| ≤ eta := by
  have hq0 : 0 ≤ u+(1-u)*t :=
    add_nonneg hu (mul_nonneg (sub_nonneg.mpr hu') ht.1)
  have hq1 : u+(1-u)*t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hu')
    nlinarith
  have hf0 : 0 ≤ 11/4-2*(u+(1-u)*t) := by linarith
  have hf3 : 11/4-2*(u+(1-u)*t) ≤ 3 := by linarith
  calc
    |(eta/3)*(11/4-2*(u+(1-u)*t))| = (eta/3)*(11/4-2*(u+(1-u)*t)) :=
      abs_of_nonneg (mul_nonneg (div_nonneg heta (by norm_num)) hf0)
    _ ≤ (eta/3)*3 := mul_le_mul_of_nonneg_left hf3 (div_nonneg heta (by norm_num))
    _ = eta := by ring

/-- The ordered eta/u rate pays the exact later contact-bias field. This
is a scalar consequence, not a cap or minimizing-control estimate. -/
theorem OrderedPhysicalBounds.contact_bias
    {T : OrderedPhysicalTolerances} {j : ℕ} {p : Parameters}
    (hbounds : OrderedPhysicalBounds T j p) (R : PhysicalModel alpha p)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |(p.eta/3)*(11/4-2*(p.u+(1-p.u)*t))| ≤ physicalSequenceScale j := by
  have hu : p.u < 1 := by linarith [R.positive.u_lt]
  have heta : p.eta ≤ physicalSequenceScale j := by
    calc
      p.eta ≤ physicalSequenceScale j*p.u :=
        ((div_lt_iff₀ R.positive.u_pos).mp hbounds.eta_ratio_scale).le
      _ ≤ physicalSequenceScale j*1 :=
        mul_le_mul_of_nonneg_left hu.le (physicalSequenceScale_pos j).le
      _ = physicalSequenceScale j := mul_one _
  exact (contactTarget_bias_le_eta p.u p.eta R.positive.u_pos.le hu.le
    R.positive.eta_pos.le t ht).trans heta

end RitzPk.Completion.Planar
