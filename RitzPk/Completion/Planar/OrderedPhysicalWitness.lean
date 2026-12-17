import RitzPk.Completion.Planar.PhysicalSequences
import RitzPk.Completion.Planar.SignedGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open Filter

variable {alpha : ℝ}

/-- The literal index of each retained tuple in its ordered construction.
No monotonicity of the user's tolerance functions is assumed. -/
structure OrderedPhysicalWitness (T : OrderedPhysicalTolerances)
    (Q : PhysicalSequence alpha) where
  sourceIndex : ℕ → ℕ
  sourceIndex_strict : StrictMono sourceIndex
  bounds : ∀ j, OrderedPhysicalBounds T (sourceIndex j) (Q.parameters j)
  fullSigns : ∀ j, RitzPk.PlanarGeometry.FullSigns alpha (Q.parameters j).u
    (Q.parameters j).eta (Q.parameters j).zeta (Q.parameters j).epsilon
  epsilon_quarter : ∀ j, (Q.parameters j).epsilon ≤ 1/4

/-- Actual all-index cap certificates are installed without changing any
model or parameter. This is used immediately after the original ordered
physical constructor, before either compactness subsequence. -/
def OrderedPhysicalWitness.ofBounds {T : OrderedPhysicalTolerances}
    {Q : PhysicalSequence alpha}
    (hb : ∀ j, OrderedPhysicalBounds T j (Q.parameters j))
    (hs : ∀ j, RitzPk.PlanarGeometry.FullSigns alpha (Q.parameters j).u
      (Q.parameters j).eta (Q.parameters j).zeta (Q.parameters j).epsilon)
    (he : ∀ j, (Q.parameters j).epsilon ≤ 1/4) : OrderedPhysicalWitness T Q where
  sourceIndex := id
  sourceIndex_strict := strictMono_id
  bounds := hb
  fullSigns := hs
  epsilon_quarter := he

/-- Preserve the SAME sign and budget witnesses through an actual
strictly increasing subsequence. The source index records its provenance. -/
def OrderedPhysicalWitness.reindex {T : OrderedPhysicalTolerances}
    {Q : PhysicalSequence alpha} (W : OrderedPhysicalWitness T Q)
    (sigma : ℕ → ℕ) (hsigma : StrictMono sigma) :
    OrderedPhysicalWitness T (Q.reindex sigma hsigma.tendsto_atTop) where
  sourceIndex := W.sourceIndex ∘ sigma
  sourceIndex_strict := W.sourceIndex_strict.comp hsigma
  bounds := fun j => W.bounds (sigma j)
  fullSigns := fun j => W.fullSigns (sigma j)
  epsilon_quarter := fun j => W.epsilon_quarter (sigma j)

theorem OrderedPhysicalWitness.sourceIndex_ge {T : OrderedPhysicalTolerances}
    {Q : PhysicalSequence alpha} (W : OrderedPhysicalWitness T Q) (j : ℕ) :
    j ≤ W.sourceIndex j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    exact Nat.succ_le_of_lt
      (lt_of_le_of_lt ih (W.sourceIndex_strict (Nat.lt_succ_self j)))

/-- Reciprocal budgets improve under either retained strict subsequence.
Only these monotone universal budgets are rebased at the public index;
the arbitrary user tolerance remains at its recorded source index. -/
theorem OrderedPhysicalWitness.current_scale_bounds {T : OrderedPhysicalTolerances}
    {Q : PhysicalSequence alpha} (W : OrderedPhysicalWitness T Q) (j : ℕ) :
    (Q.parameters j).u < physicalSequenceScale j ∧
    (Q.parameters j).eta/(Q.parameters j).u < physicalSequenceScale j ∧
    (Q.parameters j).zeta < physicalSequenceScale j ∧
    (Q.parameters j).epsilon < physicalSequenceScale j := by
  have hscale : physicalSequenceScale (W.sourceIndex j) ≤ physicalSequenceScale j := by
    unfold physicalSequenceScale
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<(W.sourceIndex j:ℝ)+1)
      (by positivity : (0:ℝ)<(j:ℝ)+1)).mpr
    have hcast : (j:ℝ) ≤ (W.sourceIndex j:ℝ) := by exact_mod_cast W.sourceIndex_ge j
    linarith
  exact ⟨(W.bounds j).u_scale.trans_le hscale,
    (W.bounds j).eta_ratio_scale.trans_le hscale,
    (W.bounds j).zeta_scale.trans_le hscale,(W.bounds j).epsilon_scale.trans_le hscale⟩

/-- An earlier positive strip width gives a positive final-width budget.
The construction also intersects every existing cap, control and trial
budget, so this does not replace any of the preceding estimates. -/
def sourceRowPhysicalTolerances : OrderedPhysicalTolerances where
  uTol := fun _ => 1
  uTol_pos := fun _ => zero_lt_one
  etaTol := fun _ _ => 1
  etaTol_pos := fun _ _ _ => zero_lt_one
  zetaTol := fun _ _ _ => 1
  zetaTol_pos := fun _ _ _ _ _ => zero_lt_one
  epsilonTol := fun _ u _ _ => Real.sqrt u
  epsilonTol_pos := fun _ u _ _ hu _ _ => Real.sqrt_pos.2 hu

/-- The relative width bound survives both physical subsequences because
it is imposed on the actual tuple and is independent of its public label. -/
theorem OrderedPhysicalWitness.epsilon_lt_sqrt_u
    {Q : PhysicalSequence alpha} (W : OrderedPhysicalWitness sourceRowPhysicalTolerances Q)
    (j : ℕ) : (Q.parameters j).epsilon < Real.sqrt (Q.parameters j).u :=
  (W.bounds j).epsilon_tol

end RitzPk.Completion.Planar
