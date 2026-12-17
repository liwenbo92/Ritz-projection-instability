import RitzPk.Completion.Core.PersistentFixedClock
import RitzPk.Completion.Public.RegularPhysicalTransport
import RitzPk.Completion.Public.PolynomialNormalizedImage

/-!
# Quantitative assembly and canonical charts for moving exact meshes

A fresh certificate lives on each actual post-insertion mesh. The
scale calculation needs only mesh extrema and the source energy there.
Reference normalization acts by two inverse affine substitutions,
which identify the full physical trial stages at the same index.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set MeasureTheory Filter
open RitzPk.Completion.PersistentFixed
open PolynomialHistory.NodalImage (normal toRaw)
open scoped Topology ENNReal Distributions Classical

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The schedule and constants of the fixed construction still apply.
The geometric nesting information for this branch is carried separately
by restrictions through the ambient changes in `Stages`. -/
structure MovingHistory (k : ℕ) (C : Constants Ω) (level : ℕ → ℕ) where
  mesh : ℕ → MappedMesh Ω
  shape : ∀ J, (mesh J).ShapeBound C.shape
  minimum : ∀ J, C.a * dyadic (level J) * C.rho^J ≤ (mesh J).minDiameter
  maximum : ∀ J, (mesh J).maxDiameter ≤ C.b * dyadic (level J)
  certificate : ∀ J, SignedStageCertificate ((mesh J).pkStage k) C.support
    (C.signal * C.gamma^J) C.reaction
  positive : ∀ J x, 0 ≤ (certificate J).input x
  energySquared : ∀ J, ‖H01_gradient Ω (H01_test Ω (certificate J).input)‖^2 ≤
    C.energy^2 * (dyadic (level J))^(d-2) * C.beta^J

namespace MovingHistory
variable {C : Constants Ω} {Λ ν : ℝ} {start : ℕ}

theorem energy_decay (W : Clock C Λ ν start) (H : MovingHistory k C W.level)
    (hd3 : 3 ≤ d) (J : ℕ) :
    ‖H01_gradient Ω (H01_test Ω (H.certificate J).input)‖ ≤ C.energy * (1/2 : ℝ)^J := by
  apply energy_norm_finish _ C.energy (norm_nonneg _) C.energy_nonneg J
  have hdy : dyadic (W.level J) ≤ 1 := by
    unfold dyadic
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hp : (dyadic (W.level J))^(d-2) ≤ dyadic (W.level J) := by
    simpa only [pow_one] using pow_le_pow_of_le_one
      (dyadic_pos (W.level J)).le hdy (by omega : 1 ≤ d-2)
  apply (H.energySquared J).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hp (pow_nonneg C.beta_nonneg _)).trans (W.energyBudget J))
    (sq_nonneg _)

/-- The stage index is the source depth. Only the refinement level is
selected by the clock. The same sequence serves every logarithmic power. -/
theorem strongFamily (W : Clock C Λ ν start) (H : MovingHistory k C W.level)
    (hd : 2 ≤ d) (ell : ℝ) (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ F : StrongFamily Ω k hd .nonnegative C.structural ell Λ ν,
      ∀ J, F.stage J = .mapped Ω (H.mesh J) := by
  obtain ⟨L,hL,hstage,hfine⟩ := linearLevel_mesh_finish C.a_pos C.a_le_one C.b_pos
    C.rho_pos C.rho_lt_one hΛ hν W.admissibleStart W.offset W.slope W.offset_ready
    W.slope_ge_two W.small W.threshold
    (fun J => (H.mesh J).minDiameter) (fun J => (H.mesh J).maxDiameter)
    (fun J _ => ⟨(H.mesh J).minDiameter_le_maxDiameter,H.minimum J,H.maximum J⟩)
  have hL' := add_pos_of_pos_of_nonneg hL (abs_nonneg (Real.log ell))
  have hlog (J : ℕ) (hJ : 1 ≤ J) :
      logScale ell (H.mesh J).minDiameter ≤ (L + |Real.log ell|) * (1 + (J : ℝ)) :=
    logScale_change_unit _ ell L J (hstage J hJ).1 hell (hstage J hJ).2.2
  have hg (J : ℕ) : C.structural.signal * C.structural.growth^J ≤
      ((H.certificate J).output hd).toReal := by
    change (C.signal / C.reaction) * C.gamma^J ≤ _
    rw [div_mul_eq_mul_div]
    exact ((H.certificate J).output_bound hd C.reaction_pos).2
  let F : StrongFamily Ω k hd .nonnegative C.structural ell Λ ν := {
    stage J := .mapped Ω (H.mesh J)
    inner _ := le_refl Ω
    source J := (H.certificate J).input
    sourceSupport J := (H.certificate J).support
    supportInside _ := C.inside
    sourceSign _ := H.positive
    sourceUnit J := (H.certificate J).unit
    shape := H.shape
    minimumPos J hJ := (hstage J hJ).1
    grading J hJ := (hstage J hJ).2.1
    maximumTendsToZero := hfine
    logConstant := L + |Real.log ell|
    logConstant_pos := hL'
    linearLog := hlog
    growth J _ := hg J
    energy hd3 J _ := energy_decay W H hd3 J
    allLogPowers := by
      intro p hp
      have ht := same_sequence_polylog (γ := C.structural.growth)
        (c := C.structural.signal) (B := L + |Real.log ell|)
        (hMin := fun J => (H.mesh J).minDiameter / ell) (inputNorm := fun _ => 1)
        (outputNorm := fun J => ((H.certificate J).output hd).toReal)
        C.structural.growth_gt_one C.structural.signal_pos hL'
        (fun _ _ => rfl) hlog (fun J _ => hg J) p hp
      simpa only [logScale,mul_one] using! ht.1 }
  exact ⟨F, fun _ => rfl⟩

end MovingHistory

/-- Both inverse-coordinate identities are literal on each physical
cell. Equality holds on the intrinsic H01 intersection in every degree. -/
theorem normal_space_eq (M : MappedMesh Ω) (k : ℕ) :
    (M.pkStage k).V = ((normal M).pkStage k).V := by
  let S : MappedSubdivision (fun _ => k) M.T (fun _ => k) (normal M).T := {
    parent i := i
    reference i := (toRaw M i).toAffineMap
    subset _ := Set.Subset.refl _
    coordinate i x _ := ((toRaw M i).apply_symm_apply ((M.T i).inverse x)).symm
    degree _ := le_rfl }
  let T : MappedSubdivision (fun _ => k) (normal M).T (fun _ => k) M.T := {
    parent i := i
    reference i := (toRaw M i).symm.toAffineMap
    subset _ := Set.Subset.refl _
    coordinate _ _ _ := rfl
    degree _ := le_rfl }
  exact le_antisymm (S.fullSpace_le Ω) (T.fullSpace_le Ω)

private theorem trial_eq {V W : Submodule ℝ (H01 Ω)} (he : V = W)
    (b : Bornology.IsBounded (Ω : Set (E d)))
    (hv : FiniteDimensional ℝ V) (hw : FiniteDimensional ℝ W)
    (sv : ∀ v : V, physicalEssentialSup Ω v ≠ ⊤)
    (sw : ∀ w : W, physicalEssentialSup Ω w ≠ ⊤) :
    (⟨Ω,b,V,hv,sv⟩ : TrialStage d) = ⟨Ω,b,W,hw,sw⟩ := by
  subst W
  rfl

theorem normal_trial_eq (M : MappedMesh Ω) (k : ℕ) :
    M.pkStage k = (normal M).pkStage k :=
  trial_eq (normal_space_eq M k) M.bounded (M.pkStage k).finite
    ((normal M).pkStage k).finite (M.pkStage k).supFinite ((normal M).pkStage k).supFinite

/-- Eliminate the dependent trial equality only once. In particular the
transported test function is equal pointwise on ambient Euclidean space. -/
private theorem same_source {T U : PhysicalStage d k} (hd : 2 ≤ d)
    (he : T.trial = U.trial) (w : TestFunction T.trial.D ℝ ⊤) :
    ∃ u : TestFunction U.trial.D ℝ ⊤,
      (u : E d → ℝ) = (w : E d → ℝ) ∧
      U.sourceNorm u = T.sourceNorm w ∧ U.output hd u = T.output hd w ∧
      ‖H01_gradient U.trial.D (H01_test _ u)‖ = ‖H01_gradient T.trial.D (H01_test _ w)‖ := by
  unfold PhysicalStage.sourceNorm PhysicalStage.output
  rw [← he]
  exact ⟨w,rfl,rfl,rfl,rfl⟩

variable {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν A b : ℝ}
  {R : FixedRealization Ω} {m : ℕ} {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}

/-- Complete the family on the normalized physical meshes. No Ritz
identity between successive *moving* stages is invoked. -/
theorem Stages.normalStrong (Q : Stages R m F A b) :
    ∃ U : StrongFamily Ω k hd .nonnegative C ell Λ ν,
      ∀ J, U.stage J = .mapped Ω (normal (Q.mesh J)) := by
  let P : ℕ → PhysicalStage d k := fun J => .mapped Ω (normal (Q.mesh J))
  have ht (J : ℕ) : (F.stage J).trial = (P J).trial := by
    rw [Q.stage J]
    exact normal_trial_eq (Q.mesh J) k
  have hmin (J : ℕ) : (P J).minimum = (F.stage J).minimum :=
    by rw [Q.stage J]; rfl
  have hmax (J : ℕ) : (P J).maximum = (F.stage J).maximum :=
    by rw [Q.stage J]; rfl
  choose u hu using fun J => same_source hd (ht J) (F.source J)
  let U : StrongFamily Ω k hd .nonnegative C ell Λ ν := {
    stage := P
    inner _ := le_refl Ω
    source := u
    sourceSupport J := by
      rw [(hu J).1]
      exact F.sourceSupport J
    supportInside _ := C.inside
    sourceSign hs J x := (F.sourceSign hs J x).trans_eq (congrFun (hu J).1 x).symm
    sourceUnit J := (hu J).2.1.trans (F.sourceUnit J)
    shape J := by
      have hs := F.shape J
      rw [Q.stage J] at hs
      exact hs
    minimumPos J hJ := by rw [hmin J]; exact F.minimumPos J hJ
    grading J hJ := by rw [hmin J,hmax J]; exact F.grading J hJ
    maximumTendsToZero := F.maximumTendsToZero.congr' (Eventually.of_forall fun J => (hmax J).symm)
    logConstant := F.logConstant
    logConstant_pos := F.logConstant_pos
    linearLog J hJ := by rw [hmin J]; exact F.linearLog J hJ
    growth J hJ := by rw [(hu J).2.2.1]; exact F.growth J hJ
    energy hd3 J hJ := by rw [(hu J).2.2.2]; exact F.energy hd3 J hJ
    allLogPowers := by
      intro p hp
      apply (F.allLogPowers p hp).congr'
      filter_upwards [] with J
      rw [(hu J).2.2.1,hmin J] }
  exact ⟨U, fun _ => rfl⟩

end RitzPk.Completion.Public.RegularPhysical
