import RitzPk.Completion.Planar.CharacteristicPenalty

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology Classical BigOperators

variable {k : ℕ} {alpha : ℝ}

/-- Arbitrary additional ordered budgets can be intersected with the
actual characteristic budgets. The cap form precedes all of them. -/
theorem physicalCapPreparation_characteristic_exists (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) (T : OrderedPhysicalTolerances) :
    ∃ C : PreparedPhysicalCaps (alpha := alpha) hk, ∃ K : ℕ → ℝ,
      (∀ j, RitzPk.PlanarGeometry.FullSigns alpha (C.sequence.parameters j).u
        (C.sequence.parameters j).eta (C.sequence.parameters j).zeta (C.sequence.parameters j).epsilon) ∧
      (∀ j, (C.sequence.parameters j).epsilon ≤ 1/4) ∧
      (∀ j, OrderedPhysicalBounds T j (C.sequence.parameters j)) ∧
      (∀ j, 1 ≤ K j) ∧
      (∀ j x, coefficientSq ((C.sequence.model j).characteristicMismatch hk
          ((C.sequence.model j).normalizedMinimizer hk x)) ≤
        (K j)^2*((C.sequence.parameters j).eta/(C.sequence.parameters j).u)*stateSq x) ∧
      (∀ j, K j*Real.sqrt ((C.sequence.parameters j).eta/(C.sequence.parameters j).u) ≤
        physicalSequenceScale j) ∧
      (∀ j t, t ∈ Icc (0:ℝ) 1 →
        |((C.sequence.parameters j).eta/3)*(11/4-2*((C.sequence.parameters j).u+
          (1-(C.sequence.parameters j).u)*t))| ≤ physicalSequenceScale j) := by
  classical
  obtain ⟨V,hVs,hV,hprepare⟩ :=
    physicalCapPreparation_fixed_form_exists k hk alpha ha ha' hgeometry strip
  have hconstants (u : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ (0 < u →
      ∀ (p : Parameters), Positive alpha p → p.u=u →
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
          ∀ (q : Parameters), q.u=u → q.eta=p.eta →
          ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
            actionLE (R.normalizedCap hk) V → ∀ x : PlanarState k alpha,
            coefficientSq (R.characteristicMismatch hk (R.normalizedMinimizer hk x)) ≤
              K*(q.eta/u)*stateSq x) := by
    by_cases hu : 0 < u
    · obtain ⟨K,hK,hbound⟩ := characteristicMismatch_eta_uniform hk ha ha' hu V hV
      exact ⟨K,hK,fun _ => hbound⟩
    · exact ⟨1,le_rfl,fun hu' => (hu hu').elim⟩
  choose K hK hKbound using hconstants
  have hthresholds (u eta : ℝ) : ∃ delta : ℝ, 0 < delta ∧
      ∀ (q : Parameters), Positive alpha q → q.u=u → q.eta=eta →
      ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
        actionLE (R.normalizedCap hk) V → ∀ x : PlanarState k alpha,
        coefficientSq (R.characteristicMismatch hk (R.normalizedMinimizer hk x)) ≤
          K u*(q.eta/u)*stateSq x := by
    by_cases hex : ∃ p : Parameters, Positive alpha p ∧ p.u=u ∧ p.eta=eta
    · obtain ⟨p,hp,hpu,hpeta⟩ := hex
      have hu : 0 < u := hpu ▸ hp.u_pos
      obtain ⟨delta,hd,hd6,hbound⟩ := hKbound u hu p hp hpu
      refine ⟨delta,hd,?_⟩
      intro q hq hqu hqeta R he hcap x
      exact hbound q hqu (hqeta.trans hpeta.symm) R he hcap x
    · refine ⟨1,by norm_num,?_⟩
      intro q hq hqu hqeta
      exact (hex ⟨q,hq,hqu,hqeta⟩).elim
  choose delta hdelta hdeltabound using hthresholds
  let T' : OrderedPhysicalTolerances := {
    uTol := T.uTol
    uTol_pos := T.uTol_pos
    etaTol := fun j u => min (T.etaTol j u)
      (characteristicEtaBudget (K u) u (physicalSequenceScale j))
    etaTol_pos := fun j u hu => lt_min (T.etaTol_pos j u hu)
      (characteristicEtaBudget_positive (lt_of_lt_of_le zero_lt_one (hK u)) hu
        (physicalSequenceScale_pos j))
    zetaTol := T.zetaTol
    zetaTol_pos := T.zetaTol_pos
    epsilonTol := fun j u eta zeta => min (T.epsilonTol j u eta zeta) (delta u eta)
    epsilonTol_pos := fun j u eta zeta hu heta hzeta =>
      lt_min (T.epsilonTol_pos j u eta zeta hu heta hzeta) (hdelta u eta) }
  obtain ⟨C,hCV,hsigns,hquarters,hbounds⟩ := hprepare T'
  refine ⟨C,fun j => K (C.sequence.parameters j).u,hsigns,hquarters,?_,?_,?_,?_,?_⟩
  · intro j
    have hb := hbounds j
    exact ⟨hb.u_tol,hb.eta_tol.trans_le (min_le_left _ _),hb.zeta_tol,
      hb.epsilon_tol.trans_le (min_le_left _ _),hb.u_scale,hb.eta_ratio_scale,
      hb.zeta_scale,hb.epsilon_scale⟩
  · intro j
    exact hK _
  · intro j x
    let p := C.sequence.parameters j
    let R := C.sequence.model j
    have hcap : actionLE (R.normalizedCap hk) V := by
      simpa only [R,hCV] using C.cap_le hk j
    have he : p.epsilon ≤ delta p.u p.eta :=
      ((hbounds j).epsilon_tol.trans_le (min_le_right _ _)).le
    have hchar := hdeltabound p.u p.eta p R.positive rfl rfl R he hcap x
    have hK0 : 0 ≤ K p.u := le_trans zero_le_one (hK p.u)
    have hKK : K p.u ≤ (K p.u)^2 := by
      nlinarith [mul_nonneg hK0 (sub_nonneg.mpr (hK p.u))]
    exact hchar.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKK (div_nonneg R.positive.eta_pos.le R.positive.u_pos.le))
      (stateSq_nonneg x))
  · intro j
    let p := C.sequence.parameters j
    let R := C.sequence.model j
    have hbudget : p.eta ≤ characteristicEtaBudget (K p.u) p.u (physicalSequenceScale j) :=
      ((hbounds j).eta_tol.trans_le (min_le_right _ _)).le
    exact characteristicEtaBudget_pays (lt_of_lt_of_le zero_lt_one (hK p.u))
      R.positive.u_pos (physicalSequenceScale_pos j).le R.positive.eta_pos.le hbudget
  · intro j t ht
    exact (hbounds j).contact_bias (C.sequence.model j) t ht

/-- Reindex the actual prepared family without changing its full cap
form, strict margin, models or state variables. -/
def PreparedPhysicalCaps.reindex (hk : 0 < k)
    (C : PreparedPhysicalCaps (alpha := alpha) hk) (sigma : ℕ → ℕ)
    (hsigma : Tendsto sigma atTop atTop) : PreparedPhysicalCaps (alpha := alpha) hk where
  sequence := C.sequence.reindex sigma hsigma
  V := C.V
  symmetric := C.symmetric
  nonnegative := C.nonnegative
  margin := C.margin
  margin_pos := C.margin_pos
  strict_response := fun j z => C.strict_response (sigma j) z

/-- Reciprocal budgets survive any strictly increasing subsequence with
the same target index. This uses the actual index inequality j≤sigma j. -/
theorem physicalSequenceScale_subsequence {sigma : ℕ → ℕ} (hsigma : StrictMono sigma)
    (j : ℕ) : physicalSequenceScale (sigma j) ≤ physicalSequenceScale j := by
  have hindex : ∀ i : ℕ, i ≤ sigma i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hsigma (Nat.lt_succ_self i)))
  unfold physicalSequenceScale
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<(sigma j:ℝ)+1)
    (by positivity : (0:ℝ)<(j:ℝ)+1)).mpr
  have hcast : (j:ℝ) ≤ (sigma j:ℝ) := by exact_mod_cast hindex j
  linarith

/-- A whole cap matrix converges on one actual family already satisfying
both all-index rates. This is a proved part of PhysicalAsymptotics, with
its remaining optimizing-control/lower/recovery fields kept separate. -/
theorem physicalCapPreparation_characteristic_limit_exists (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) :
    ∃ C : PreparedPhysicalCaps (alpha := alpha) hk,
    ∃ P : RealAction (PlanarState k alpha), ∃ K : ℕ → ℝ,
      (∀ j, RitzPk.PlanarGeometry.FullSigns alpha (C.sequence.parameters j).u
        (C.sequence.parameters j).eta (C.sequence.parameters j).zeta (C.sequence.parameters j).epsilon) ∧
      (∀ j, (C.sequence.parameters j).epsilon ≤ 1/4) ∧
      actionSymmetric P ∧ actionPSD P ∧ actionLE P C.V ∧
      (∀ x y, Tendsto (fun j => (C.sequence.model j).normalizedCap hk x y)
        atTop (𝓝 (P x y))) ∧
      (∀ j, 1 ≤ K j) ∧
      (∀ j x, coefficientSq ((C.sequence.model j).characteristicMismatch hk
          ((C.sequence.model j).normalizedMinimizer hk x)) ≤
        (K j)^2*((C.sequence.parameters j).eta/(C.sequence.parameters j).u)*stateSq x) ∧
      (∀ j, K j*Real.sqrt ((C.sequence.parameters j).eta/(C.sequence.parameters j).u) ≤
        physicalSequenceScale j) ∧
      (∀ j t, t ∈ Icc (0:ℝ) 1 →
        |((C.sequence.parameters j).eta/3)*(11/4-2*((C.sequence.parameters j).u+
          (1-(C.sequence.parameters j).u)*t))| ≤ physicalSequenceScale j) := by
  obtain ⟨C,K,hsigns,hquarters,hbounds,hK,hchar,hpay,hcontact⟩ :=
    physicalCapPreparation_characteristic_exists hk ha ha' hgeometry strip OrderedPhysicalTolerances.unit
  obtain ⟨sigma,hsigma,P,hPs,hP,hPV,hconv⟩ := C.cap_subsequence hk
  refine ⟨C.reindex hk sigma hsigma.tendsto_atTop,P,fun j => K (sigma j),
    (fun j => hsigns (sigma j)),(fun j => hquarters (sigma j)),hPs,hP,hPV,hconv,?_,?_,?_,?_⟩
  · intro j
    exact hK (sigma j)
  · intro j x
    exact hchar (sigma j) x
  · intro j
    exact (hpay (sigma j)).trans (physicalSequenceScale_subsequence hsigma j)
  · intro j t ht
    exact (hcontact (sigma j) t ht).trans (physicalSequenceScale_subsequence hsigma j)

end RitzPk.Completion.Planar
