import RitzPk.Completion.Core.CoordinateNecessityMollification
import RitzPk.Completion.Core.FiniteFrameMoments
import RitzPk.Completion.Core.PolynomialNodalBounds

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

namespace RitzPk.Completion.CoordinateNecessity
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set MeasureTheory Metric Filter
open scoped Classical BigOperators NNReal ENNReal Topology

variable {d k : ℕ}

private theorem gauge_subspace_finite {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (U : Submodule ℝ V) : FiniteDimensional ℝ U := by
  infer_instance

/-- Actual full-polynomial gradient L2 inverse inequality on a fixed
full-dimensional compact body.  The proof uses the genuine positive
one-cell energy on the quotient by one constant. -/
theorem exists_polynomial_gradient_energy_bound
    (S : Set (E d)) (hS : IsCompact S) (hne : (interior S).Nonempty)
    (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : totalDegreeSpace d k, ∀ x ∈ S,
      ‖fderiv ℝ p.val x‖ ≤ C*Real.sqrt (∫ z in S, ‖fderiv ℝ p.val z‖^2) := by
  let degree : Unit → ℕ := fun _ => k
  let cells : Unit → Set (E d) := fun _ => S
  letI := matchedLocalPk_finiteDimensional degree cells
  letI : FiniteDimensional ℝ (fieldGauge degree cells Unit.unit (0 : E d)) :=
    gauge_subspace_finite (V := matchedLocalPk degree cells) _
  have hc (i : Unit) : IsCompact (cells i) := hS
  have hn (i : Unit) : (interior (cells i)).Nonempty := hne
  have hconn (i j : Unit) : Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ cells i ∧ x ∈ cells j) i j := by
    cases i
    cases j
    exact Relation.ReflTransGen.refl
  let A := gaugeEnergy degree cells hc Unit.unit (0 : E d)
  have hA : actionPositive A :=
    gaugeEnergy_positive degree cells hc hn hconn Unit.unit 0
  have hs : actionSymmetric A := by
    intro u v
    exact matchedEnergy_symm u.val v.val
  obtain ⟨C,hC,hbound⟩ := gaugeGradient_compact_bound Unit.unit (0 : E d)
    A hA hs hc (fun _ => hne.mono interior_subset)
  refine ⟨C,hC,?_⟩
  intro p x hx
  let P : matchedLocalPk degree cells := ⟨fun _ => p,by intro i j z hi hj; rfl⟩
  let u : fieldGauge degree cells Unit.unit (0 : E d) :=
    gaugeSplit degree cells Unit.unit 0 P
  have hg (i : Unit) (z : E d) :
      gradient (u.val.val i).val z = gradient p.val z := by
    change gradient (fun y => p.val y-p.val 0) z = gradient p.val z
    unfold gradient
    rw [fderiv_sub_const (p.val 0)]
  have henergy : A u u = ∫ z in S, ‖fderiv ℝ p.val z‖^2 := by
    change (∑ i : Unit, ∫ z in cells i,
      inner ℝ (gradient (u.val.val i).val z) (gradient (u.val.val i).val z)) = _
    simp only [hg]
    simp only [real_inner_self_eq_norm_sq,gradient,LinearIsometryEquiv.norm_map,cells]
    simp
  have h := hbound u Unit.unit x hx
  rw [hg,henergy] at h
  simpa only [gradient,LinearIsometryEquiv.norm_map] using h

/-- The same complete degree-k cardinal family is uniformly bounded
on its one fixed reference hull.  This constant never counts mesh cells. -/
theorem exists_full_lattice_derivative_bound
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : BaryIndex d k → ℝ, ∀ B : ℝ,
      0 ≤ B → (∀ a, |c a| ≤ B) → ∀ x ∈ affineBasisHull b,
        ‖fderiv ℝ (latticeLift b c).val x‖ ≤ C*B := by
  have hS := affineBasisHull_isCompact b
  have hne := (affineBasisHull_interior_nonempty b).mono interior_subset
  obtain ⟨A,hA,hbound⟩ := finiteContinuousFamily_compact_bound
    (fun a : BaryIndex d k => fderiv ℝ (latticeCardinal b a).val)
    (fun a => (totalDegree_contDiff (latticeCardinal b a).property).continuous_fderiv (by simp)) (affineBasisHull b) hS hne
  let C : ℝ := max 1 ((Fintype.card (BaryIndex d k) : ℝ)*A)
  refine ⟨C,le_max_left _ _,?_⟩
  intro c B hB hc x hx
  rw [PolynomialNodal.latticeLift_fderiv]
  calc
    _ ≤ ∑ a : BaryIndex d k, ‖c a • fderiv ℝ (latticeCardinal b a).val x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : BaryIndex d k, B*A := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hc a) (hbound a x hx) (norm_nonneg _) hB
    _ = ((Fintype.card (BaryIndex d k) : ℝ)*A)*B := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring
    _ ≤ C*B := mul_le_mul_of_nonneg_right (le_max_right _ _) hB

/-- Literal full lattice interpolation on the fixed reference simplex. -/
def referenceInterpolant (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (k : ℕ) (f : E d → ℝ) : totalDegreeSpace d k :=
  latticeLift b (fun a : BaryIndex d k => f (latticeNode b a))

/-- The squared gradient error uses the actual scalar residual. -/
def referenceResidualEnergy (S : Set (E d)) (f : E d → ℝ)
    (p : totalDegreeSpace d k) : ℝ :=
  ∫ x in S, ‖fderiv ℝ (fun y => f y-p.val y) x‖^2

theorem referenceResidualEnergy_nonneg (S : Set (E d)) (f : E d → ℝ)
    (p : totalDegreeSpace d k) : 0 ≤ referenceResidualEnergy S f p :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem polynomial_lipschitzOn_compact_convex
    (S : Set (E d)) (hS : IsCompact S) (hconv : Convex ℝ S)
    (p : totalDegreeSpace d k) : ∃ L : ℝ≥0, LipschitzOnWith L p.val S := by
  have hp := totalDegree_contDiff p.property
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn
    (hp.continuous_fderiv (by simp)).continuousOn
  let L : ℝ≥0 := ⟨max 0 B,le_max_left _ _⟩
  refine ⟨L,hconv.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hp.differentiable (by simp) x) ?_⟩
  intro x hx
  exact (hB x hx).trans (le_max_right _ _)

private theorem norm_sub_sq_le_twice {X : Type*} [NormedAddCommGroup X] (x y : X) :
    ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (norm_sub_le x y)
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

theorem referenceResidualEnergy_integrable
    (S : Set (E d)) (hS : IsCompact S) (hconv : Convex ℝ S)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f S)
    (p : totalDegreeSpace d k) :
    IntegrableOn (fun x => ‖fderiv ℝ (fun y => f y-p.val y) x‖^2) S volume := by
  obtain ⟨P,hP⟩ := polynomial_lipschitzOn_compact_convex S hS hconv p
  exact local_lipschitz_derivative_sq_integrableOn hS hconv (hf.sub hP)

/-- The two actual derivative integrals bound their residual.  The
subtraction identity is used only on the actual AE differentiability
set, including when f has only local Lipschitz regularity. -/
theorem referenceResidualEnergy_triangle_bound
    (S : Set (E d)) (hS : IsCompact S) (hconv : Convex ℝ S)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f S)
    (p : totalDegreeSpace d k) :
    referenceResidualEnergy S f p ≤
      2*(∫ x in S, ‖fderiv ℝ f x‖^2)+2*(∫ x in S, ‖fderiv ℝ p.val x‖^2) := by
  have hfi := local_lipschitz_derivative_sq_integrableOn hS hconv hf
  have hpi : IntegrableOn (fun x => ‖fderiv ℝ p.val x‖^2) S volume :=
    (((totalDegree_contDiff p.property).continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact hS
  have hri := referenceResidualEnergy_integrable S hS hconv hf p
  calc
    _ ≤ ∫ x in S, 2*‖fderiv ℝ f x‖^2+2*‖fderiv ℝ p.val x‖^2 := by
      apply integral_mono_ae hri ((hfi.const_mul 2).add (hpi.const_mul 2))
      filter_upwards [local_lipschitz_ae_differentiableAt hconv hf] with x hx
      rw [fderiv_fun_sub hx ((totalDegree_contDiff p.property).differentiable (by simp) x)]
      exact norm_sub_sq_le_twice _ _
    _ = _ := by
      rw [integral_add (hfi.const_mul 2) (hpi.const_mul 2),integral_const_mul,
        integral_const_mul]

theorem local_lipschitz_derivative_energy_bound
    (S : Set (E d)) (hS : IsCompact S) (hconv : Convex ℝ S)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f S) :
    (∫ x in S, ‖fderiv ℝ f x‖^2) ≤ (L : ℝ)^2*(volume S).toReal := by
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS.measure_lt_top⟩
  calc
    _ ≤ ∫ _x in S, (L : ℝ)^2 := by
      apply integral_mono_ae (local_lipschitz_derivative_sq_integrableOn hS hconv hf)
        (integrable_const _)
      filter_upwards [local_lipschitz_derivative_norm_bound hconv hf] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = _ := by simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]

/-- An approximating full polynomial with small residual energy has
bounded actual gradient energy.  No gradient projection is assumed. -/
theorem polynomial_energy_le_residual
    (S : Set (E d)) (hS : IsCompact S) (hconv : Convex ℝ S)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f S)
    (p : totalDegreeSpace d k) :
    (∫ x in S, ‖fderiv ℝ p.val x‖^2) ≤
      2*referenceResidualEnergy S f p+2*(L : ℝ)^2*(volume S).toReal := by
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS.measure_lt_top⟩
  have hpi : IntegrableOn (fun x => ‖fderiv ℝ p.val x‖^2) S volume :=
    (((totalDegree_contDiff p.property).continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact hS
  have hri := referenceResidualEnergy_integrable S hS hconv hf p
  calc
    _ ≤ ∫ x in S, 2*‖fderiv ℝ (fun y => f y-p.val y) x‖^2+2*(L : ℝ)^2 := by
      apply integral_mono_ae hpi ((hri.const_mul 2).add (integrable_const _))
      filter_upwards [local_lipschitz_ae_differentiableAt hconv hf,
        local_lipschitz_derivative_norm_bound hconv hf] with x hdiff hcap
      have he : fderiv ℝ p.val x = fderiv ℝ f x-
          fderiv ℝ (fun y => f y-p.val y) x := by
        rw [fderiv_fun_sub hdiff ((totalDegree_contDiff p.property).differentiable (by simp) x)]
        abel
      calc
        _ ≤ 2*‖fderiv ℝ f x‖^2+
            2*‖fderiv ℝ (fun y => f y-p.val y) x‖^2 := by
          conv_lhs => rw [he]
          exact norm_sub_sq_le_twice _ _
        _ ≤ _ := by
          have hs := pow_le_pow_left₀ (norm_nonneg _) hcap 2
          simp only [Pi.add_apply]
          linarith
    _ = _ := by
      rw [integral_add (hri.const_mul 2) (integrable_const _),integral_const_mul]
      simp only [referenceResidualEnergy,integral_const,Measure.real,
        Measure.restrict_apply_univ,smul_eq_mul]
      ring

theorem polynomial_derivative_energy_bound_of_cap
    (S : Set (E d)) (hS : IsCompact S) (p : totalDegreeSpace d k)
    (A : ℝ) (hA : 0 ≤ A) (hcap : ∀ x ∈ S, ‖fderiv ℝ p.val x‖ ≤ A) :
    (∫ x in S, ‖fderiv ℝ p.val x‖^2) ≤ A^2*(volume S).toReal := by
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS.measure_lt_top⟩
  have hpi : IntegrableOn (fun x => ‖fderiv ℝ p.val x‖^2) S volume :=
    (((totalDegree_contDiff p.property).continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact hS
  calc
    _ ≤ ∫ _x in S, A^2 := by
      apply integral_mono_ae hpi (integrable_const _)
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) (hcap x hx) 2
    _ = _ := by simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]

/-- Exact reproduction removes the entire competitor, not merely its
affine part.  The higher-degree face and bubble coefficients remain. -/
theorem referenceInterpolant_sub_polynomial
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (f : E d → ℝ) (p : totalDegreeSpace d k) :
    referenceInterpolant b k (fun x => f x-p.val x) = referenceInterpolant b k f-p := by
  change latticeLift b ((fun a : BaryIndex d k => f (latticeNode b a))-
    latticeEval b p) = _
  rw [map_sub,lattice_reproduce b hk p]
  rfl

/-- A fixed Lipschitz cap gives a uniform full-lattice gradient cap
after subtracting a single actual point value. -/
theorem referenceInterpolant_gradient_bound
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (J : ℝ) (hJ : 1 ≤ J)
    (hbound : ∀ c : BaryIndex d k → ℝ, ∀ B : ℝ,
      0 ≤ B → (∀ a, |c a| ≤ B) → ∀ x ∈ affineBasisHull b,
        ‖fderiv ℝ (latticeLift b c).val x‖ ≤ J*B)
    {L : ℝ≥0} {f : E d → ℝ}
    (hf : LipschitzOnWith L f (affineBasisHull b))
    (x : E d) (hx : x ∈ affineBasisHull b) :
    ‖fderiv ℝ (referenceInterpolant b k f).val x‖ ≤
      J*((L : ℝ)*Metric.diam (affineBasisHull b)) := by
  obtain ⟨c,hc⟩ := (affineBasisHull_interior_nonempty b).mono interior_subset
  rw [referenceInterpolant,PolynomialNodal.latticeLift_fderiv_sub_constant b hk _ (f c)]
  apply hbound _ _ (mul_nonneg L.coe_nonneg Metric.diam_nonneg) _ x hx
  intro a
  have ha := latticeNode_mem b hk a
  have hlip := hf.dist_le_mul (latticeNode b a) ha c hc
  rw [Real.dist_eq] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem (affineBasisHull_isCompact b).isBounded ha hc)
    L.coe_nonneg)

/-- An actual residual with a fixed Lipschitz cap has small full
interpolant derivative when its actual squared gradient error is small.
Every boundary and interior lattice node is controlled by the same
closed-body oscillation theorem. -/
theorem exists_referenceInterpolant_derivative_energy_control
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (L : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : E d → ℝ,
      LipschitzOnWith L f (affineBasisHull b) →
      ∀ x ∈ affineBasisHull b,
        ‖fderiv ℝ (referenceInterpolant b k f).val x‖ ≤
          ε+C*(∫ z in affineBasisHull b, ‖fderiv ℝ f z‖^2) := by
  obtain ⟨J,hJ,hJbound⟩ := exists_full_lattice_derivative_bound b k
  have hJpos : 0 < J := lt_of_lt_of_le (by norm_num) hJ
  obtain ⟨A,hA,hAbound⟩ := exists_local_lipschitz_oscillation_energy_control
    (affineBasisHull b) (affineBasisHull_isCompact b) (convex_convexHull ℝ _)
    (affineBasisHull_interior_nonempty b) L (ε/J) (div_pos hε hJpos)
  refine ⟨max 1 (J*A),le_max_left _ _,?_⟩
  intro f hf x hx
  obtain ⟨c,hc⟩ := (affineBasisHull_interior_nonempty b).mono interior_subset
  have henergy : 0 ≤ ∫ z in affineBasisHull b, ‖fderiv ℝ f z‖^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [referenceInterpolant,PolynomialNodal.latticeLift_fderiv_sub_constant b hk _ (f c)]
  have h := hJbound (fun a => f (latticeNode b a)-f c)
    (ε/J+A*(∫ z in affineBasisHull b, ‖fderiv ℝ f z‖^2))
    (by positivity) (fun a => hAbound f hf _ (latticeNode_mem b hk a) c hc) x hx
  calc
    _ ≤ J*(ε/J+A*(∫ z in affineBasisHull b, ‖fderiv ℝ f z‖^2)) := h
    _ = ε+(J*A)*(∫ z in affineBasisHull b, ‖fderiv ℝ f z‖^2) := by
      field_simp [hJpos.ne']
    _ ≤ ε+max 1 (J*A)*(∫ z in affineBasisHull b, ‖fderiv ℝ f z‖^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) henergy)

/-- The actual full interpolation error is controlled by every full
degree-k competitor, with an arbitrary fixed error allowance chosen
first.  This is the reference-simplex necessity lemma.  It is valid
under a fixed Lipschitz cap on the geometric input, without assuming
stability of interpolation on arbitrary H1 functions. -/
theorem exists_reference_interpolation_error_control
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (L : ℝ≥0) (τ : ℝ) (hτ : 0 < τ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : E d → ℝ,
      LipschitzOnWith L f (affineBasisHull b) →
      ∀ p : totalDegreeSpace d k,
        referenceResidualEnergy (affineBasisHull b) f (referenceInterpolant b k f) ≤
          τ+C*referenceResidualEnergy (affineBasisHull b) f p := by
  let S := affineBasisHull b
  have hS : IsCompact S := affineBasisHull_isCompact b
  have hconv : Convex ℝ S := convex_convexHull ℝ _
  have hne : (interior S).Nonempty := affineBasisHull_interior_nonempty b
  let m : ℝ := (volume S).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  obtain ⟨P,hP,hPbound⟩ := exists_polynomial_gradient_energy_bound S hS hne k
  have hP0 : 0 ≤ P := (by norm_num : (0 : ℝ) ≤ 1).trans hP
  let B : ℝ := P*Real.sqrt (2+2*(L : ℝ)^2*m)
  have hB : 0 ≤ B := mul_nonneg hP0 (Real.sqrt_nonneg _)
  let K : ℝ≥0 := L+⟨B,hB⟩
  let δ : ℝ := min 1 (τ/(4*(m+1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδbudget : 4*m*δ^2 ≤ τ := by
    have hsmall : δ*(4*(m+1)) ≤ τ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hsq : δ^2 ≤ δ := by nlinarith
    calc
      4*m*δ^2 ≤ 4*m*δ := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ δ*(4*(m+1)) := by nlinarith
      _ ≤ τ := hsmall
  obtain ⟨A,hA,hAbound⟩ :=
    exists_referenceInterpolant_derivative_energy_control b hk K δ hδ
  have hA0 : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 1).trans hA
  obtain ⟨J,hJ,hJbound⟩ := exists_full_lattice_derivative_bound b k
  let U : ℝ := 2*(L : ℝ)^2*m+2*(J*((L : ℝ)*Metric.diam S))^2*m
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  let C : ℝ := max 1 (max U (2+4*m*A^2))
  have hCU : U ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCA : 2+4*m*A^2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro f hf p
  let energy : ℝ := referenceResidualEnergy S f p
  have hE : 0 ≤ energy := referenceResidualEnergy_nonneg S f p
  by_cases hE1 : energy ≤ 1
  · have hpenergy : (∫ x in S, ‖fderiv ℝ p.val x‖^2) ≤ 2+2*(L : ℝ)^2*m :=
      (polynomial_energy_le_residual S hS hconv hf p).trans (by dsimp only [energy] at hE1; linarith)
    have hpcap (x : E d) (hx : x ∈ S) : ‖fderiv ℝ p.val x‖ ≤ B :=
      (hPbound p x hx).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpenergy) hP0)
    have hpLip : LipschitzOnWith ⟨B,hB⟩ p.val S :=
      hconv.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x _ => (totalDegree_contDiff p.property).differentiable (by simp) x) hpcap
    let r : E d → ℝ := fun x => f x-p.val x
    have hr : LipschitzOnWith K r S := hf.sub hpLip
    have hIcap (x : E d) (hx : x ∈ S) :
        ‖fderiv ℝ (referenceInterpolant b k r).val x‖ ≤ δ+A*energy :=
      hAbound r hr x hx
    have hIenergy := polynomial_derivative_energy_bound_of_cap S hS
      (referenceInterpolant b k r) (δ+A*energy) (by positivity) hIcap
    have heq : referenceResidualEnergy S f (referenceInterpolant b k f) =
        referenceResidualEnergy S r (referenceInterpolant b k r) := by
      have hpol : referenceInterpolant b k r = referenceInterpolant b k f-p :=
        referenceInterpolant_sub_polynomial b hk f p
      have hfun : (fun y => r y-(referenceInterpolant b k r).val y) =
          (fun y => f y-(referenceInterpolant b k f).val y) := by
        funext y
        rw [hpol]
        change (f y-p.val y)-((referenceInterpolant b k f).val y-p.val y) =
          f y-(referenceInterpolant b k f).val y
        ring
      unfold referenceResidualEnergy
      rw [hfun]
    have htri := referenceResidualEnergy_triangle_bound S hS hconv hr
      (referenceInterpolant b k r)
    have hE2 : energy^2 ≤ energy := by nlinarith
    calc
      _ = referenceResidualEnergy S r (referenceInterpolant b k r) := heq
      _ ≤ 2*energy+2*(δ+A*energy)^2*m := by
        change referenceResidualEnergy S r (referenceInterpolant b k r) ≤
          2*energy+2*(∫ x in S, ‖fderiv ℝ (referenceInterpolant b k r).val x‖^2) at htri
        have hmul := mul_le_mul_of_nonneg_left hIenergy (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      _ ≤ τ+(2+4*m*A^2)*energy := by
        have hsq : (δ+A*energy)^2 ≤ 2*δ^2+2*A^2*energy^2 := by
          nlinarith [sq_nonneg (δ-A*energy)]
        have hsq' := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 2*m)
        have hsmall := mul_le_mul_of_nonneg_left hE2 (by positivity : 0 ≤ 4*m*A^2)
        nlinarith
      _ ≤ τ+C*energy := add_le_add le_rfl (mul_le_mul_of_nonneg_right hCA hE)
  · have hlarge : 1 ≤ energy := (lt_of_not_ge hE1).le
    have hfe := local_lipschitz_derivative_energy_bound S hS hconv hf
    have hIcap := referenceInterpolant_gradient_bound b hk J hJ hJbound hf
    have hIe := polynomial_derivative_energy_bound_of_cap S hS
      (referenceInterpolant b k f) (J*((L : ℝ)*Metric.diam S))
      (by have hJ0 : 0 ≤ J := (by norm_num : (0 : ℝ) ≤ 1).trans hJ; positivity) hIcap
    have htri := referenceResidualEnergy_triangle_bound S hS hconv hf
      (referenceInterpolant b k f)
    have hupper : referenceResidualEnergy S f (referenceInterpolant b k f) ≤ U := by
      dsimp only [U,m] at *
      linarith
    calc
      _ ≤ U := hupper
      _ ≤ U*energy := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlarge hU
      _ ≤ C*energy := mul_le_mul_of_nonneg_right hCU hE
      _ ≤ τ+C*energy := le_add_of_nonneg_left hτ.le

end RitzPk.Completion.CoordinateNecessity
