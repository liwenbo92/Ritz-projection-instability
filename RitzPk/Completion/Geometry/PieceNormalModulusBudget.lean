import RitzPk.Completion.Core.BoundaryModulus
import RitzPk.Completion.Core.PolynomialScalarClock
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev Set Filter Metric
open RitzPk.Completion.Public
open scoped Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Continuity of the actual augmented common modulus at zero, including
its literal supremum over all original reference facets. -/
theorem commonBoundaryModulus_tends_zero (P : BoundaryPresentation Ω q) :
    Tendsto (commonBoundaryModulus P) (𝓝 (0 : ℝ)) (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε/2 := half_pos hε
  have hpieces : ∀ i : Fin P.count, ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
      ∀ y ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
        dist x y < r →
        ‖iteratedFDeriv ℝ q (P.extension i).map x -
          iteratedFDeriv ℝ q (P.extension i).map y‖ < ε/2 := by
    intro i
    have hc : IsCompact
        (P.realization.mesh.referenceFace (P.cell i) (P.face i)) := by
      unfold MappedMesh.referenceFace
      exact ((P.face i).finite_toSet.image
        (P.realization.mesh.vertices (P.cell i))).isCompact_convexHull ℝ
    have huc := hc.uniformContinuousOn_of_continuous
      (boundaryPresentation_continuousOn_topDerivative P i)
    obtain ⟨r,hr,hm⟩ := Metric.uniformContinuousOn_iff.mp huc (ε/2) hhalf
    refine ⟨r,hr,?_⟩
    intro x hx y hy hxy
    simpa only [dist_eq_norm] using hm x hx y hy hxy
  choose radius hr hlocal using hpieces
  have hfin : (Finset.univ : Finset (Fin P.count)).Nonempty :=
    ⟨⟨0,P.count_pos⟩,Finset.mem_univ _⟩
  let r := Finset.univ.inf' hfin radius
  have hrpos : 0 < r :=
    (Finset.lt_inf'_iff hfin (f := radius)).mpr (fun i _ => hr i)
  have hrle (i : Fin P.count) : r ≤ radius i :=
    Finset.inf'_le radius (Finset.mem_univ i)
  refine ⟨min (ε/2) r,lt_min hhalf hrpos,?_⟩
  intro t ht
  have ht' : |t| < min (ε/2) r := by
    simpa only [Real.dist_eq,sub_zero] using ht
  have hs : sSup {v : ℝ | ∃ i,
      ∃ x ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
      ∃ y ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
        dist x y ≤ |t| ∧
        v = ‖iteratedFDeriv ℝ q (P.extension i).map x -
          iteratedFDeriv ℝ q (P.extension i).map y‖} ≤ ε/2 := by
    apply Real.sSup_le
    · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
      exact (hlocal i x hx y hy
        (hxy.trans_lt ((ht'.trans_le (min_le_right _ _)).trans_le (hrle i)))).le
    · exact hhalf.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (commonBoundaryModulus_nonneg P t)]
  unfold commonBoundaryModulus
  apply lt_of_le_of_lt (add_le_add (le_refl |t|) hs)
  have h := ht'.trans_le (min_le_left _ _)
  linarith only [h]

/-- The interpolation error is nonnegative at nonnegative scales. -/
theorem polynomialError_nonnegative (P : BoundaryPresentation Ω q)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ polynomialInterpolationError q (commonBoundaryModulus P) δ := by
  exact mul_nonneg (pow_nonneg hδ _) (commonBoundaryModulus_nonneg P δ)

/-- The literal interpolation error tends to zero with no rate imposed
on the common modulus. This even covers q = 0 in the scalar expression;
public normal geometry still keeps its original q >= 1 admission. -/
theorem polynomialError_tends_zero (P : BoundaryPresentation Ω q) :
    Tendsto (polynomialInterpolationError q (commonBoundaryModulus P))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpow : Tendsto (fun δ : ℝ => δ^(q-1)) (𝓝[>] 0) (𝓝 ((0 : ℝ)^(q-1))) :=
    (continuous_id.pow (q-1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmod : Tendsto (commonBoundaryModulus P) (𝓝[>] 0) (𝓝 0) :=
    (commonBoundaryModulus_tends_zero P).mono_left nhdsWithin_le_nhds
  simpa only [mul_zero] using! hpow.mul hmod

/-- A fixed dilation of the SAME q = 1 modulus has a coefficient
independent of the later clearance constant c. The small scale may
legitimately depend on c, exactly as in the original budget field. -/
theorem first_order_common_modulus_budget
    (P : BoundaryPresentation Ω 1) {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    ∀ c : ℝ, 0 < c → ∀ᶠ δ : ℝ in 𝓝[>] 0,
      A*commonBoundaryModulus P
        (D*(c*δ*polynomialInterpolationError 1 (commonBoundaryModulus P) δ)) ≤
      A*polynomialInterpolationError 1 (commonBoundaryModulus P) δ := by
  intro c hc
  have hlim : Tendsto (fun δ => D*c*commonBoundaryModulus P δ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      ((commonBoundaryModulus_tends_zero P).mono_left nhdsWithin_le_nhds).const_mul (D*c)
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))]
    with δ hδ hsmall
  have hδ0 : 0 ≤ δ := le_of_lt hδ
  have hω : 0 ≤ commonBoundaryModulus P δ := commonBoundaryModulus_nonneg P δ
  have harg0 : 0 ≤ D*(c*δ*commonBoundaryModulus P δ) := by positivity
  have harg : D*(c*δ*commonBoundaryModulus P δ) ≤ δ := by
    have h := mul_le_mul_of_nonneg_right hsmall.le hδ0
    nlinarith
  have hm := commonBoundaryModulus_monotoneOn P harg0 hδ0 harg
  simpa only [polynomialInterpolationError,Nat.sub_self,pow_zero,one_mul] using
    mul_le_mul_of_nonneg_left hm hA.le

/-- The Lipschitz-normal case also spends the same B_q budget; it uses
smallness of delta, without replacing B_q by a Holder power. -/
theorem lipschitz_normal_modulus_budget
    (P : BoundaryPresentation Ω q) {A : ℝ} (hA : 0 < A) :
    ∀ c : ℝ, 0 < c → ∀ᶠ δ : ℝ in 𝓝[>] 0,
      A*(c*δ*polynomialInterpolationError q (commonBoundaryModulus P) δ) ≤
      A*polynomialInterpolationError q (commonBoundaryModulus P) δ := by
  intro c hc
  have hlim : Tendsto (fun δ : ℝ => c*δ) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hid.const_mul c
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))]
    with δ hδ hsmall
  have hB := polynomialError_nonnegative P (le_of_lt hδ)
  have h := mul_le_mul_of_nonneg_right hsmall.le hB
  have h' := mul_le_mul_of_nonneg_left h hA.le
  simpa only [one_mul] using h'

end RitzPk.Completion.Geometry.PieceNormal
