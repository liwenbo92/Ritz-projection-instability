import RitzPk.Completion.Core.SectionIndependence
import RitzPk.Completion.Core.PolynomialPairContraction
import RitzPk.Completion.Core.HarmonicAdapters

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Distributions

/-- The derivative is a linear map on the actual semantic polynomial
space. This packages the inherited Frechet addition/scalar rules, so a
finite child aggregate is differentiated by `map_sum`. -/
def polynomialDirectional {d k : ℕ} (v : E d) :
    totalDegreeSpace d k →ₗ[ℝ] (E d → ℝ) where
  toFun P := directional v P.val
  map_add' P Q := directional_add v
    ((totalDegree_contDiff P.property).differentiable (by simp))
    ((totalDegree_contDiff Q.property).differentiable (by simp))
  map_smul' r P := directional_smul v r
    ((totalDegree_contDiff P.property).differentiable (by simp))

/-- The literal child pullback, including the inherited child constant. -/
def anchoredChildPolynomial {d k : ℕ} (F : ChildSimilarity d) (anchor : E d)
    (P : totalDegreeSpace d k) : totalDegreeSpace d k :=
  ⟨(fun x => P.val (F.apply x))-(fun _ => P.val (F.apply anchor)),
    (totalDegreeSpace d k).sub_mem (totalDegree_comp_affine P.property F.affineMap)
      (const_mem d k _)⟩

theorem anchoredChildPolynomial_directional {d k : ℕ}
    (F : ChildSimilarity d) (anchor : E d) (P : totalDegreeSpace d k) (v x : E d) :
    polynomialDirectional v (anchoredChildPolynomial F anchor P) x =
      F.ratio*directional (F.rotation v) P.val (F.apply x) := by
  have hF : HasFDerivAt F.apply
      (F.ratio • (F.rotation : E d →L[ℝ] E d)) x :=
    (F.ratio • (F.rotation : E d →L[ℝ] E d)).hasFDerivAt.const_add F.translation
  have hP := ((totalDegree_contDiff P.property).differentiable (by simp) (F.apply x)).hasFDerivAt
  change fderiv ℝ (fun y => (P.val ∘ F.apply) y-P.val (F.apply anchor)) x v = _
  rw [((hP.comp x hF).sub_const _).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    map_smul, smul_eq_mul, directional]
  rfl

namespace EnclosedSeed
variable {d k : ℕ} (S : EnclosedSeed d k) (hk : 0 < k)

/-- A global representative of the actual stationary lift has exactly the
original complete root trace, with no newly chosen trace coordinates. -/
theorem stationary_global_root_formula
    (x : S.geometry.Trace S.traceGeometry k) (P : totalDegreeSpace d k)
    (hP : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse x).val s).val = P.val)
    (y : S.geometry.Boundary) : x.val y = P.val y.val := by
  have h := congrArg (fun z : S.geometry.Trace S.traceGeometry k => z.val y)
    ((S.canonicalFrame hk).lift_trace (S.canonicalFrame hk).stationaryResponse.S
      (S.canonicalFrame hk).stationaryResponse.psd x)
  change ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
    (S.canonicalFrame hk).stationaryResponse x).val
      (S.traceGeometry.rootCell y)).val y.val = x.val y at h
  exact h.symm.trans (congrFun (hP (S.traceGeometry.rootCell y)) y.val)

/-- Only the one common gauge constant vanishes. The raw values at child
anchors are retained in the child formula below. -/
theorem stationary_global_anchor_zero
    (x : S.geometry.Trace S.traceGeometry k) (P : totalDegreeSpace d k)
    (hP : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse x).val s).val = P.val) :
    P.val S.traceGeometry.anchor.val = 0 := by
  have h : (((S.canonicalFrame hk).lift
      (S.canonicalFrame hk).stationaryResponse.S
      (S.canonicalFrame hk).stationaryResponse.psd x).val.val
      (S.traceGeometry.rootCell S.traceGeometry.anchor)).val
      S.traceGeometry.anchor.val = 0 :=
    ((S.canonicalFrame hk).lift (S.canonicalFrame hk).stationaryResponse.S
      (S.canonicalFrame hk).stationaryResponse.psd x).property
  rw [← hP (S.traceGeometry.rootCell S.traceGeometry.anchor)]
  exact h

/-- The complete child trace is the physical pullback with its literal
child-anchor subtraction. Independent child constants are not set to zero. -/
theorem stationary_global_child_formula
    (x : S.geometry.Trace S.traceGeometry k) (P : totalDegreeSpace d k)
    (hP : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse x).val s).val = P.val)
    (i : Fin S.geometry.count) (y : S.geometry.Boundary) :
    (((S.canonicalFrame hk).transfer (S.canonicalFrame hk).stationaryResponse i x).val y) =
      P.val ((S.geometry.child i).apply y.val) -
        P.val ((S.geometry.child i).apply S.traceGeometry.anchor.val) := by
  change ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
      (S.canonicalFrame hk).stationaryResponse x).val
      (S.traceGeometry.childCell i y)).val ((S.geometry.child i).apply y.val) -
    ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
      (S.canonicalFrame hk).stationaryResponse x).val
      (S.traceGeometry.childCell i S.traceGeometry.anchor)).val
      ((S.geometry.child i).apply S.traceGeometry.anchor.val) = _
  rw [hP, hP]

/-- The aggregate is the SAME weighted physical aggregate as the seed. -/
theorem stationary_global_aggregate_formula
    (x : S.geometry.Trace S.traceGeometry k) (P : totalDegreeSpace d k)
    (hP : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse x).val s).val = P.val)
    (y : S.geometry.Boundary) :
    ((childSum ((S.canonicalFrame hk).transfer (S.canonicalFrame hk).stationaryResponse)
      (fun i => (S.canonicalFrame hk).weight i*S.frozen.β i) x).val y) =
      ∑ i, ((S.canonicalFrame hk).weight i*S.frozen.β i)*
        (P.val ((S.geometry.child i).apply y.val) -
          P.val ((S.geometry.child i).apply S.traceGeometry.anchor.val)) := by
  simp only [childSum, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [S.stationary_global_child_formula hk x P hP i y]

/-- A polynomial aggregate on the whole ambient space, with precisely
the physical child maps and the frozen signed weights. -/
def frozenPolynomialAggregate (P : totalDegreeSpace d k) : totalDegreeSpace d k :=
  ∑ i, ((S.canonicalFrame hk).weight i*S.frozen.β i) •
    anchoredChildPolynomial (S.geometry.child i) S.traceGeometry.anchor.val P

theorem frozenPolynomialAggregate_apply (P : totalDegreeSpace d k) (x : E d) :
    (S.frozenPolynomialAggregate hk P).val x =
      ∑ i, ((S.canonicalFrame hk).weight i*S.frozen.β i)*
        (P.val ((S.geometry.child i).apply x)-
          P.val ((S.geometry.child i).apply S.traceGeometry.anchor.val)) := by
  simp [frozenPolynomialAggregate, anchoredChildPolynomial, smul_eq_mul]

/-- The SAME weighted anchored aggregate is harmonic on the whole ambient
space. This is derived from the literal physical similarities and real
weights, with no new assertion about a cap minimizer or arbitrary load. -/
theorem frozenPolynomialAggregate_harmonic (P : totalDegreeSpace d k)
    (hLapP : polynomialLaplacian P.val = 0) :
    polynomialLaplacian (S.frozenPolynomialAggregate hk P).val = 0 := by
  simpa only [frozenPolynomialAggregate, Submodule.coe_sum,
    Submodule.coe_smul, anchoredChildPolynomial] using
    anchoredSimilaritySum_harmonic S.geometry.child
      (fun i => (S.canonicalFrame hk).weight i*S.frozen.β i)
      S.traceGeometry.anchor.val P hLapP

theorem frozenPolynomialAggregate_directional (P : totalDegreeSpace d k) (v x : E d) :
    polynomialDirectional v (S.frozenPolynomialAggregate hk P) x =
      ∑ i, (((S.canonicalFrame hk).weight i*S.frozen.β i)*(S.geometry.child i).ratio)*
        directional ((S.geometry.child i).rotation v) P.val ((S.geometry.child i).apply x) := by
  simp only [frozenPolynomialAggregate, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, anchoredChildPolynomial_directional, mul_assoc]

variable (p : ExpandingPair
  (childSum ((S.canonicalFrame hk).transfer (S.canonicalFrame hk).stationaryResponse)
    (fun i => (S.canonicalFrame hk).weight i*S.frozen.β i)))

/-- Exact full-boundary identities for both real components. The constants
at every child anchor appear explicitly and disappear only after taking a
derivative of the genuine filled-parent polynomial identity. -/
theorem stationary_global_pair_boundary_identities
    (P Q : totalDegreeSpace d k)
    (hP : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse p.x).val s).val = P.val)
    (hQ : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse p.y).val s).val = Q.val) :
    (∀ y : S.geometry.Boundary,
      ∑ i, ((S.canonicalFrame hk).weight i*S.frozen.β i)*
        (P.val ((S.geometry.child i).apply y.val) -
          P.val ((S.geometry.child i).apply S.traceGeometry.anchor.val)) =
        p.a*P.val y.val-p.b*Q.val y.val) ∧
    (∀ y : S.geometry.Boundary,
      ∑ i, ((S.canonicalFrame hk).weight i*S.frozen.β i)*
        (Q.val ((S.geometry.child i).apply y.val) -
          Q.val ((S.geometry.child i).apply S.traceGeometry.anchor.val)) =
        p.b*P.val y.val+p.a*Q.val y.val) := by
  constructor
  · intro y
    have h := congrArg (fun z : S.geometry.Trace S.traceGeometry k => z.val y) p.first
    rw [S.stationary_global_aggregate_formula hk p.x P hP y] at h
    simpa only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, S.stationary_global_root_formula hk p.x P hP y,
      S.stationary_global_root_formula hk p.y Q hQ y] using h
  · intro y
    have h := congrArg (fun z : S.geometry.Trace S.traceGeometry k => z.val y) p.second
    rw [S.stationary_global_aggregate_formula hk p.y Q hQ y] at h
    simpa only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, S.stationary_global_root_formula hk p.x P hP y,
      S.stationary_global_root_formula hk p.y Q hQ y] using h

theorem stationary_harmonic_pair_polynomial_identity
    (hd : 2 ≤ d) (P Q : totalDegreeSpace d k)
    (hLapP : polynomialLaplacian P.val = 0)
    (hLapQ : polynomialLaplacian Q.val = 0)
    (hP : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse p.x).val s).val = P.val)
    (hQ : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse p.y).val s).val = Q.val) :
    S.frozenPolynomialAggregate hk P = p.a • P-p.b • Q ∧
      S.frozenPolynomialAggregate hk Q = p.b • P+p.a • Q := by
  have boundary := S.stationary_global_pair_boundary_identities hk p P Q hP hQ
  have hdim : 0 < d := by omega
  have hbound : Bornology.IsBounded (S.geometry.parent : Set (E d)) :=
    S.geometry.outerBounded.subset
      (subset_closure.trans S.geometry.parentCompactInOuter)
  constructor
  · refine harmonicPolynomial_eq_of_frontier_bounded hdim
      S.geometry.parent hbound S.geometry.parentNonempty
      (S.frozenPolynomialAggregate hk P) (p.a • P-p.b • Q)
      (S.frozenPolynomialAggregate_harmonic hk P hLapP) ?_ ?_
    · change polynomialLaplacian (p.a • P.val-p.b • Q.val) = 0
      rw [polynomialLaplacian_sub
        ((totalDegreeSpace d k).smul_mem _ P.property)
        ((totalDegreeSpace d k).smul_mem _ Q.property),
        polynomialLaplacian_smul _ P.property,
        polynomialLaplacian_smul _ Q.property,
        hLapP, hLapQ, smul_zero, smul_zero, sub_zero]
    · intro y hy
      change (S.frozenPolynomialAggregate hk P).val y =
        p.a*P.val y-p.b*Q.val y
      rw [S.frozenPolynomialAggregate_apply hk P y]
      exact boundary.1 ⟨y, hy⟩
  · refine harmonicPolynomial_eq_of_frontier_bounded hdim
      S.geometry.parent hbound S.geometry.parentNonempty
      (S.frozenPolynomialAggregate hk Q) (p.b • P+p.a • Q)
      (S.frozenPolynomialAggregate_harmonic hk Q hLapQ) ?_ ?_
    · change polynomialLaplacian (p.b • P.val+p.a • Q.val) = 0
      rw [polynomialLaplacian_add
        ((totalDegreeSpace d k).smul_mem _ P.property)
        ((totalDegreeSpace d k).smul_mem _ Q.property),
        polynomialLaplacian_smul _ P.property,
        polynomialLaplacian_smul _ Q.property,
        hLapP, hLapQ, smul_zero, smul_zero, zero_add]
    · intro y hy
      change (S.frozenPolynomialAggregate hk Q).val y =
        p.b*P.val y+p.a*Q.val y
      rw [S.frozenPolynomialAggregate_apply hk Q y]
      exact boundary.2 ⟨y, hy⟩

/-- Differentiate the two genuine polynomial identities, retaining the
full ratio and common orthogonal action of every physical child. The
child constants disappear here, and only here. -/
theorem stationary_harmonic_pair_directional_identity
    (hd : 2 ≤ d) (P Q : totalDegreeSpace d k)
    (hLapP : polynomialLaplacian P.val = 0)
    (hLapQ : polynomialLaplacian Q.val = 0)
    (hP : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse p.x).val s).val = P.val)
    (hQ : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse p.y).val s).val = Q.val) :
    ∀ x v : E d,
      (⟨p.a, p.b⟩ : ℂ)*polynomialPairDirectional P Q x v =
        ∑ i, ((((S.canonicalFrame hk).weight i*S.frozen.β i)*
          (S.geometry.child i).ratio : ℝ) : ℂ)*
          polynomialPairDirectional P Q ((S.geometry.child i).apply x)
            ((S.geometry.child i).rotation v) := by
  obtain ⟨hreal, himag⟩ := S.stationary_harmonic_pair_polynomial_identity
    hk p hd P Q hLapP hLapQ hP hQ
  intro x v
  have hreal' := congrArg (fun T : totalDegreeSpace d k => polynomialDirectional v T x) hreal
  have himag' := congrArg (fun T : totalDegreeSpace d k => polynomialDirectional v T x) himag
  simp only [frozenPolynomialAggregate_directional, map_sub, map_add, map_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hreal' himag'
  apply Complex.ext
  · simpa only [Complex.mul_re,
      polynomialPairDirectional_re, polynomialPairDirectional_im,
      Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using! hreal'.symm
  · rw [add_comm] at himag'
    simpa only [Complex.mul_im,
      polynomialPairDirectional_re, polynomialPairDirectional_im,
      Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using! himag'.symm

/-- The actual derivative gate controls the absolute coefficients in the
compact maximum argument. Signed beta values and every child are retained. -/
theorem canonical_derivative_budget :
    (∑ i, |((S.canonicalFrame hk).weight i*S.frozen.β i)*
      (S.geometry.child i).ratio|) ≤ 1 := by
  calc
    (∑ i, |((S.canonicalFrame hk).weight i*S.frozen.β i)*
      (S.geometry.child i).ratio|) =
        ∑ i, (S.geometry.child i).ratio^(d-2)*|S.frozen.β i| *
          (S.geometry.child i).ratio := by
      apply Finset.sum_congr rfl
      intro i hi
      change |((S.geometry.child i).ratio^(d-2)*S.frozen.β i)*
        (S.geometry.child i).ratio| = _
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (S.geometry.child i).ratioPos.le _),
        abs_of_pos (S.geometry.child i).ratioPos]
    _ ≤ 1 := S.frozen.derivativeGate

theorem stationary_expanding_pair_not_global_harmonic
    (hd : 2 ≤ d) (P Q : totalDegreeSpace d k)
    (hLapP : polynomialLaplacian P.val = 0)
    (hLapQ : polynomialLaplacian Q.val = 0)
    (hP : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse p.x).val s).val = P.val)
    (hQ : ∀ s : S.geometry.Cell,
      ((S.geometry.stationaryFrameLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse p.y).val s).val = Q.val) : False := by
  have hgain : 1 < ‖(⟨p.a, p.b⟩ : ℂ)‖ :=
    Complex.one_lt_normSq_iff.mp (by simpa only [Complex.normSq_apply, pow_two] using p.expands)
  have hzero := compact_directional_eigenfield_zero
    (closure (S.geometry.parent : Set (E d))) S.geometry.parentClosure_compact
    (S.geometry.parentNonempty.mono subset_closure)
    (fun i => (S.geometry.child i).apply)
    (fun i x hx => subset_closure (S.geometry.childInterior i ⟨x, hx, rfl⟩))
    (fun i => (S.geometry.child i).rotation)
    (fun i => ((S.canonicalFrame hk).weight i*S.frozen.β i)*(S.geometry.child i).ratio)
    (S.canonical_derivative_budget hk)
    (polynomialPairDirectional P Q) (polynomialPairDirectional_continuous P Q)
    (⟨p.a, p.b⟩ : ℂ) hgain
    (fun x hx v hv => S.stationary_harmonic_pair_directional_identity hk p
      hd P Q hLapP hLapQ hP hQ x v)
  obtain ⟨hPc, hQc⟩ := polynomialPair_constant_of_directional_zero
    P Q S.geometry.parent S.geometry.parentNonempty
    (fun x hx => hzero x (subset_closure hx))
  have hP0 : P.val 0 = 0 := (hPc S.traceGeometry.anchor.val).symm.trans
    (S.stationary_global_anchor_zero hk p.x P hP)
  have hQ0 : Q.val 0 = 0 := (hQc S.traceGeometry.anchor.val).symm.trans
    (S.stationary_global_anchor_zero hk p.y Q hQ)
  have hx : p.x = 0 := by
    apply Subtype.ext
    funext y
    exact (S.stationary_global_root_formula hk p.x P hP y).trans ((hPc y.val).trans hP0)
  have hy : p.y = 0 := by
    apply Subtype.ext
    funext y
    exact (S.stationary_global_root_formula hk p.y Q hQ y).trans ((hQc y.val).trans hQ0)
  exact p.nonzero.elim (fun h => h hx) (fun h => h hy)

end EnclosedSeed
end RitzPk.Completion
