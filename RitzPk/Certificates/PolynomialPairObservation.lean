import RitzPk.Analysis.HarmonicMaximum
import RitzPk.Certificates.LocalHarmonicDetector
import RitzPk.Response.SectionIndependence

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Distributions ContDiff
variable {d k : ℕ}

/-- Forward similarity derivative (the existing inverse transport has
reciprocal scale). -/
theorem directional_comp_child (F : ChildSimilarity d) (v : E d) {p : E d → ℝ}
    (hp : Differentiable ℝ p) :
    directional v (p ∘ F.apply) = F.ratio • (directional (F.rotation v) p ∘ F.apply) := by
  funext x
  have hF : HasFDerivAt F.apply (F.ratio • (F.rotation : E d →L[ℝ] E d)) x := by
    exact ((F.rotation : E d →L[ℝ] E d).hasFDerivAt.const_smul F.ratio).const_add F.translation
  change fderiv ℝ (p ∘ F.apply) x v = _
  rw [((hp _).hasFDerivAt.comp x hF).fderiv]
  simp [directional,Function.comp_def,ContinuousLinearMap.comp_apply,smul_eq_mul]

theorem child_apply_contDiff (F : ChildSimilarity d) : ContDiff ℝ ∞ F.apply :=
  contDiff_const.add ((F.rotation : E d →L[ℝ] E d).contDiff.const_smul F.ratio)

theorem polynomialLaplacian_comp_child (F : ChildSimilarity d) {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (hLap : polynomialLaplacian p = 0) :
    polynomialLaplacian (p ∘ F.apply) = 0 := by
  let b : OrthonormalBasis (Fin d) ℝ (E d) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).map F.rotation
  have hb := basisLaplacian_eq_zero_of_polynomialLaplacian_eq_zero b hp hLap
  funext x
  unfold polynomialLaplacian basisLaplacian
  simp only [Finset.sum_apply, Pi.zero_apply]
  have he (i : Fin d) :
      directional (EuclideanSpace.basisFun (Fin d) ℝ i)
        (directional (EuclideanSpace.basisFun (Fin d) ℝ i) (p ∘ F.apply)) x =
        F.ratio^2 * directional (b i) (directional (b i) p) (F.apply x) := by
    let v := EuclideanSpace.basisFun (Fin d) ℝ i
    have hD := (totalDegree_contDiff (directional_totalDegree_mem (F.rotation v) hp)).differentiable (by simp)
    rw [directional_comp_child F v ((totalDegree_contDiff hp).differentiable (by simp)),
      directional_smul _ _ (hD.comp ((child_apply_contDiff F).differentiable (by simp))),
      directional_comp_child F v hD]
    simp [b,v,OrthonormalBasis.map_apply,Function.comp_def,smul_eq_mul,pow_two,mul_assoc]
  simp_rw [he,← Finset.mul_sum]
  have hz : (∑ i, directional (b i) (directional (b i) p) (F.apply x)) = 0 := by
    simpa [basisLaplacian] using congrFun hb (F.apply x)
  rw [hz,mul_zero]

theorem physical_gradient_add {p q : E d → ℝ} (hp : Differentiable ℝ p)
    (hq : Differentiable ℝ q) (x : E d) : gradient (p+q) x = gradient p x+gradient q x := by
  unfold gradient
  rw [((hp x).hasFDerivAt.add (hq x).hasFDerivAt).fderiv,map_add]

theorem physical_gradient_smul (a : ℝ) {p : E d → ℝ} (hp : Differentiable ℝ p) (x : E d) :
    gradient (a • p) x = a • gradient p x := by
  unfold gradient
  have h : HasFDerivAt (a • p) (a • fderiv ℝ p x) x := (hp x).hasFDerivAt.const_smul a
  rw [h.fderiv, map_smul]

theorem physical_gradient_sub {p q : E d → ℝ} (hp : Differentiable ℝ p)
    (hq : Differentiable ℝ q) (x : E d) : gradient (p-q) x = gradient p x-gradient q x := by
  unfold gradient
  rw [((hp x).hasFDerivAt.sub (hq x).hasFDerivAt).fderiv,map_sub]

theorem physical_gradient_const (a : ℝ) (x : E d) : gradient (fun _ : E d => a) x = 0 := by
  simp [gradient]

theorem physical_gradient_sum {ι : Type*} (s : Finset ι) (p : ι → E d → ℝ)
    (hp : ∀ i, Differentiable ℝ (p i)) (x : E d) :
    gradient (∑ i ∈ s,p i) x = ∑ i ∈ s,gradient (p i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradient]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,physical_gradient_add (hp i) _ x,ih]
    exact Differentiable.sum (fun j hj => hp j)

theorem polynomialLaplacian_sum {ι : Type*} (s : Finset ι) (p : ι → E d → ℝ)
    (hp : ∀ i, p i ∈ totalDegreeSpace d k) (hL : ∀ i, polynomialLaplacian (p i) = 0) :
    polynomialLaplacian (∑ i ∈ s,p i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,polynomialLaplacian_add (hp i)
      (Submodule.sum_mem _ fun j _ => hp j),hL i,ih,zero_add]

theorem physical_gradient_comp_child (F : ChildSimilarity d) {p : E d → ℝ}
    (hp : Differentiable ℝ p) (x : E d) :
    gradient (p ∘ F.apply) x = F.ratio • F.rotation.symm (gradient p (F.apply x)) := by
  apply ext_inner_right ℝ
  intro v
  have he := F.rotation.inner_map_map (F.rotation.symm (gradient p (F.apply x))) v
  rw [F.rotation.apply_symm_apply] at he
  rw [inner_gradient_left,real_inner_smul_left,← he,inner_gradient_left]
  exact congrFun (directional_comp_child F v hp) x

/-- Paired gradients in the genuine L2 product of the physical Euclidean
space. This auxiliary norm is exactly the complex Hermitian norm. -/
abbrev PairGrad (d : ℕ) := WithLp 2 (E d × E d)
def pairGrad (p q : E d → ℝ) (x : E d) : PairGrad d :=
  WithLp.toLp 2 (gradient p x,gradient q x)

theorem pairGrad_continuous {p q : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (hq : q ∈ totalDegreeSpace d k) :
    Continuous (pairGrad p q) :=
  (WithLp.prod_continuous_toLp 2 (E d) (E d)).comp
    ((polynomialGradient_continuous hp).prodMk (polynomialGradient_continuous hq))

/-- Exact paired rotation/dilation identity, including arbitrary real
and imaginary parts. -/
theorem pair_mix_norm_sq (u v : E d) (a b : ℝ) :
    ‖(WithLp.toLp 2 (a • u-b • v,b • u+a • v) : PairGrad d)‖^2 =
      (a^2+b^2)*‖(WithLp.toLp 2 (u,v) : PairGrad d)‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst,WithLp.toLp_snd]
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm v u]
  ring

/-- The full physical weighted child sum on actual polynomials. -/
def polynomialChildSum {ι : Type*} [Fintype ι]
    (F : ι → ChildSimilarity d) (w : ι → ℝ) (p : E d → ℝ) : E d → ℝ :=
  ∑ i,w i • (p ∘ (F i).apply)

theorem polynomialChildSum_mem {ι : Type*} [Fintype ι]
    (F : ι → ChildSimilarity d) (w : ι → ℝ) {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) : polynomialChildSum F w p ∈ totalDegreeSpace d k := by
  apply Submodule.sum_mem
  intro i hi
  exact (totalDegreeSpace d k).smul_mem _ (totalDegree_comp_affine hp (F i).affineMap)

theorem polynomialChildSum_harmonic {ι : Type*} [Fintype ι]
    (F : ι → ChildSimilarity d) (w : ι → ℝ) {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (hLap : polynomialLaplacian p = 0) :
    polynomialLaplacian (polynomialChildSum F w p) = 0 := by
  apply polynomialLaplacian_sum (k := k)
  · intro i
    exact (totalDegreeSpace d k).smul_mem _ (totalDegree_comp_affine hp (F i).affineMap)
  · intro i
    have hpi : p ∘ (F i).apply ∈ totalDegreeSpace d k := totalDegree_comp_affine hp (F i).affineMap
    rw [polynomialLaplacian_smul _ hpi,
      polynomialLaplacian_comp_child (F i) hp hLap,smul_zero]

/-- Lift the pointwise derivative equality to the paired gradient. The
child maps only contract by their actual positive similarity ratios. -/
theorem pairGrad_child_sum_norm_le {ι : Type*} [Fintype ι]
    (F : ι → ChildSimilarity d) (w : ι → ℝ) {p q : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (hq : q ∈ totalDegreeSpace d k)
    (K : Set (E d)) (hF : ∀ i, MapsTo (F i).apply K K)
    (B : ℝ) (hB : ∀ z ∈ K, ‖pairGrad p q z‖ ≤ B) (x : E d) (hx : x ∈ K) :
    ‖pairGrad (polynomialChildSum F w p) (polynomialChildSum F w q) x‖ ≤
      (∑ i,|w i| * (F i).ratio)*B := by
  classical
  let R (i : ι) : PairGrad d ≃ₗᵢ[ℝ] PairGrad d :=
    LinearIsometryEquiv.withLpProdCongr 2 (F i).rotation.symm (F i).rotation.symm
  have hdiff (p : E d → ℝ) (hp : p ∈ totalDegreeSpace d k) :
      gradient (polynomialChildSum F w p) x =
        ∑ i,(w i*(F i).ratio) • (F i).rotation.symm (gradient p ((F i).apply x)) := by
    unfold polynomialChildSum
    rw [physical_gradient_sum _ _ (fun i =>
      (((totalDegree_contDiff hp).comp (child_apply_contDiff (F i))).differentiable (by simp)).const_smul _)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [physical_gradient_smul _ (((totalDegree_contDiff hp).comp
      (child_apply_contDiff (F i))).differentiable (by simp)),
      physical_gradient_comp_child _ ((totalDegree_contDiff hp).differentiable (by simp)),smul_smul]
  have he : pairGrad (polynomialChildSum F w p) (polynomialChildSum F w q) x =
      ∑ i,(w i*(F i).ratio) • R i (pairGrad p q ((F i).apply x)) := by
    unfold pairGrad
    rw [hdiff p hp,hdiff q hq]
    apply (WithLp.linearEquiv 2 ℝ (E d × E d)).injective
    apply Prod.ext <;> simp [R, WithLp.linearEquiv_apply, Prod.fst_sum, Prod.snd_sum]
  rw [he]
  calc
    _ ≤ ∑ i,‖(w i*(F i).ratio) • R i (pairGrad p q ((F i).apply x))‖ := norm_sum_le _ _
    _ ≤ ∑ i,(|w i| * (F i).ratio)*B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (F i).ratioPos,(R i).norm_map]
      exact mul_le_mul_of_nonneg_left (hB _ (hF i hx)) (mul_nonneg (abs_nonneg _) (F i).ratioPos.le)
    _ = _ := by rw [Finset.sum_mul]

/-- A harmonic polynomial trace eigenpair satisfying the derivative gate
is constant. The trace equations are needed on the whole frontier only;
Dirichlet uniqueness supplies the identities in the filled parent. -/
theorem harmonic_pair_constant_of_boundary_expansion {ι : Type*} [Fintype ι]
    (hd : 0 < d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (F : ι → ChildSimilarity d) (w : ι → ℝ)
    (hF : ∀ i, MapsTo (F i).apply (closure (Ω : Set (E d))) (closure (Ω : Set (E d))))
    (hgate : ∑ i, |w i| * (F i).ratio ≤ 1)
    {p q : E d → ℝ} (hp : p ∈ totalDegreeSpace d k) (hq : q ∈ totalDegreeSpace d k)
    (hLp : polynomialLaplacian p = 0) (hLq : polynomialLaplacian q = 0)
    (a b c₁ c₂ : ℝ) (hexp : 1 < a^2+b^2)
    (hb₁ : ∀ x ∈ frontier (Ω : Set (E d)), polynomialChildSum F w p x = a*p x-b*q x+c₁)
    (hb₂ : ∀ x ∈ frontier (Ω : Set (E d)), polynomialChildSum F w q x = b*p x+a*q x+c₂) :
    (∀ x,p x = p 0) ∧ (∀ x,q x = q 0) := by
  let P := polynomialChildSum F w p
  let Q := polynomialChildSum F w q
  let u : E d → ℝ := a • p-b • q+(fun _ => c₁)
  let v : E d → ℝ := b • p+a • q+(fun _ => c₂)
  have hP := polynomialChildSum_mem F w hp
  have hQ := polynomialChildSum_mem F w hq
  have hu : u ∈ totalDegreeSpace d k := (totalDegreeSpace d k).add_mem
    ((totalDegreeSpace d k).sub_mem ((totalDegreeSpace d k).smul_mem _ hp)
      ((totalDegreeSpace d k).smul_mem _ hq)) (const_mem d k _)
  have hv : v ∈ totalDegreeSpace d k := (totalDegreeSpace d k).add_mem
    ((totalDegreeSpace d k).add_mem ((totalDegreeSpace d k).smul_mem _ hp)
      ((totalDegreeSpace d k).smul_mem _ hq)) (const_mem d k _)
  have hLu : polynomialLaplacian u = 0 := by
    unfold u
    rw [polynomialLaplacian_add ((totalDegreeSpace d k).sub_mem
      ((totalDegreeSpace d k).smul_mem _ hp) ((totalDegreeSpace d k).smul_mem _ hq)) (const_mem d k _),
      polynomialLaplacian_sub ((totalDegreeSpace d k).smul_mem _ hp) ((totalDegreeSpace d k).smul_mem _ hq),
      polynomialLaplacian_smul _ hp,polynomialLaplacian_smul _ hq,hLp,hLq,
      polynomialLaplacian_const,smul_zero,smul_zero,sub_zero,add_zero]
  have hLv : polynomialLaplacian v = 0 := by
    unfold v
    rw [polynomialLaplacian_add ((totalDegreeSpace d k).add_mem
      ((totalDegreeSpace d k).smul_mem _ hp) ((totalDegreeSpace d k).smul_mem _ hq)) (const_mem d k _),
      polynomialLaplacian_add ((totalDegreeSpace d k).smul_mem _ hp) ((totalDegreeSpace d k).smul_mem _ hq),
      polynomialLaplacian_smul _ hp,polynomialLaplacian_smul _ hq,hLp,hLq,
      polynomialLaplacian_const,smul_zero,smul_zero,zero_add,zero_add]
  have hPu : P = u := sub_eq_zero.mp (harmonic_polynomial_zero_of_frontier_bounded hd Ω hΩ hne
    ((totalDegreeSpace d k).sub_mem hP hu)
    (by rw [polynomialLaplacian_sub hP hu,polynomialChildSum_harmonic F w hp hLp,hLu,sub_zero])
    (by intro x hx; change P x-u x = 0; exact sub_eq_zero.mpr (hb₁ x hx)))
  have hQv : Q = v := sub_eq_zero.mp (harmonic_polynomial_zero_of_frontier_bounded hd Ω hΩ hne
    ((totalDegreeSpace d k).sub_mem hQ hv)
    (by rw [polynomialLaplacian_sub hQ hv,polynomialChildSum_harmonic F w hq hLq,hLv,sub_zero])
    (by intro x hx; change Q x-v x = 0; exact sub_eq_zero.mpr (hb₂ x hx)))
  let K := closure (Ω : Set (E d))
  obtain ⟨x,hx,hmax⟩ := hΩ.isCompact_closure.exists_isMaxOn
    (hne.mono subset_closure) (pairGrad_continuous hp hq).norm.continuousOn
  let B := ‖pairGrad p q x‖
  have hB : 0 ≤ B := norm_nonneg _
  have hupper := pairGrad_child_sum_norm_le F w hp hq K hF B (fun y hy => hmax hy) x hx
  have hupper' : ‖pairGrad P Q x‖ ≤ B := hupper.trans (by simpa using mul_le_mul_of_nonneg_right hgate hB)
  have hdp := (totalDegree_contDiff hp).differentiable (by simp)
  have hdq := (totalDegree_contDiff hq).differentiable (by simp)
  have hgradP : gradient P x = a • gradient p x-b • gradient q x := by
    rw [hPu]; unfold u
    rw [physical_gradient_add ((hdp.const_smul _).sub (hdq.const_smul _)) (differentiable_const _),
      physical_gradient_const,add_zero,physical_gradient_sub (hdp.const_smul _) (hdq.const_smul _),
      physical_gradient_smul _ hdp,physical_gradient_smul _ hdq]
  have hgradQ : gradient Q x = b • gradient p x+a • gradient q x := by
    rw [hQv]; unfold v
    rw [physical_gradient_add ((hdp.const_smul _).add (hdq.const_smul _)) (differentiable_const _),
      physical_gradient_const,add_zero,physical_gradient_add (hdp.const_smul _) (hdq.const_smul _),
      physical_gradient_smul _ hdp,physical_gradient_smul _ hdq]
  have hnorm : ‖pairGrad P Q x‖^2 = (a^2+b^2)*B^2 := by
    unfold pairGrad at *
    rw [hgradP,hgradQ]
    exact pair_mix_norm_sq _ _ _ _
  have hsq := (sq_le_sq₀ (norm_nonneg _) hB).mpr hupper'
  rw [hnorm] at hsq
  have hzero : B = 0 := by
    by_contra hneB
    have hh := mul_pos (sub_pos.mpr hexp) (sq_pos_of_ne_zero hneB)
    nlinarith
  have hz (z : E d) (hz : z ∈ Ω) : pairGrad p q z = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm ((hmax (subset_closure hz)).trans (le_of_eq hzero)) (norm_nonneg _)
  have hz₁ (z : E d) (hz' : z ∈ Ω) : fderiv ℝ p z = 0 := by
    have hg := congrArg (fun v : PairGrad d => (WithLp.ofLp v).1) (hz z hz')
    apply (InnerProductSpace.toDual ℝ (E d)).symm.injective
    simpa [pairGrad,gradient] using hg
  have hz₂ (z : E d) (hz' : z ∈ Ω) : fderiv ℝ q z = 0 := by
    have hg := congrArg (fun v : PairGrad d => (WithLp.ofLp v).2) (hz z hz')
    apply (InnerProductSpace.toDual ℝ (E d)).symm.injective
    simpa [pairGrad,gradient] using hg
  exact ⟨totalDegree_constant_of_fderiv_zero_on_open hp Ω.isOpen hne hz₁,
    totalDegree_constant_of_fderiv_zero_on_open hq Ω.isOpen hne hz₂⟩
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (S : (G.meshResponseFrame g k hk).FixedResponse)

/-- Recover every raw trace evaluation from a single actual polynomial
representative. This is a statement about the root and child maps used
by the canonical producer, not an equality of unrelated trace spaces. -/
theorem stationary_global_polynomial_trace (x : G.Trace g k) (p : E d → ℝ)
    (hp : ∀ s : G.Cell, ((G.stationaryFrameLinear g k hk S x).val s).val = p) :
    (∀ ξ : G.Boundary, x.val ξ = p ξ.val) ∧
    (∀ (i : Fin G.count) (ξ : G.Boundary),
      (((G.meshResponseFrame g k hk).transfer S i) x).val ξ =
        p ((G.child i).apply ξ.val)-p ((G.child i).apply g.anchor.val)) := by
  let F := G.meshResponseFrame g k hk
  constructor
  · intro ξ
    have he := congrArg (fun t : G.Trace g k => t.val ξ) (F.lift_trace S.S S.psd x)
    change ((G.stationaryFrameLinear g k hk S x).val (g.rootCell ξ)).val ξ.val = x.val ξ at he
    rw [hp] at he
    exact he.symm
  · intro i ξ
    change ((G.stationaryFrameLinear g k hk S x).val (g.childCell i ξ)).val ((G.child i).apply ξ.val) -
      ((G.stationaryFrameLinear g k hk S x).val (g.childCell i g.anchor)).val
        ((G.child i).apply g.anchor.val) = _
    simp only [hp]

theorem rootTrace_anchor_zero (x : G.Trace g k) : x.val g.anchor = 0 := by
  obtain ⟨u,hu⟩ := x.property
  have h := LinearMap.mem_ker.mp u.property
  rw [← hu]
  exact h

/-- The physical end of H §5.1: two global harmonic representatives
for the actual stationary components contradict expansion. The only
extra hypothesis here is the separately proved continuation conclusion. -/
theorem stationary_expanding_pair_not_global_harmonic
    (hd : 2 ≤ d) (β : Fin G.count → ℝ)
    (hgate : ∑ i, (G.child i).ratio^(d-2)*|β i| * (G.child i).ratio ≤ 1)
    (P : ExpandingPair (childSum ((G.meshResponseFrame g k hk).transfer S)
      (fun i => (G.meshResponseFrame g k hk).weight i*β i)))
    {p q : E d → ℝ} (hp : p ∈ totalDegreeSpace d k) (hq : q ∈ totalDegreeSpace d k)
    (hLp : polynomialLaplacian p = 0) (hLq : polynomialLaplacian q = 0)
    (hpx : ∀ s : G.Cell, ((G.stationaryFrameLinear g k hk S P.x).val s).val = p)
    (hqy : ∀ s : G.Cell, ((G.stationaryFrameLinear g k hk S P.y).val s).val = q) : False := by
  let F := G.meshResponseFrame g k hk
  let w : Fin G.count → ℝ := fun i => F.weight i*β i
  have hx := G.stationary_global_polynomial_trace g k hk S P.x p hpx
  have hy := G.stationary_global_polynomial_trace g k hk S P.y q hqy
  have hbound : Bornology.IsBounded (G.parent : Set (E d)) :=
    G.outerBounded.subset (subset_closure.trans G.parentCompactInOuter)
  have hmaps : ∀ i, MapsTo (G.child i).apply (closure (G.parent : Set (E d)))
      (closure (G.parent : Set (E d))) := by
    intro i z hz
    exact subset_closure (G.childInterior i (mem_image_of_mem _ hz))
  have hweights : ∑ i, |w i| * (G.child i).ratio ≤ 1 := by
    have he (i : Fin G.count) : |w i| = (G.child i).ratio^(d-2)*|β i| := by
      dsimp [w,F,meshResponseFrame,responseFrame]
      rw [abs_mul,abs_of_nonneg (pow_nonneg (G.child i).ratioPos.le _)]
    simp_rw [he]
    exact hgate
  let c₁ := ∑ i,w i*p ((G.child i).apply g.anchor.val)
  let c₂ := ∑ i,w i*q ((G.child i).apply g.anchor.val)
  have hb₁ : ∀ z ∈ frontier (G.parent : Set (E d)),
      polynomialChildSum G.child w p z = P.a*p z-P.b*q z+c₁ := by
    intro z hz
    let ξ : G.Boundary := ⟨z,hz⟩
    have he := congrArg (fun t : G.Trace g k => t.val ξ) P.first
    simp only [childSum, LinearMap.sum_apply, LinearMap.smul_apply] at he
    change (∑ i,w i • F.transfer S i P.x).val ξ =
      (P.a • P.x-P.b • P.y).val ξ at he
    have he' : (∑ i,w i*(p ((G.child i).apply z)-p ((G.child i).apply g.anchor.val))) =
        P.a*p z-P.b*q z := by
      simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,
        Submodule.coe_sub,Pi.sub_apply,smul_eq_mul,hx.1 ξ,hy.1 ξ,hx.2, F] using! he
    simp_rw [mul_sub] at he'
    rw [Finset.sum_sub_distrib] at he'
    simp only [polynomialChildSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    exact sub_eq_iff_eq_add.mp he'
  have hb₂ : ∀ z ∈ frontier (G.parent : Set (E d)),
      polynomialChildSum G.child w q z = P.b*p z+P.a*q z+c₂ := by
    intro z hz
    let ξ : G.Boundary := ⟨z,hz⟩
    have he := congrArg (fun t : G.Trace g k => t.val ξ) P.second
    simp only [childSum, LinearMap.sum_apply, LinearMap.smul_apply] at he
    change (∑ i,w i • F.transfer S i P.y).val ξ =
      (P.b • P.x+P.a • P.y).val ξ at he
    have he' : (∑ i,w i*(q ((G.child i).apply z)-q ((G.child i).apply g.anchor.val))) =
        P.b*p z+P.a*q z := by
      simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,
        Submodule.coe_add,Pi.add_apply,smul_eq_mul,hx.1 ξ,hy.1 ξ,hy.2, F] using! he
    simp_rw [mul_sub] at he'
    rw [Finset.sum_sub_distrib] at he'
    simp only [polynomialChildSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    exact sub_eq_iff_eq_add.mp he'
  obtain ⟨hpconst,hqconst⟩ := harmonic_pair_constant_of_boundary_expansion
    (by omega : 0 < d) G.parent hbound G.parentNonempty G.child w hmaps hweights hp hq hLp hLq
    P.a P.b c₁ c₂ P.expands hb₁ hb₂
  have hxzero : P.x = 0 := by
    apply Subtype.ext
    funext ξ
    change P.x.val ξ = 0
    rw [hx.1 ξ,hpconst,← hpconst g.anchor.val,← hx.1 g.anchor]
    exact G.rootTrace_anchor_zero g k P.x
  have hyzero : P.y = 0 := by
    apply Subtype.ext
    funext ξ
    change P.y.val ξ = 0
    rw [hy.1 ξ,hqconst,← hqconst g.anchor.val,← hy.1 g.anchor]
    exact G.rootTrace_anchor_zero g k P.y
  exact P.nonzero.elim (fun h => h hxzero) (fun h => h hyzero)
end PhysicalFrameGeometry
end RitzPk
