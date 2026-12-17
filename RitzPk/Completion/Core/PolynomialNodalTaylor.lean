import RitzPk.Completion.Core.CoordinateDefectBounds
import RitzMain.Geometry.FirstOrderRemainder

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.PolynomialNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric MeasureTheory Filter
open scoped Classical BigOperators NNReal ENNReal Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def sampledPolynomial (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ)
    (i : Fin M.n) : totalDegreeSpace d k :=
  latticeLift (CompatibleNodal.referenceBasis M i) (fun a => f (physicalNode M i a))

def sampledPiece (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ)
    (i : Fin M.n) (x : E d) : ℝ :=
  (sampledPolynomial M k f i).val ((M.T i).inverse x)

theorem latticeCardinal_sum (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hk : 0<k) (x : E d) :
    (∑ a : BaryIndex d k, (latticeCardinal b a).val x) = 1 := by
  have h := congrArg (fun p : totalDegreeSpace d k => p.val x)
    (lattice_reproduce b hk (⟨fun _ => 1,const_mem d k 1⟩ : totalDegreeSpace d k))
  simpa only [latticeLift,latticeEval,LinearMap.coe_mk,AddHom.coe_mk,
    Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,one_mul] using h

theorem sampledPiece_eq_sum (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ)
    (i : Fin M.n) (x : E d) :
    sampledPiece M k f i x = ∑ a : BaryIndex d k,
      f (physicalNode M i a) *
        (latticeCardinal (CompatibleNodal.referenceBasis M i) a).val ((M.T i).inverse x) := by
  simp only [sampledPiece,sampledPolynomial,latticeLift,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,
    Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem coordinateField_eq_node_sum (M : MappedMesh Ω) (k : ℕ)
    (i : Fin M.n) (x : E d) :
    coordinateField M k i x = ∑ a : BaryIndex d k,
      (latticeCardinal (CompatibleNodal.referenceBasis M i) a).val ((M.T i).inverse x) •
        physicalNode M i a := by
  rw [coordinateField_eq]
  ext t
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) t
  change _ = L (∑ a : BaryIndex d k,
    (latticeCardinal (CompatibleNodal.referenceBasis M i) a).val ((M.T i).inverse x) • physicalNode M i a)
  rw [map_sum]
  simp only [map_smul, L, PiLp.proj_apply]
  simp only [coordinatePolynomial,latticeLift,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Submodule.coe_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,PiLp.toLp_apply,
    PiLp.smul_apply,mul_comm]

theorem exists_cardinalModel_value_bound (d k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ a : BaryIndex d k,
      ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1, |cardinalModel d k a z|≤C := by
  have hbound (a : BaryIndex d k) : ∃ C : ℝ,
      ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1, |cardinalModel d k a z|≤C := by
    simpa only [Real.norm_eq_abs] using
      isCompact_Icc.exists_bound_of_continuousOn
        (cardinalModel_smooth d k a).continuous.continuousOn
  choose C hC using hbound
  let B : ℝ := 1+∑ a : BaryIndex d k, |C a|
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro a z hz
  exact (hC a z hz).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg (C j)) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one)))

theorem latticeCardinal_value_le
    {C : ℝ}
    (bound : ∀ a : BaryIndex d k, ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1,
      |cardinalModel d k a z|≤C)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (a : BaryIndex d k) {x : E d} (hx : x∈convexHull ℝ (range b)) :
    |(latticeCardinal b a).val x|≤C :=
  bound a (barycentricMap b x) (barycentric_mem_cube b hx)

theorem sampledPiece_value_error (k : ℕ)
    {C : ℝ} (hC : 0≤C)
    (bound : ∀ a : BaryIndex d k, ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1,
      |cardinalModel d k a z|≤C)
    (M : MappedMesh Ω) (hk : 0<k) (i : Fin M.n)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {x : E d} (hx : x∈(M.T i).cell) :
    ‖sampledPiece M k f i x-f x‖ ≤
      (Fintype.card (BaryIndex d k) : ℝ)*C*(L : ℝ)*diam (M.T i).cell := by
  let b := CompatibleNodal.referenceBasis M i
  let ξ := (M.T i).inverse x
  have hξ : ξ∈convexHull ℝ (range b) := by
    rw [CompatibleNodal.referenceBasis_hull]
    exact (M.T i).mapsInverse hx
  have he : sampledPiece M k f i x-f x = ∑ a : BaryIndex d k,
      (f (physicalNode M i a)-f x)*(latticeCardinal b a).val ξ := by
    rw [sampledPiece_eq_sum]
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
      latticeCardinal_sum b hk ξ,mul_one,b,ξ]
  rw [he]
  calc
    _ ≤ ∑ a : BaryIndex d k,
        ‖(f (physicalNode M i a)-f x)*(latticeCardinal b a).val ξ‖ := norm_sum_le _ _
    _ ≤ ∑ _a : BaryIndex d k, ((L : ℝ)*diam (M.T i).cell)*C := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul,Real.norm_eq_abs ((latticeCardinal b a).val ξ)]
      apply mul_le_mul _ (latticeCardinal_value_le bound b a hξ)
        (abs_nonneg _) (by positivity)
      rw [← dist_eq_norm]
      exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (dist_le_diam_of_mem (M.T i).compactCell.isBounded (physicalNode_mem M i hk a) hx)
        L.coe_nonneg)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

def physicalRemainder (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ)
    (i : Fin M.n) (x : E d) (L : E d →L[ℝ] ℝ) : BaryIndex d k → ℝ :=
  fun a => f (physicalNode M i a)-f x-L (physicalNode M i a-x)

/-- The affine part is exactly evaluated on the interpolated coordinate
field.  The nonlinear physical map is never replaced by an affine map. -/
theorem sampledPiece_firstOrder (M : MappedMesh Ω) (k : ℕ) (hk : 0<k)
    (f : E d → ℝ) (i : Fin M.n) (x : E d) (L : E d →L[ℝ] ℝ) :
    sampledPiece M k f i = fun y => f x + L (coordinateField M k i y-x) +
      (latticeLift (CompatibleNodal.referenceBasis M i)
        (physicalRemainder M k f i x L)).val ((M.T i).inverse y) := by
  funext y
  rw [sampledPiece_eq_sum,coordinateField_eq_node_sum]
  simp only [map_sub,map_sum,map_smul,latticeLift,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,
    Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,physicalRemainder]
  simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    latticeCardinal_sum (CompatibleNodal.referenceBasis M i) hk]
  simp only [mul_one]
  have hcomm : (∑ a : BaryIndex d k,
      (latticeCardinal (CompatibleNodal.referenceBasis M i) a).val ((M.T i).inverse y) *
        L (physicalNode M i a)) = ∑ a : BaryIndex d k,
      L (physicalNode M i a) *
        (latticeCardinal (CompatibleNodal.referenceBasis M i) a).val ((M.T i).inverse y) := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hcomm]
  ring

theorem physicalRemainder_le (M : MappedMesh Ω) (k : ℕ) (hk : 0<k)
    (i : Fin M.n) {f : E d → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ≥0} (hC : LipschitzWith C (fderiv ℝ f))
    {x : E d} (hx : x∈(M.T i).cell) (a : BaryIndex d k) :
    |physicalRemainder M k f i x (fderiv ℝ f x) a| ≤ (C : ℝ)*(diam (M.T i).cell)^2 := by
  have h := first_order_remainder_le_of_lipschitz_fderiv
    (convex_univ : Convex ℝ (univ : Set (E d))) (fun z _ => hf z)
    hC.lipschitzOnWith (mem_univ x) (mem_univ (physicalNode M i a))
  have hdist : ‖physicalNode M i a-x‖≤diam (M.T i).cell := by
    simpa only [dist_eq_norm] using dist_le_diam_of_mem
      (M.T i).compactCell.isBounded (physicalNode_mem M i hk a) hx
  exact h.trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) diam_nonneg).mpr hdist) C.coe_nonneg)

theorem sampledPiece_hasFDerivAt (M : MappedMesh Ω) (k : ℕ)
    (f : E d → ℝ) (i : Fin M.n) {x : E d}
    (hx : DifferentiableAt ℝ (M.T i).inverse x) :
    HasFDerivAt (sampledPiece M k f i)
      ((fderiv ℝ (sampledPolynomial M k f i).val ((M.T i).inverse x)).comp
        (fderiv ℝ (M.T i).inverse x)) x :=
  ((totalDegree_contDiff (sampledPolynomial M k f i).property).differentiable
    (by simp) ((M.T i).inverse x)).hasFDerivAt.comp x hx.hasFDerivAt

/-- Exact derivative decomposition before taking norms.  All Taylor
data are frozen at x when the auxiliary function is differentiated. -/
theorem sampledPiece_fderiv_error_identity (M : MappedMesh Ω) (k : ℕ)
    (hk : 0<k) (f : E d → ℝ) (i : Fin M.n) {x : E d}
    (hx : DifferentiableAt ℝ (M.T i).inverse x) :
    fderiv ℝ (sampledPiece M k f i) x-fderiv ℝ f x =
      (fderiv ℝ f x).comp
        (fderiv ℝ (coordinateField M k i) x-ContinuousLinearMap.id ℝ (E d)) +
      (fderiv ℝ (latticeLift (CompatibleNodal.referenceBasis M i)
        (physicalRemainder M k f i x (fderiv ℝ f x))).val ((M.T i).inverse x)).comp
          (fderiv ℝ (M.T i).inverse x) := by
  let q := latticeLift (CompatibleNodal.referenceBasis M i)
    (physicalRemainder M k f i x (fderiv ℝ f x))
  have hX := coordinateField_hasFDerivAt M k i hx
  have hq := ((totalDegree_contDiff q.property).differentiable
    (by simp) ((M.T i).inverse x)).hasFDerivAt.comp x hx.hasFDerivAt
  have hlin := (fderiv ℝ f x).hasFDerivAt.comp x (hX.sub_const x)
  have hsum := (hlin.const_add (f x)).add hq
  have hder := hsum.fderiv
  change fderiv ℝ (fun y => f x + fderiv ℝ f x (coordinateField M k i y - x) + q.val ((M.T i).inverse y)) x = _ at hder
  rw [← sampledPiece_firstOrder M k hk f i x (fderiv ℝ f x)] at hder
  rw [hder,← hX.fderiv]
  ext v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_sub]
  ring

/-- Local inverse control is used only in the quadratic remainder.
The first-order error keeps the literal coordinate defect unchanged. -/
theorem sampledPiece_fderiv_error_le (k : ℕ)
    {C : ℝ} (hC : 0≤C)
    (bound : ∀ a : BaryIndex d k, ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1,
      ‖fderiv ℝ (cardinalModel d k a) z‖≤C)
    (M : MappedMesh Ω) (hk : 0<k) (i : Fin M.n)
    {f : E d → ℝ} (hf : Differentiable ℝ f) {D : ℝ≥0}
    (hD : LipschitzWith D (fderiv ℝ f))
    {r L : ℝ} (hr : 0<r) (hL : 0≤L)
    (href : r≤physicalInradius (M.T i).refCell)
    {x : E d} (hx : x∈(M.T i).cell)
    (hdiff : DifferentiableAt ℝ (M.T i).inverse x)
    (hinverse : diam (M.T i).cell*‖fderiv ℝ (M.T i).inverse x‖≤L) :
    ‖fderiv ℝ (sampledPiece M k f i) x-fderiv ℝ f x‖ ≤
      ‖fderiv ℝ f x‖*
        ‖fderiv ℝ (coordinateField M k i) x-ContinuousLinearMap.id ℝ (E d)‖ +
      ((Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r)*(D : ℝ)*L)*
        diam (M.T i).cell := by
  let A : ℝ := (Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r)
  let h : ℝ := diam (M.T i).cell
  have hA : 0≤A := by dsimp only [A]; positivity
  have hq := latticeLift_derivative_le hC (by positivity : 0≤(D : ℝ)*h^2)
    bound M i hr href (physicalRemainder M k f i x (fderiv ℝ f x))
      (physicalRemainder_le M k hk i hf hD hx) ((M.T i).mapsInverse hx)
  have hrhs :
      ‖(fderiv ℝ (latticeLift (CompatibleNodal.referenceBasis M i)
        (physicalRemainder M k f i x (fderiv ℝ f x))).val ((M.T i).inverse x)).comp
          (fderiv ℝ (M.T i).inverse x)‖ ≤ A*(D : ℝ)*L*h := by
    calc
      _ ≤ ‖fderiv ℝ (latticeLift (CompatibleNodal.referenceBasis M i)
          (physicalRemainder M k f i x (fderiv ℝ f x))).val ((M.T i).inverse x)‖*
            ‖fderiv ℝ (M.T i).inverse x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (A*((D : ℝ)*h^2))*‖fderiv ℝ (M.T i).inverse x‖ :=
        mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = (A*(D : ℝ)*h)*(h*‖fderiv ℝ (M.T i).inverse x‖) := by ring
      _ ≤ (A*(D : ℝ)*h)*L := mul_le_mul_of_nonneg_left hinverse (by positivity)
      _ = A*(D : ℝ)*L*h := by ring
  rw [sampledPiece_fderiv_error_identity M k hk f i hdiff]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) hrhs)

theorem sampledPiece_gradient_error_sq (k : ℕ)
    {C : ℝ} (hC : 0≤C)
    (bound : ∀ a : BaryIndex d k, ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1,
      ‖fderiv ℝ (cardinalModel d k a) z‖≤C)
    (R : FixedRealization Ω) (hk : 0<k) (i : Fin R.mesh.n)
    {f : E d → ℝ} {B D : ℝ≥0} (hB : LipschitzWith B f)
    (hf : Differentiable ℝ f) (hD : LipschitzWith D (fderiv ℝ f))
    {r L H : ℝ} (hr : 0<r) (hL : 0≤L) (hH : 0≤H)
    (href : r≤physicalInradius (R.mesh.T i).refCell)
    (hdiam : diam (R.mesh.T i).cell≤H)
    (hinverse : ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      diam (R.mesh.T i).cell*‖fderiv ℝ (R.mesh.T i).inverse x‖≤L) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖gradient (sampledPiece R.mesh k f i) x-gradient f x‖^2 ≤
        2*(((Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r)*
          (D : ℝ)*L)*H)^2 +
        2*(B : ℝ)^2*
          ‖fderiv ℝ (coordinateField R.mesh k i) x-ContinuousLinearMap.id ℝ (E d)‖^2 := by
  filter_upwards [hinverse,CompatibleNodal.ae_inverse_differentiable R i,
    ae_restrict_mem (R.mesh.T i).compactCell.measurableSet] with x hx hdif hcell
  let A : ℝ := (Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r)*(D : ℝ)*L
  let e : ℝ := ‖fderiv ℝ (coordinateField R.mesh k i) x-ContinuousLinearMap.id ℝ (E d)‖
  have hA : 0≤A := by dsimp only [A]; positivity
  have he : 0≤e := norm_nonneg _
  have h := sampledPiece_fderiv_error_le k hC bound R.mesh hk i hf hD
    hr hL href hcell hdif hx
  have hn : ‖gradient (sampledPiece R.mesh k f i) x-gradient f x‖ ≤ (B : ℝ)*e+A*H := by
    have hnorm : ‖gradient (sampledPiece R.mesh k f i) x-gradient f x‖ =
        ‖fderiv ℝ (sampledPiece R.mesh k f i) x-fderiv ℝ f x‖ := by
      simp only [gradient,← map_sub,LinearIsometryEquiv.norm_map]
    rw [hnorm]
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hB) he)
      (mul_le_mul_of_nonneg_left hdiam hA))
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
  have hsum : ((B : ℝ)*e+A*H)^2 ≤ 2*(A*H)^2+2*(B : ℝ)^2*e^2 := by
    nlinarith [sq_nonneg ((B : ℝ)*e-A*H)]
  exact hs.trans hsum

end RitzPk.Completion.PolynomialNodal
