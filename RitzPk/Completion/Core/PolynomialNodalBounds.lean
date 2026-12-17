import RitzPk.Polynomial.BarycentricNodes
import RitzPk.Completion.Core.CompatibleNodalError
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.PolynomialNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric
open scoped Classical BigOperators Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Use the full order in WithTop ℕ∞. The protected scalar lemma
supplies the embedded smooth order. Here the actual finite products
also give the stronger order required by the existing interface. -/
theorem top_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} (s : Finset ι) (f : ι → V → ℝ)
    (h : ∀ i, ContDiff ℝ ⊤ (f i)) : ContDiff ℝ ⊤ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : V => (1 : ℝ)))
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem top_polynomial {f : E d → ℝ} (h : f ∈ totalDegreeSpace d k) : ContDiff ℝ ⊤ f := by
  obtain ⟨c,rfl⟩ := (mem_totalDegreeSpace_iff f).mp h
  have hcoord (i : Fin d) : ContDiff ℝ ⊤ (fun x : E d => x i) := by
    simpa only [PiLp.proj_apply] using!
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff :
        ContDiff ℝ ⊤ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i))
  unfold evalPolynomial
  apply ContDiff.sum
  intro a _
  apply contDiff_const.mul
  exact top_product Finset.univ (fun i (x : E d) => x i ^ exponent a i)
    (fun i => (hcoord i).pow _)

def cardinalModel (d k : ℕ) (a : BaryIndex d k) (z : Fin (d+1) → ℝ) : ℝ :=
  ∏ t, cardinalFactor (mass a t) ((k : ℝ)*z t)

theorem cardinalModel_smooth (d k : ℕ) (a : BaryIndex d k) :
    ContDiff ℝ ⊤ (cardinalModel d k a) := by
  unfold cardinalModel cardinalFactor
  apply top_product
  intro t
  apply ContDiff.div_const
  apply top_product
  intro s
  have ht : ContDiff ℝ ⊤ (fun z : Fin (d+1) → ℝ => z t) := contDiff_pi.mp contDiff_id t
  exact (contDiff_const.mul ht).sub contDiff_const

theorem exists_cardinalModel_bound (d k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ a : BaryIndex d k,
      ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1,
        ‖fderiv ℝ (cardinalModel d k a) z‖ ≤ C := by
  have hbound (a : BaryIndex d k) : ∃ C : ℝ,
      ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1,
        ‖fderiv ℝ (cardinalModel d k a) z‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((cardinalModel_smooth d k a).continuous_fderiv (by simp)).continuousOn
  choose C hC using hbound
  let B : ℝ := 1+∑ a : BaryIndex d k, |C a|
  have hB : 0<B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro a z hz
  calc
    _ ≤ C a := hC a z hz
    _ ≤ |C a| := le_abs_self _
    _ ≤ ∑ a : BaryIndex d k, |C a| :=
      Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg (C j)) (Finset.mem_univ a)
    _ ≤ B := by dsimp only [B]; linarith

def barycentricMap (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (x : E d) : Fin (d+1) → ℝ := fun a => b.coord a x

def barycentricDerivative (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    E d →L[ℝ] (Fin (d+1) → ℝ) := ContinuousLinearMap.pi (coordDerivative b)

theorem barycentric_hasFDerivAt (b : AffineBasis (Fin (d+1)) ℝ (E d)) (x : E d) :
    HasFDerivAt (barycentricMap b) (barycentricDerivative b) x := by
  apply hasFDerivAt_pi.mpr
  intro a
  exact (⟨b.coord a,(b.coord a).continuous_of_finiteDimensional⟩ :
    E d →ᴬ[ℝ] ℝ).hasFDerivAt

theorem barycentric_mem_cube (b : AffineBasis (Fin (d+1)) ℝ (E d))
    {x : E d} (hx : x ∈ convexHull ℝ (range b)) :
    barycentricMap b x ∈ Icc (0 : Fin (d+1) → ℝ) 1 := by
  refine ⟨fun a => coord_nonneg b hx a,?_⟩
  intro a
  change b.coord a x ≤ 1
  rw [← b.sum_coord_apply_eq_one x]
  exact Finset.single_le_sum (fun t _ => coord_nonneg b hx t) (Finset.mem_univ a)

theorem barycentricDerivative_norm_le (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ‖barycentricDerivative b‖ ≤ ∑ a, ‖coordDerivative b a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  change ‖coordDerivative b a v‖ ≤ _
  exact (coordDerivative b a).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a))
      (norm_nonneg v))

theorem latticeCardinal_fderiv (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (a : BaryIndex d k) (x : E d) :
    fderiv ℝ (latticeCardinal b a).val x =
      (fderiv ℝ (cardinalModel d k a) (barycentricMap b x)).comp
        (barycentricDerivative b) := by
  have h := ((cardinalModel_smooth d k a).differentiable (by simp)
    (barycentricMap b x)).hasFDerivAt.comp x (barycentric_hasFDerivAt b x)
  exact h.fderiv

theorem latticeCardinal_derivative_le
    {C : ℝ} (hC : 0≤C)
    (bound : ∀ a : BaryIndex d k, ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1,
      ‖fderiv ℝ (cardinalModel d k a) z‖ ≤ C)
    (M : MappedMesh Ω) (i : Fin M.n) {r : ℝ} (hr : 0<r)
    (hball : r ≤ physicalInradius (M.T i).refCell)
    (a : BaryIndex d k) {x : E d} (hx : x ∈ (M.T i).refCell) :
    ‖fderiv ℝ (latticeCardinal (CompatibleNodal.referenceBasis M i) a).val x‖ ≤
      C*(((d+1 : ℕ) : ℝ)/r) := by
  let b := CompatibleNodal.referenceBasis M i
  have hx' : x ∈ convexHull ℝ (range b) := by
    rwa [CompatibleNodal.referenceBasis_hull]
  rw [latticeCardinal_fderiv]
  calc
    _ ≤ ‖fderiv ℝ (cardinalModel d k a) (barycentricMap b x)‖ *
        ‖barycentricDerivative b‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C*‖barycentricDerivative b‖ :=
      mul_le_mul_of_nonneg_right (bound a _ (barycentric_mem_cube b hx')) (norm_nonneg _)
    _ ≤ C*(((d+1 : ℕ) : ℝ)/r) := mul_le_mul_of_nonneg_left
      ((barycentricDerivative_norm_le b).trans
        (CompatibleNodal.reference_coord_sum_le M i hr hball)) hC

theorem latticeLift_fderiv (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (c : BaryIndex d k → ℝ) (x : E d) :
    fderiv ℝ (latticeLift b c).val x =
      ∑ a, c a • fderiv ℝ (latticeCardinal b a).val x := by
  have h (a : BaryIndex d k) :=
    ((totalDegree_contDiff (latticeCardinal b a).property).differentiable (by simp) x).hasFDerivAt.const_smul (c a)
  change fderiv ℝ (∑ a, c a • latticeCardinal b a).val x = _
  simp only [Submodule.coe_sum,Submodule.coe_smul]
  exact (HasFDerivAt.sum (u := Finset.univ) (fun a _ => h a)).fderiv

/-- The uniform constant is finite because the complete degree-k node
set is finite. It has no dependence on the number of cells. -/
theorem latticeLift_derivative_le
    {C B : ℝ} (hC : 0≤C) (hB : 0≤B)
    (bound : ∀ a : BaryIndex d k, ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1,
      ‖fderiv ℝ (cardinalModel d k a) z‖ ≤ C)
    (M : MappedMesh Ω) (i : Fin M.n) {r : ℝ} (hr : 0<r)
    (hball : r ≤ physicalInradius (M.T i).refCell)
    (c : BaryIndex d k → ℝ) (hc : ∀ a, |c a|≤B)
    {x : E d} (hx : x ∈ (M.T i).refCell) :
    ‖fderiv ℝ (latticeLift (CompatibleNodal.referenceBasis M i) c).val x‖ ≤
      (Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r)*B := by
  rw [latticeLift_fderiv]
  calc
    _ ≤ ∑ a, ‖c a • fderiv ℝ
        (latticeCardinal (CompatibleNodal.referenceBasis M i) a).val x‖ := norm_sum_le _ _
    _ ≤ ∑ _a : BaryIndex d k, B*(C*(((d+1 : ℕ) : ℝ)/r)) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hc a) (latticeCardinal_derivative_le hC bound M i hr hball a hx)
        (norm_nonneg _) hB
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- Subtracting a constant from all full-lattice nodal values changes
only the constant polynomial. Thus derivative estimates pay the physical
diameter, not the absolute position of a distant cell. -/
theorem latticeLift_sub_constant (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hk : 0<k) (c : BaryIndex d k → ℝ) (a : ℝ) :
    (latticeLift b (fun t => c t-a)).val = fun x => (latticeLift b c).val x-a := by
  have he : latticeLift b (fun t => c t-a) =
      latticeLift b c - ⟨fun _ => a,const_mem d k a⟩ := by
    apply latticeEval_injective b hk
    rw [latticeEval_lift b hk,map_sub,latticeEval_lift b hk]
    rfl
  exact congrArg Subtype.val he

theorem latticeLift_fderiv_sub_constant (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hk : 0<k) (c : BaryIndex d k → ℝ) (a : ℝ) (x : E d) :
    fderiv ℝ (latticeLift b c).val x =
      fderiv ℝ (latticeLift b (fun t => c t-a)).val x := by
  rw [latticeLift_sub_constant b hk c a]
  exact (fderiv_sub_const a).symm

end RitzPk.Completion.PolynomialNodal
