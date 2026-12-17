import V09Audit.BandFormula
import V09Audit.Cells
import RitzPk.Completion.Planar.SourceMidpointCoercivity
import RitzPk.Completion.Planar.BellmanForms

noncomputable section
set_option autoImplicit false

namespace RitzPk.BandPerturb
open RitzMain.Analysis.Sobolev Set MeasureTheory RitzPk.Completion.Planar

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}

private theorem integrate_action {K : Set (E 2)} (hK : IsCompact K)
    (A : E 2 → RealAction Z) (hs : ∀ u, actionSymmetric (A u))
    (hc : ∀ z w, Continuous (fun u => A u z w)) :
    ∃ D : RealAction Z, actionSymmetric D ∧ ∀ z w, D z w = ∫ u in K, A u z w := by
  have hi (z w) : IntegrableOn (fun u => A u z w) K :=
    (hc z w).continuousOn.integrableOn_compact hK
  let D : RealAction Z := LinearMap.mk₂ ℝ (fun z w => ∫ u in K, A u z w)
    (by intro x y z; simp only [map_add,LinearMap.add_apply]; exact integral_add (hi x z) (hi y z))
    (by intro c x y; simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,integral_const_mul])
    (by intro x y z; simp only [map_add]; exact integral_add (hi x y) (hi x z))
    (by intro c x y; simp only [map_smul,smul_eq_mul,integral_const_mul])
  refine ⟨D,?_,fun _ _ => rfl⟩
  intro z w
  exact setIntegral_congr_fun hK.measurableSet (fun u _ => hs u z w)

private def polyDir (v u : E 2) : totalDegreeSpace 2 k →ₗ[ℝ] ℝ where
  toFun q := directional v q.val u
  map_add' q r := congrFun (directional_add v
    ((totalDegree_contDiff q.property).differentiable (by simp))
    ((totalDegree_contDiff r.property).differentiable (by simp))) u
  map_smul' c q := congrFun (directional_smul v c
    ((totalDegree_contDiff q.property).differentiable (by simp))) u

private def pair (f g : Z →ₗ[ℝ] ℝ) : RealAction Z := f.smulRight g

private theorem pair_apply (f g : Z →ₗ[ℝ] ℝ) (z w : Z) : pair f g z w = f z * g w := rfl

/-- The exact divided strip integrand in material coordinates. -/
def stripIntegrand (l a d t : ℝ) (p : totalDegreeSpace 1 k) (V : totalDegreeSpace 2 k)
    (u : E 2) : ℝ :=
  let f := lineValue (lineDerivative p) (u 0)
  let b := stripDerivativeT V.val u
  let c := stripDerivativeR V.val u
  l*(f+t*b)^2/(1+t*d) + (1+t*d)/l*(c-a*(f+t*b)/(1+t*d))^2

private theorem single_cell {K : Set (E 2)} (hK : IsCompact K)
    {l : ℝ} (hl : 0 < l) (a d : ℝ) (P : Z →ₗ[ℝ] totalDegreeSpace 1 k)
    (V : Z →ₗ[ℝ] totalDegreeSpace 2 k) :
    ∃ A B C : RealAction Z, actionSymmetric A ∧ actionSymmetric B ∧ actionSymmetric C ∧
      ∀ t : ℝ, 0 < 1+t*d → ∀ z : Z,
      (∫ u in K, stripIntegrand l a d t (P z) (V z) u) =
        A z z + t/(1+t*d)*(B z z + t*C z z) := by
  let f := fun u : E 2 => ((lineEval k (u 0)).comp (lineDerivativeLinear k)).comp P
  let b := fun u => (polyDir stripDirectionT u).comp V
  let c := fun u => (polyDir stripDirectionR u).comp V
  let g := fun u => c u - a • f u
  let h := fun u => d • c u - a • b u
  let A := fun u => l • pair (f u) (f u) + l⁻¹ • pair (g u) (g u)
  let B := fun u => l • (pair (f u) (b u) + pair (b u) (f u)) +
    l⁻¹ • (pair (g u) (h u) + pair (h u) (g u)) - d • A u
  let C := fun u => l • pair (b u) (b u) + l⁻¹ • pair (h u) (h u)
  have hf (z : Z) : Continuous (fun u => f u z) :=
    (lineValue_continuous (lineDerivative (P z))).comp (coordinate_contDiff 2 0).continuous
  have hb (z : Z) : Continuous (fun u => b u z) := stripDerivativeT_continuous (V z)
  have hc (z : Z) : Continuous (fun u => c u z) := stripDerivativeR_continuous (V z)
  have hg (z : Z) : Continuous (fun u => g u z) := (hc z).sub ((hf z).const_mul a)
  have hh (z : Z) : Continuous (fun u => h u z) :=
    ((hc z).const_mul d).sub ((hb z).const_mul a)
  have hA (z w : Z) : Continuous (fun u => A u z w) :=
    (((hf z).mul (hf w)).const_mul l).add (((hg z).mul (hg w)).const_mul l⁻¹)
  have hB (z w : Z) : Continuous (fun u => B u z w) :=
    ((((hf z).mul (hb w)).add ((hb z).mul (hf w))).const_mul l |>.add
      ((((hg z).mul (hh w)).add ((hh z).mul (hg w))).const_mul l⁻¹)).sub ((hA z w).const_mul d)
  have hC (z w : Z) : Continuous (fun u => C u z w) :=
    (((hb z).mul (hb w)).const_mul l).add (((hh z).mul (hh w)).const_mul l⁻¹)
  have sA (u) : actionSymmetric (A u) := by
    intro z w
    simp only [A,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,pair_apply]
    ring
  have sB (u) : actionSymmetric (B u) := by
    intro z w
    simp only [B,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      pair_apply,sA u z w]
    ring
  have sC (u) : actionSymmetric (C u) := by
    intro z w
    simp only [C,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,pair_apply]
    ring
  obtain ⟨A₀,s₀,e₀⟩ := integrate_action hK A sA hA
  obtain ⟨A₁,s₁,e₁⟩ := integrate_action hK B sB hB
  obtain ⟨A₂,s₂,e₂⟩ := integrate_action hK C sC hC
  refine ⟨A₀,A₁,A₂,s₀,s₁,s₂,fun t ht z => ?_⟩
  have eq (u : E 2) : stripIntegrand l a d t (P z) (V z) u =
      A u z z + t/(1+t*d)*(B u z z + t*C u z z) := by
    apply (density l (f u z) (b u z) (c u z) a d t hl ht).trans
    simp only [B,C,A,g,h,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      pair_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  have i₀ := (hA z z).continuousOn.integrableOn_compact (μ := volume) hK
  have i₁ := (hB z z).continuousOn.integrableOn_compact (μ := volume) hK
  have i₂ := (hC z z).continuousOn.integrableOn_compact (μ := volume) hK
  simp_rw [eq]
  have i₃ : IntegrableOn (fun u => B u z z + t*C u z z) K volume := i₁.add (i₂.const_mul t)
  rw [integral_add i₀ (i₃.const_mul (t/(1+t*d))),integral_const_mul,
    integral_add i₁ (i₂.const_mul t),integral_const_mul,e₀,e₁,e₂]

variable {ι : Type*} [Fintype ι]

/-- The same coefficient forms work for every admissible width. The cells can
be the ten fixed material triangles or their common midpoint refinement. -/
theorem integral_cells (K : ι → Set (E 2)) (hK : ∀ i, IsCompact (K i))
    (l a d : ι → ℝ) (hl : ∀ i, 0 < l i)
    (P : ι → Z →ₗ[ℝ] totalDegreeSpace 1 k) (V : ι → Z →ₗ[ℝ] totalDegreeSpace 2 k) :
    ∃ (A : RealAction Z) (B C : ι → RealAction Z),
      actionSymmetric A ∧ (∀ i, actionSymmetric (B i)) ∧ (∀ i, actionSymmetric (C i)) ∧
      ∀ t : ℝ, (∀ i, 0 < 1+t*d i) → ∀ z : Z,
        (∑ i, ∫ u in K i, stripIntegrand (l i) (a i) (d i) t (P i z) (V i z) u) =
          A z z + cells d B C t z z := by
  choose A B C h using fun i => single_cell (hK i) (hl i) (a i) (d i) (P i) (V i)
  refine ⟨∑ i, A i,B,C,?_,fun i => (h i).2.1,fun i => (h i).2.2.1,?_⟩
  · intro z w
    simp only [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (h i).1 z w
  intro t ht z
  simp only [cells,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (h i).2.2.2 t (ht i) z

/-- Uniform first-order variation of the divided material energy.
No bounds on the polynomial coefficients are required. -/
theorem integral_cells_bound [FiniteDimensional ℝ Z]
    (K : ι → Set (E 2)) (hK : ∀ i, IsCompact (K i))
    (l a d : ι → ℝ) (hl : ∀ i, 0 < l i)
    (P : ι → Z →ₗ[ℝ] totalDegreeSpace 1 k) (V : ι → Z →ₗ[ℝ] totalDegreeSpace 2 k) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ t ∈ Set.Icc 0 r, (∀ i, 0 < 1+t*d i) ∧ ∀ z : Z,
      |(∑ i, ∫ u in K i, stripIntegrand (l i) (a i) (d i) t (P i z) (V i z) u) -
       (∑ i, ∫ u in K i, stripIntegrand (l i) (a i) (d i) 0 (P i z) (V i z) u)| ≤ M*t*‖z‖^2 := by
  obtain ⟨A,B,C,_,_,_,he⟩ := integral_cells K hK l a d hl P V
  obtain ⟨r,M,hr,hM,h⟩ := cells_bound d B C
  refine ⟨r,M,hr,hM,fun t ht => ⟨(h t ht).1,fun z => ?_⟩⟩
  rw [he t (h t ht).1 z,he 0 (fun _ => by simp) z,cells_zero]
  simpa using (h t ht).2 z


private theorem normalized_algebra (edge D : E 2) (hED : planeCross edge D ≠ 0)
    (r d t f b c : ℝ) (ht : 0 < 1+t*d) :
    (((D 1+r*edge 1)*f-edge 1*c+t*((D 1+r*edge 1)*b-d*edge 1*c))^2+
      (edge 0*c-(D 0+r*edge 0)*f+t*(d*edge 0*c-(D 0+r*edge 0)*b))^2) /
        ((1+t*d)*|planeCross edge D|) =
      collarGeometricHeight edge D*(f+t*b)^2/(1+t*d) +
      (1+t*d)/collarGeometricHeight edge D*
        (c-(collarGeometricCenter edge D+r)*(f+t*b)/(1+t*d))^2 := by
  let W := (1+t*d)*c-(collarGeometricCenter edge D+r)*(f+t*b)
  have hw : W + (collarGeometricCenter edge D - -r)*(f+t*b) = (1+t*d)*c := by
    unfold W
    ring
  have H := collar_calibration_algebra edge D hED (-r) (f+t*b) W
  rw [hw] at H
  have h₀ : (D 1+r*edge 1)*f-edge 1*c+t*((D 1+r*edge 1)*b-d*edge 1*c) =
      (D 1 - -r * edge 1)*(f+t*b)-edge 1*((1+t*d)*c) := by ring
  have h₁ : edge 0*c-(D 0+r*edge 0)*f+t*(d*edge 0*c-(D 0+r*edge 0)*b) =
      edge 0*((1+t*d)*c)-(D 0 - -r * edge 0)*(f+t*b) := by ring
  rw [h₀,h₁,mul_comm (1+t*d) |planeCross edge D|,← div_div,H]
  unfold W
  have hl := collarGeometricHeight_positive edge D hED
  field_simp

theorem midpoint_density (edge D : E 2) (hED : planeCross edge D ≠ 0)
    (w t : ℝ) (e j : Fin 4) (ht : 0 < sourceMidpointTangentialFactor w t e j)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) (u : E 2) :
    sourceMidpointNormalizedDensity edge D w t e j q V u =
      stripIntegrand (collarGeometricHeight edge D)
        (collarGeometricCenter edge D + sourceMidpointShearR w e j)
        (sourceMidpointShearT w e j) t q (V.cell j) u :=
  normalized_algebra edge D hED (sourceMidpointShearR w e j) (sourceMidpointShearT w e j)
    t (lineValue (lineDerivative q) (u 0)) (stripDerivativeT (V.cell j).val u)
    (stripDerivativeR (V.cell j).val u) ht

/-- Application to the physical cofactor integrals on the common fixed refinement.
The same result applies on any linear space of compatible polynomial fields. -/
theorem midpoint_integral_cells (edge D : Fin 4 → E 2)
    (hED : ∀ e, planeCross (edge e) (D e) ≠ 0) (w : ℝ)
    (U : Fin 4 → Z →ₗ[ℝ] SourceMidpointControl k) :
    ∃ (A : RealAction Z) (B C : Fin 4 × Fin 4 → RealAction Z),
      actionSymmetric A ∧ (∀ i, actionSymmetric (B i)) ∧ (∀ i, actionSymmetric (C i)) ∧
      ∀ t : ℝ, (∀ e j, 0 < sourceMidpointTangentialFactor w t e j) → ∀ z : Z,
        (∑ e, sourceMidpointNormalizedEnergy (edge e) (D e) w t e
          (U e z).1 (sourceRefinedRecovered (U e z).2)) =
          A z z + cells (fun i => sourceMidpointShearT w i.1 i.2) B C t z z := by
  let K := fun i : Fin 4 × Fin 4 => RitzPk.Strip.shortCell i.2
  let l := fun i : Fin 4 × Fin 4 => collarGeometricHeight (edge i.1) (D i.1)
  let a := fun i : Fin 4 × Fin 4 =>
    collarGeometricCenter (edge i.1) (D i.1) + sourceMidpointShearR w i.1 i.2
  let d := fun i : Fin 4 × Fin 4 => sourceMidpointShearT w i.1 i.2
  let P := fun i : Fin 4 × Fin 4 => (sourceMidpointRootLinear k).comp (U i.1)
  let V := fun i : Fin 4 × Fin 4 => (sourceMidpointCellLinear k i.2).comp (U i.1)
  obtain ⟨A,B,C,sA,sB,sC,h⟩ := integral_cells K (fun i => RitzPk.Strip.shortCell_compact i.2)
    l a d (fun i => collarGeometricHeight_positive _ _ (hED i.1)) P V
  refine ⟨A,B,C,sA,sB,sC,fun t ht z => ?_⟩
  refine Eq.trans ?_ (h t (fun i => ht i.1 i.2) z)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (midpoint_density _ _ (hED e) w t e j
    (ht e j) (U e z).1 (sourceRefinedRecovered (U e z).2))


/-- Tangential shear on the ten original retained triangles, in the order
of retainedFrameIndex. -/
def tenShearT (w : ℝ) : Fin 10 → ℝ := ![0,-1,0,-1,-(1+2*w),0,-2*w,-1,0,-1]

def owner (i : Fin 4 × Fin 4) := sourceMidpointOwner i.1 i.2

theorem owner_shear (w : ℝ) (i : Fin 4 × Fin 4) :
    tenShearT w (owner i) = sourceMidpointShearT w i.1 i.2 := by
  rcases i with ⟨e,j⟩
  fin_cases e <;> fin_cases j <;> rfl

private def groupCells (F : Fin 4 × Fin 4 → RealAction Z) (j : Fin 10) : RealAction Z :=
  ∑ i, if owner i = j then F i else 0

private theorem groupCells_symm (F : Fin 4 × Fin 4 → RealAction Z)
    (hs : ∀ i, actionSymmetric (F i)) (j : Fin 10) : actionSymmetric (groupCells F j) := by
  intro z y
  simp only [groupCells,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact hs i z y
  · rfl

private theorem cells_group (w t : ℝ) (B C : Fin 4 × Fin 4 → RealAction Z) :
    cells (tenShearT w) (groupCells B) (groupCells C) t =
      cells (fun i => sourceMidpointShearT w i.1 i.2) B C t := by
  simp only [cells,groupCells,Finset.smul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (owner i)]
  · simp only [if_true,owner_shear]
  · intro j _ hne
    simp [Ne.symm hne]
  · simp

private theorem normalized_zero (edge D : E 2) (w : ℝ) (e : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) :
    sourceMidpointNormalizedEnergy edge D w 0 e q V = sourceMidpointLeadingEnergy edge D w e q V := by
  unfold sourceMidpointNormalizedEnergy sourceMidpointLeadingEnergy
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  simp only [sourceMidpointNormalizedDensity,sourceMidpointLeadingDensity,
    sourceMidpointTangentialFactor,zero_mul,add_zero,one_mul,sourceMidpointLeadingCofactor]
  rfl

theorem ten_integral_cells (edge D : Fin 4 → E 2)
    (hED : ∀ e, planeCross (edge e) (D e) ≠ 0) (w : ℝ)
    (U : Fin 4 → Z →ₗ[ℝ] SourceMidpointControl k) :
    ∃ (A : RealAction Z) (B C : Fin 10 → RealAction Z),
      actionSymmetric A ∧ (∀ i, actionSymmetric (B i)) ∧ (∀ i, actionSymmetric (C i)) ∧
      (∀ z : Z, A z z = ∑ e, sourceMidpointLeadingEnergy (edge e) (D e) w e
        (U e z).1 (sourceRefinedRecovered (U e z).2)) ∧
      ∀ t : ℝ, (∀ e j, 0 < sourceMidpointTangentialFactor w t e j) → ∀ z : Z,
        (∑ e, sourceMidpointNormalizedEnergy (edge e) (D e) w t e
          (U e z).1 (sourceRefinedRecovered (U e z).2)) =
          A z z + cells (tenShearT w) B C t z z := by
  obtain ⟨A,B,C,sA,sB,sC,h⟩ := midpoint_integral_cells edge D hED w U
  refine ⟨A,groupCells B,groupCells C,sA,groupCells_symm B sB,groupCells_symm C sC,?_,?_⟩
  · intro z
    have H := h 0 (by simp [sourceMidpointTangentialFactor]) z
    simpa only [normalized_zero,cells_zero,LinearMap.zero_apply,add_zero] using H.symm
  intro t ht z
  rw [cells_group,h t ht z]

abbrev TenControl (k : ℕ) := Fin 4 → SourceMidpointControl k

def physicalControl {alpha : ℝ} {p : Parameters} (hk : 0 < k)
    (R : PhysicalModel alpha p) (U : R.geometry.Gauge R.traceGeometry k) : TenControl k :=
  fun e => (R.retainedRootTrace hk U e, sourceRefinedPack (R.sourceMidpointField hk U e))

/-- Physical identity on the original ten retained triangles. The coefficient
forms and error constants are selected before the width and the field. -/
theorem physical_ten_cells (hk : 0 < k) (edge D : Fin 4 → E 2)
    (hED : ∀ e, planeCross (edge e) (D e) ≠ 0) (w : ℝ) :
    letI := auxGroup (TenControl k)
    letI := auxSpace (TenControl k)
    ∃ (A : RealAction (TenControl k)) (B C : Fin 10 → RealAction (TenControl k)) (r M : ℝ),
      actionSymmetric A ∧ (∀ i, actionSymmetric (B i)) ∧ (∀ i, actionSymmetric (C i)) ∧
      0 < r ∧ 0 < M ∧ ∀ (alpha : ℝ) (p : Parameters) (R : PhysicalModel alpha p),
      literalCollarEdge p = edge → literalCollarDisplacement alpha p = D →
      RitzPk.PlanarGeometry.cutWeight alpha p.eta = w → p.epsilon ≤ r →
      ∀ U : R.geometry.Gauge R.traceGeometry k,
        let z := physicalControl hk R U
        A z z = R.sourceMidpointLeadingTotal hk U ∧
        R.receiverRetainedEnergy U = p.epsilon *
          (A z z + cells (tenShearT w) B C p.epsilon z z) ∧
        |R.receiverRetainedEnergy U - p.epsilon * R.sourceMidpointLeadingTotal hk U| ≤
          M*p.epsilon^2*‖z‖^2 := by
  letI := auxGroup (TenControl k)
  letI := auxSpace (TenControl k)
  let L : Fin 4 → TenControl k →ₗ[ℝ] SourceMidpointControl k := fun e => LinearMap.proj e
  obtain ⟨A,B,C,sA,sB,sC,hA,h⟩ := ten_integral_cells edge D hED w L
  obtain ⟨r,M,hr,hM,hb⟩ := cells_bound (tenShearT w) B C
  refine ⟨A,B,C,min r (1/6),M,sA,sB,sC,by positivity,hM,?_⟩
  intro alpha p R he hd hw ht U
  subst edge D w
  let z := physicalControl hk R U
  have h6 := ht.trans (min_le_right _ _)
  have h0 := R.positive.epsilon_pos
  have H := hb p.epsilon ⟨h0.le,ht.trans (min_le_left _ _)⟩
  have hpos (e j) : 0 < sourceMidpointTangentialFactor
      (RitzPk.PlanarGeometry.cutWeight alpha p.eta) p.epsilon e j := by
    have H' := H.1 (owner (e,j))
    rw [owner_shear] at H'
    exact H'
  have hlead : A z z = R.sourceMidpointLeadingTotal hk U := by
    simpa only [L,LinearMap.proj_apply,z,physicalControl,sourceRefinedRecovered_pack,
      PhysicalModel.sourceMidpointLeadingTotal] using hA z
  have hex : R.receiverRetainedEnergy U = p.epsilon * (A z z +
      cells (tenShearT (RitzPk.PlanarGeometry.cutWeight alpha p.eta)) B C p.epsilon z z) := by
    rw [R.sourceMidpoint_retained_energy_exact hk h6]
    congr 1
    simpa only [L,LinearMap.proj_apply,z,physicalControl,sourceRefinedRecovered_pack,
      PhysicalModel.sourceMidpointNormalizedTotal] using h p.epsilon hpos z
  refine ⟨hlead,hex,?_⟩
  rw [hex,← hlead,← mul_sub,add_sub_cancel_left,abs_mul,abs_of_pos h0]
  exact (mul_le_mul_of_nonneg_left (H.2 z) h0.le).trans_eq (by ring)

end RitzPk.BandPerturb
