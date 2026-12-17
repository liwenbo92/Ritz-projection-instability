import RitzPk.Completion.Geometry.ExceptionalClusterPaths
import RitzPk.Completion.Core.CompatibleNodalError

/-!
# Actual component-constant nodal data on the original mapped mesh

Each whole bad vertex component receives the original scalar value at
one canonically selected actual vertex. The assignment is a single
function of the physical vertex position: shared positions therefore
have identical data. Original chart-compatible nodal assembly is used
unchanged. On every bad cell its full reference affine polynomial is
proved to be constant, independently of the original chart distortion.

The assignment need not be a Lipschitz function away from the finite
physical nodes. No such assertion is made. Quantitative bounds concern
the actual nodal values and the actual assembled field instead.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.ExceptionalClusterNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter Relation
open CompatibleNodal Public Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def IncidentBadVertex (M : MappedMesh Ω) (x : E d) : Prop :=
  ∃ a : BadCell M, ∃ v : Fin (d+1), physicalVertex M a.val v=x

def assigned (M : MappedMesh Ω) (f : E d → ℝ) (x : E d) : ℝ :=
  if h : IncidentBadVertex M x then f (point M h.choose) else f x

theorem assigned_of_not_incident (M : MappedMesh Ω) (f : E d → ℝ) {x : E d}
    (h : ¬ IncidentBadVertex M x) : assigned M f x=f x := by
  simp only [assigned,dif_neg h]

theorem assigned_bad_vertex (M : MappedMesh Ω) (f : E d → ℝ)
    (a : BadCell M) (v : Fin (d+1)) :
    assigned M f (physicalVertex M a.val v)=f (point M a) := by
  have h : IncidentBadVertex M (physicalVertex M a.val v) := ⟨a,v,rfl⟩
  rw [assigned,dif_pos h]
  obtain ⟨w,hw⟩ := h.choose_spec
  have hneighbor : VertexNeighbors M h.choose.val a.val := ⟨w,v,hw⟩
  have hlinked : linked M h.choose a := ReflTransGen.single hneighbor
  rw [point_eq_of_linked M hlinked]

/-- The modified value is either the unchanged original value or the
one actual point value of an incident entire bad component. -/
theorem assigned_cases (M : MappedMesh Ω) (f : E d → ℝ) (x : E d) :
    assigned M f x=f x ∨
      ∃ a : BadCell M, ∃ v : Fin (d+1), physicalVertex M a.val v=x ∧
        assigned M f x=f (point M a) := by
  by_cases h : IncidentBadVertex M x
  · obtain ⟨a,v,hv⟩ := h
    exact Or.inr ⟨a,v,hv,by rw [← hv]; exact assigned_bad_vertex M f a v⟩
  · exact Or.inl (assigned_of_not_incident M f h)

theorem referencePiece_bad_constant (M : MappedMesh Ω) (f : E d → ℝ) (a : BadCell M) :
    referencePiece M (assigned M f) a.val=AffineMap.const ℝ (E d) (f (point M a)) := by
  exact (nodal_unique (referenceBasis M a.val) (assigned M f ∘ physicalVertex M a.val)
    (AffineMap.const ℝ (E d) (f (point M a)))
    (fun v => (assigned_bad_vertex M f a v).symm)).symm

theorem interpolant_bad_constant (R : FixedRealization Ω) (f : E d → ℝ) (a : BadCell R.mesh) :
    EqOn (CompatibleNodal.interpolant R.mesh (assigned R.mesh f))
      (fun _ => f (point R.mesh a)) (R.mesh.T a.val).cell := by
  intro x hx
  rw [interpolant_on_cell R (assigned R.mesh f) a.val hx]
  simp only [CompatibleNodal.piece,Function.comp_apply,referencePiece_bad_constant,
    AffineMap.const_apply]

theorem ae_bad_gradient_zero (R : FixedRealization Ω) (f : E d → ℝ) (a : BadCell R.mesh) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T a.val).cell,
      gradient (CompatibleNodal.interpolant R.mesh (assigned R.mesh f)) x=0 := by
  filter_upwards [ae_cell_interior R a.val] with x hx
  have hloc : CompatibleNodal.interpolant R.mesh (assigned R.mesh f) =ᶠ[𝓝 x]
      (fun _ => f (point R.mesh a)) :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx)
      (fun y hy => interpolant_bad_constant R f a hy)
  simp [gradient,hloc.fderiv_eq,fderiv_fun_const]

/-- Arbitrary actual scalar nodal perturbations are controlled on the
whole physical cell through the original reference barycentric values. -/
theorem piece_value_perturbation (M : MappedMesh Ω) (i : Fin M.n)
    (f g : E d → ℝ) {η : ℝ}
    (hdata : ∀ a, ‖g (physicalVertex M i a)-f (physicalVertex M i a)‖ ≤ η)
    {x : E d} (hx : x∈(M.T i).cell) :
    ‖CompatibleNodal.piece M g i x-CompatibleNodal.piece M f i x‖ ≤ η := by
  have he : referencePiece M g i-referencePiece M f i=
      nodal (referenceBasis M i) (fun a => g (physicalVertex M i a)-f (physicalVertex M i a)) := by
    apply nodal_unique
    intro a
    exact congrArg₂ (· - ·) (referencePiece_vertex M g i a) (referencePiece_vertex M f i a)
  have hin : (M.T i).inverse x∈convexHull ℝ (range (referenceBasis M i)) := by
    rw [referenceBasis_hull]
    exact (M.T i).mapsInverse hx
  change ‖(referencePiece M g i-referencePiece M f i) ((M.T i).inverse x)‖ ≤ η
  rw [he]
  exact nodal_norm_le _ _ hin hdata

theorem interpolants_eqOn_cell_of_nodes (R : FixedRealization Ω) (i : Fin R.mesh.n)
    (f g : E d → ℝ)
    (hdata : ∀ a, f (physicalVertex R.mesh i a)=g (physicalVertex R.mesh i a)) :
    EqOn (CompatibleNodal.interpolant R.mesh f) (CompatibleNodal.interpolant R.mesh g)
      (R.mesh.T i).cell := by
  have he : f ∘ physicalVertex R.mesh i=g ∘ physicalVertex R.mesh i := funext hdata
  intro x hx
  rw [interpolant_on_cell R f i hx,interpolant_on_cell R g i hx]
  simp only [CompatibleNodal.piece,referencePiece,he]

/-- Physical-affine gradient change is estimated from actual vertex
changes of size D*h_i. It does not differentiate the assigned data. -/
theorem affine_derivative_perturbation (M : MappedMesh Ω) (i : Fin M.n)
    (ha : M.WholeMapAffine i) {Γ : ℝ≥0} (hshape : M.ShapeBound Γ)
    (f g : E d → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hdata : ∀ a, ‖g (physicalVertex M i a)-f (physicalVertex M i a)‖ ≤ D*diam (M.T i).cell)
    (x : E d) :
    ‖fderiv ℝ (IntrinsicNodal.piece M g i) x-fderiv ℝ (IntrinsicNodal.piece M f i) x‖ ≤
      ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*D := by
  let b := AvailableHost.physicalBasis M i ha
  have hb : convexHull ℝ (range b)=(M.T i).cell := AvailableHost.physicalBasis_hull M i ha
  have hcoord : (∑ a, ‖coordDerivative b a‖)*diam (M.T i).cell ≤
      ((d+1 : ℕ) : ℝ)*(Γ : ℝ) := by
    have hs := hshape i
    have h := sum_coordDerivative_mul_diam_le_of_shape b (Γ := (Γ : ℝ))
      (by rw [hb] <;> exact hs.1) (by rw [hb] <;> exact hs.2)
    simpa only [hb,Fintype.card_fin] using! h
  have hdata' (a : Fin (d+1)) : ‖g (b a)-f (b a)‖ ≤ D*diam (M.T i).cell := by
    simpa only [b,AvailableHost.physicalBasis_vertex,physicalVertex] using hdata a
  have he : nodalDerivative b (g ∘ b)-nodalDerivative b (f ∘ b)=
      nodalDerivative b (fun a => g (b a)-f (b a)) := by
    ext v
    simp only [ContinuousLinearMap.sub_apply,nodalDerivative_apply,Function.comp_apply,
      smul_sub,Finset.sum_sub_distrib]
  rw [IntrinsicNodal.piece_of_affine M g i ha,IntrinsicNodal.piece_of_affine M f i ha,
    nodal_fderiv,nodal_fderiv]
  change ‖nodalDerivative b (g ∘ b)-nodalDerivative b (f ∘ b)‖ ≤ _
  rw [he]
  calc
    _ ≤ ∑ a, ‖coordDerivative b a‖*‖g (b a)-f (b a)‖ := nodalDerivative_norm_le _ _
    _ ≤ ∑ a, ‖coordDerivative b a‖*(D*diam (M.T i).cell) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hdata' a) (norm_nonneg _))
    _ = ((∑ a, ‖coordDerivative b a‖)*diam (M.T i).cell)*D := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoord hD

theorem ae_affine_gradient_perturbation (R : FixedRealization Ω) (i : Fin R.mesh.n)
    (ha : R.mesh.WholeMapAffine i) {Γ : ℝ≥0} (hshape : R.mesh.ShapeBound Γ)
    (f g : E d → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hdata : ∀ a, ‖g (physicalVertex R.mesh i a)-f (physicalVertex R.mesh i a)‖ ≤
      D*diam (R.mesh.T i).cell) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖gradient (CompatibleNodal.interpolant R.mesh g) x-
        gradient (CompatibleNodal.interpolant R.mesh f) x‖ ≤ ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*D := by
  filter_upwards [ae_cell_interior R i] with x hx
  have hloc (q : E d → ℝ) : CompatibleNodal.interpolant R.mesh q =ᶠ[𝓝 x]
      IntrinsicNodal.piece R.mesh q i :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (fun y hy =>
      (interpolant_on_cell R q i hy).trans (piece_eq_physical R.mesh q i ha hy))
  simpa only [gradient,← map_sub,LinearIsometryEquiv.norm_map,
    (hloc g).fderiv_eq,(hloc f).fderiv_eq] using
      affine_derivative_perturbation R.mesh i ha hshape f g hD hdata x

end RitzPk.Completion.ExceptionalClusterNodal
