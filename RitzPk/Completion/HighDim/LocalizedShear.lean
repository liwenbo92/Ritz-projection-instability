import RitzPk.Completion.HighDim.RoutedTransport
import RitzPk.Completion.HighDim.ShearProjectionAudit
import RitzMain.Geometry.NearIdentity
import RitzMain.Realization.PiecewiseAffineComplexImage
import RitzMain.Realization.ConvexCellLevelClassification

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.LocalizedShear
open Set Metric RitzMain.Geometry
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One scalar coefficient and one fixed displacement direction. -/
def error (η : V → ℝ) (v : V) (x : V) : V := η x • v

/-- The smallness budget concerns the Lipschitz error, not the size of
an unrelated nodal matrix. -/
theorem error_lipschitz {L : ℝ≥0} {η : V → ℝ} (hη : LipschitzWith L η) (v : V) :
    LipschitzWith (L * ‖v‖₊) (error η v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  change ‖η x • v-η y • v‖ ≤ ((L : ℝ)*‖v‖)*dist x y
  rw [← sub_smul,norm_smul]
  calc
    ‖η x-η y‖*‖v‖ ≤ ((L : ℝ)*dist x y)*‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
      simpa only [dist_eq_norm] using hη.dist_le_mul x y
    _ = ((L : ℝ)*‖v‖)*dist x y := by ring

variable [CompleteSpace V] [Nontrivial V]

/-- The endpoint of the already proved P1 ambient isotopy. -/
def fullTime : IsotopyTime := ⟨1,by constructor <;> norm_num⟩

def homeomorph {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1) : V ≃ₜ V :=
  ambientHomeomorph (error_lipschitz hη v) hsmall fullTime

@[simp] theorem homeomorph_apply {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1) (x : V) :
    homeomorph η v hη hsmall x=x+η x • v := by
  change x+(1 : ℝ) • (η x • v)=x+η x • v
  rw [one_smul]

theorem fixed_of_coefficient_zero {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1)
    {x : V} (hzero : η x=0) : homeomorph η v hη hsmall x=x := by
  rw [homeomorph_apply,hzero,zero_smul,add_zero]

theorem fixed_on_zero_set {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1) (B : Set V)
    (hzero : ∀ x ∈ B, η x=0) : EqOn (homeomorph η v hη hsmall) id B :=
  fun _ hx => fixed_of_coefficient_zero η v hη hsmall (hzero _ hx)

/-- Support in the frame preserves the whole frame, including every
bounded complementary component. No boundary-only side argument occurs. -/
theorem image_frame_of_supported_coefficient {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1) (U : Set V)
    (hzero : ∀ x, x ∉ U → η x=0) :
    homeomorph η v hη hsmall '' U=U :=
  image_set_eq_of_fixed_complement _ U
    (fun x hx => fixed_of_coefficient_zero η v hη hsmall (hzero x hx))

/-- Boundary fixation throughout the actual near-identity isotopy proves
membership preservation, even for disconnected open sets and their bounded
complementary components. This avoids the false general inference from
boundary-set equality alone. No strict clearance of active cell closures
from an internal true boundary is required. -/
theorem mem_open_iff_of_boundary_zero {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1)
    (U : Set V) (hU : IsOpen U) (hzero : ∀ x ∈ frontier U, η x=0) (x : V) :
    homeomorph η v hη hsmall x ∈ U ↔ x ∈ U := by
  by_cases hxfront : x ∈ frontier U
  · rw [fixed_of_coefficient_zero η v hη hsmall (hzero x hxfront)]
  let f : IsotopyTime → V := fun θ => ambientHomeomorph (error_lipschitz hη v) hsmall θ x
  have hf : Continuous f := by
    change Continuous (fun θ : IsotopyTime => x+(θ : ℝ) • error η v x)
    fun_prop
  have hstart : f timeZero=x := by simp only [f,ambientHomeomorph_apply,timeZero,zero_smul,add_zero]
  have hend : f fullTime=homeomorph η v hη hsmall x := rfl
  have havoid : Disjoint (range f) (frontier U) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨θ,rfl⟩ hy
    let F := ambientHomeomorph (error_lipschitz hη v) hsmall θ
    have hfix : F (f θ)=f θ := by
      change f θ+(θ : ℝ) • (η (f θ) • v)=f θ
      rw [hzero (f θ) hy,zero_smul,smul_zero,add_zero]
    have he : x=f θ := F.injective hfix.symm
    exact hxfront (he.symm ▸ hy)
  letI : PreconnectedSpace IsotopyTime := Subtype.preconnectedSpace isPreconnected_Icc
  have hconn : IsPreconnected (range f) := by
    simpa only [image_univ] using isPreconnected_univ.image f hf.continuousOn
  rcases preconnected_subset_or_disjoint_closure_of_disjoint_frontier hconn hU havoid with hin|hout
  · have hxU : x ∈ U := by simpa only [hstart] using hin (mem_range_self timeZero)
    have hfxU : homeomorph η v hη hsmall x ∈ U := by
      simpa only [hend] using hin (mem_range_self fullTime)
    exact ⟨fun _ => hxU,fun _ => hfxU⟩
  · have hxU : x ∉ U := by
      intro hx
      apply Set.disjoint_left.mp hout (mem_range_self timeZero)
      simpa only [hstart] using subset_closure hx
    have hfxU : homeomorph η v hη hsmall x ∉ U := by
      intro hx
      apply Set.disjoint_left.mp hout (mem_range_self fullTime)
      simpa only [hend] using subset_closure hx
    exact ⟨fun hx => False.elim (hfxU hx),fun hx => False.elim (hxU hx)⟩

theorem image_open_eq_of_boundary_zero {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1)
    (U : Set V) (hU : IsOpen U) (hzero : ∀ x ∈ frontier U, η x=0) :
    homeomorph η v hη hsmall '' U=U := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_open_iff_of_boundary_zero η v hη hsmall U hU hzero x).mpr hx
  · intro hy
    let F := homeomorph η v hη hsmall
    refine ⟨F.symm y,?_,F.apply_symm_apply y⟩
    apply (mem_open_iff_of_boundary_zero η v hη hsmall U hU hzero (F.symm y)).mp
    simpa only [F,Homeomorph.apply_symm_apply] using hy

/-- A linear normal coordinate is preserved by a genuinely tangential
vector. The tangential coordinates need not be fixed. -/
theorem linear_coordinate_fixed {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1)
    (ℓ : V →ₗ[ℝ] ℝ) (hv : ℓ v=0) (x : V) :
    ℓ (homeomorph η v hη hsmall x)=ℓ x := by
  rw [homeomorph_apply,map_add,map_smul,hv,smul_zero,add_zero]

/-- The entire image motion in any linear projection is known exactly.
In particular the actual closure separation budget can be charged to it. -/
theorem projected_motion {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1)
    (π : V →ₗ[ℝ] W) (x : V) :
    dist (π (homeomorph η v hη hsmall x)) (π x)=|η x| *‖π v‖ := by
  rw [homeomorph_apply,map_add,map_smul,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs]

theorem projected_motion_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1)
    (π : V →ₗ[ℝ] W) (A : Set V) (M : ℝ)
    (hbound : ∀ x ∈ A, |η x| ≤ M) (x : V) (hx : x ∈ A) :
    dist (π (homeomorph η v hη hsmall x)) (π x) ≤ M*‖π v‖ := by
  rw [projected_motion]
  exact mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg _)

/-- Exact whole-cell affine representative when the scalar coefficient
is affine on that whole cell. The representative is not inferred from
agreement only at vertices. -/
def affineRepresentative (v : V) (a : V →ᵃ[ℝ] ℝ) : V →ᵃ[ℝ] V :=
  AffineMap.id ℝ V + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v).toAffineMap.comp a

@[simp] theorem affineRepresentative_apply (v : V) (a : V →ᵃ[ℝ] ℝ) (x : V) :
    affineRepresentative v a x=x+a x • v := rfl

theorem eqOn_affineRepresentative {L : ℝ≥0} (η : V → ℝ) (v : V)
    (hη : LipschitzWith L η) (hsmall : L * ‖v‖₊ < 1)
    (a : V →ᵃ[ℝ] ℝ) (A : Set V) (ha : EqOn η a A) :
    EqOn (homeomorph η v hη hsmall) (affineRepresentative v a) A := by
  intro x hx
  rw [homeomorph_apply,affineRepresentative_apply,ha hx]

end RitzPk.Completion.HighDim.LocalizedShear

namespace RitzPk.PacketPacking
open Set

/-- The literal thin-cell shear is invertible for every vector. Smallness
is needed for the localized global construction and geometric margins,
not for this affine inverse formula. -/
def sourceThinShearLinearEquiv {n : ℕ} (v : Z n) : Ambient n ≃ₗ[ℝ] Ambient n where
  toFun := sourceThinShear v
  invFun := sourceThinShear (-v)
  left_inv x := by
    apply Prod.ext
    · change (x.1+x.2 • v)+x.2 • (-v)=x.1
      rw [smul_neg]
      abel
    · rfl
  right_inv x := by
    apply Prod.ext
    · change (x.1+x.2 • (-v))+x.2 • v=x.1
      rw [smul_neg]
      abel
    · rfl
  map_add' x y := by
    apply Prod.ext
    · change (x.1+y.1)+(x.2+y.2) • v=(x.1+x.2 • v)+(y.1+y.2 • v)
      rw [add_smul]
      abel
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · change c • x.1+(c*x.2) • v=c • (x.1+x.2 • v)
      rw [smul_add,smul_smul]
    · rfl

/-- An actual ambient homeomorphism for the unlocalized affine formula. -/
def sourceThinShearHomeomorph {n : ℕ} (v : Z n) : Ambient n ≃ₜ Ambient n where
  toEquiv := (sourceThinShearLinearEquiv v).toEquiv
  continuous_toFun := by
    change Continuous (fun x : Ambient n => (x.1+x.2 • v,x.2))
    fun_prop
  continuous_invFun := by
    change Continuous (fun x : Ambient n => (x.1+x.2 • (-v),x.2))
    fun_prop

@[simp] theorem sourceThinShearHomeomorph_apply {n : ℕ} (v : Z n) (x : Ambient n) :
    sourceThinShearHomeomorph v x=sourceThinShear v x := rfl

@[simp] theorem sourceThinShearHomeomorph_symm_apply {n : ℕ} (v : Z n) (x : Ambient n) :
    (sourceThinShearHomeomorph v).symm x=sourceThinShear (-v) x := rfl

end RitzPk.PacketPacking
