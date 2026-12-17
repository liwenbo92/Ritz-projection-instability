import RitzPk.Completion.Core.SuppliedSimilarityL2
import RitzPk.Completion.Core.AffineInsertionSource

/-!
# Genuine H01 transport under positive physical similarities

Both components of the ambient Sobolev graph are transported. Membership
is proved by transporting an actual smooth approximating sequence in the
original definition of H01. Thus slit and other irregular boundaries
retain their test-closure meaning. The whole dual, including every Pk
mode when it is later placed on a mesh, is multiplied by r^{2-d}; this
exactly cancels the Euclidean Dirichlet factor r^{d-2}.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.SuppliedSimilarity
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical ENNReal Distributions Topology

variable {d : ℕ}

abbrev imageOpen (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) : TopologicalSpace.Opens (E d) :=
  similarityImageOpen (LinearIsometryEquiv.refl ℝ (E d)) c hr.ne' D

abbrev test (c : E d) {r : ℝ} (hr : 0<r) (D : TopologicalSpace.Opens (E d))
    (φ : TestFunction D ℝ ⊤) : TestFunction (imageOpen c hr D) ℝ ⊤ :=
  similarityTestFunction (LinearIsometryEquiv.refl ℝ (E d)) c hr.ne' D φ

def graphL (c : E d) {r : ℝ} (hr : 0<r) : GraphL2 d →L[ℝ] GraphL2 d :=
  ((pullL (V:=ℝ) c hr).comp (ContinuousLinearMap.fst ℝ (FunctionL2 d) (GradientL2 d))).prod
    ((r⁻¹ • pullL (V:=E d) c hr).comp
      (ContinuousLinearMap.snd ℝ (FunctionL2 d) (GradientL2 d)))

theorem graphL_value_ae (c : E d) {r : ℝ} (hr : 0<r) (q : GraphL2 d) :
    (graphL c hr q).1 =ᵐ[volume] fun x => q.1 (inv c r x) := pull_ae c hr q.1

theorem graphL_gradient_ae (c : E d) {r : ℝ} (hr : 0<r) (q : GraphL2 d) :
    (graphL c hr q).2 =ᵐ[volume] fun x => r⁻¹ • q.2 (inv c r x) := by
  filter_upwards [Lp.coeFn_smul r⁻¹ (pull c hr q.2),pull_ae c hr q.2] with x hs hp
  exact hs.trans (congrArg (fun a : E d => r⁻¹ • a) hp)

theorem graphL_test (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) (φ : TestFunction D ℝ ⊤) :
    graphL c hr (testPairLinear D φ)=testPairLinear (imageOpen c hr D) (test c hr D φ) := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [graphL_value_ae c hr (testPairLinear D φ),
      ae_inv c hr (testPairLinear_value_ae D φ),
      testPairLinear_value_ae (imageOpen c hr D) (test c hr D φ)] with x hp hv ht
    exact hp.trans (hv.trans ht.symm)
  · apply Lp.ext
    filter_upwards [graphL_gradient_ae c hr (testPairLinear D φ),
      ae_inv c hr (testPairLinear_gradient_ae D φ),
      testPairLinear_gradient_ae (imageOpen c hr D) (test c hr D φ)] with x hp hv ht
    rw [hp,hv,ht]
    symm
    exact similarityTransport_gradient (LinearIsometryEquiv.refl ℝ (E d)) c r x
      (φ.contDiff.differentiable (by simp) _)

/-- Closure, not merely zero extension of a local weak identity. -/
theorem graphL_mem_H01 (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) {q : GraphL2 d} (hq : q∈H01 D) :
    graphL c hr q∈H01 (imageOpen c hr D) := by
  obtain ⟨φ,hφ⟩ := (mem_H01_iff_test_sequence D q).mp hq
  apply (mem_H01_iff_test_sequence _ _).mpr
  refine ⟨fun n => test c hr D (φ n),?_⟩
  have ht := ((graphL c hr).continuous.tendsto q).comp hφ
  simpa only [Function.comp_def,graphL_test] using! ht

def H01L (c : E d) {r : ℝ} (hr : 0<r) (D : TopologicalSpace.Opens (E d)) :
    H01 D →L[ℝ] H01 (imageOpen c hr D) :=
  ((graphL c hr).comp (H01 D).subtypeL).codRestrict (H01 (imageOpen c hr D))
    (fun u => graphL_mem_H01 c hr D u.property)

theorem H01L_value_ae (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) (u : H01 D) :
    H01_value (imageOpen c hr D) (H01L c hr D u) =ᵐ[volume]
      fun x => H01_value D u (inv c r x) := graphL_value_ae c hr u

theorem H01L_gradient_ae (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) (u : H01 D) :
    H01_gradient (imageOpen c hr D) (H01L c hr D u) =ᵐ[volume]
      fun x => r⁻¹ • H01_gradient D u (inv c r x) := graphL_gradient_ae c hr u

theorem H01L_test (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) (φ : TestFunction D ℝ ⊤) :
    H01L c hr D (H01_test D φ)=H01_test (imageOpen c hr D) (test c hr D φ) := by
  apply Subtype.ext
  exact graphL_test c hr D φ

theorem energy_factor (hd : 2≤d) {r : ℝ} (hr : 0<r) :
    (r⁻¹*r⁻¹)*r^d=r^(d-2) := by
  have he : r^d=r^(d-2)*r^2 := by rw [← pow_add,Nat.sub_add_cancel hd]
  rw [he,pow_two]
  field_simp [hr.ne']

theorem H01L_dirichlet (hd : 2≤d) (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) (u v : H01 D) :
    H01_dirichlet (imageOpen c hr D) (H01L c hr D u) (H01L c hr D v)=
      r^(d-2)*H01_dirichlet D u v := by
  rw [H01_dirichlet_eq_integral,H01_dirichlet_eq_integral]
  calc
    _ = ∫ x:E d, (r⁻¹*r⁻¹)*inner ℝ
        (H01_gradient D u (inv c r x)) (H01_gradient D v (inv c r x)) := by
      apply integral_congr_ae
      filter_upwards [H01L_gradient_ae c hr D u,H01L_gradient_ae c hr D v] with x hu hv
      rw [hu,hv,real_inner_smul_left,real_inner_smul_right]
      ring
    _ = (r⁻¹*r⁻¹)*(r^d*(∫ x:E d, inner ℝ (H01_gradient D u x) (H01_gradient D v x))) := by
      rw [integral_const_mul,integral_inv c hr (fun x => inner ℝ (H01_gradient D u x) (H01_gradient D v x))]
    _ = _ := by rw [← mul_assoc,energy_factor hd hr]

theorem H01L_gradient_norm_sq (hd : 2≤d) (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) (u : H01 D) :
    ‖H01_gradient (imageOpen c hr D) (H01L c hr D u)‖^2=
      r^(d-2)*‖H01_gradient D u‖^2 := by
  rw [← H01_dirichlet_self_eq_norm_gradient_sq,H01L_dirichlet hd,
    H01_dirichlet_self_eq_norm_gradient_sq]

/-- The scalar multiplies the entire dual. No subspace projection occurs. -/
def compensated (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) (z : H01 D) : H01 (imageOpen c hr D) :=
  (r^(d-2))⁻¹ • H01L c hr D z

theorem compensated_pairing (hd : 2≤d) (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) (u z : H01 D) :
    H01_dirichlet (imageOpen c hr D) (H01L c hr D u) (compensated c hr D z)=
      H01_dirichlet D u z := by
  change inner ℝ (H01_gradient _ (H01L c hr D u))
    (H01_gradient _ ((r^(d-2))⁻¹ • H01L c hr D z))=_
  rw [map_smul,real_inner_smul_right]
  change (r^(d-2))⁻¹*H01_dirichlet _ (H01L c hr D u) (H01L c hr D z)=_
  rw [H01L_dirichlet hd,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

theorem compensated_test_pairing (hd : 2≤d) (c : E d) {r : ℝ} (hr : 0<r)
    (D : TopologicalSpace.Opens (E d)) (φ : TestFunction D ℝ ⊤) (z : H01 D) :
    H01_dirichlet (imageOpen c hr D) (H01_test _ (test c hr D φ))
      (compensated c hr D z)=H01_dirichlet D (H01_test D φ) z := by
  rw [← H01L_test]
  exact compensated_pairing hd c hr D _ z

end RitzPk.Completion.SuppliedSimilarity
