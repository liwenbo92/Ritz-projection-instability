import RitzPk.Completion.Public.StaircaseFitting

/-!
# One affine image from a fixed flow and its surface hierarchy

At one sufficiently fine level subtract the actual interpolation
error from the nodal height. The resulting gap is at most twice that
error. Compose the vertical motion and the ambient secant extension
on the intermediate domain. No nesting or grading estimate is needed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.Completion.Geometry
open scoped Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The affine mesh and the ambient image refer to the very same open
set. The Lipschitz estimates apply everywhere in both directions. -/
theorem flow_affine_stage (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) :
    ∃ (D : TopologicalSpace.Opens (E d)) (_ : BoundaryFittedMesh D)
      (e : E d ≃ₜ E d) (L : ℝ), 0 < L ∧ e '' (Ω : Set (E d)) = (D : Set (E d)) ∧
      (∀ x y, dist (e x) (e y) ≤ L * dist x y) ∧
      (∀ x y, dist (e.symm x) (e.symm y) ≤ L * dist x y) := by
  have hp : 0 < d := by omega
  obtain ⟨B,δ,hδ,hfit⟩ := P.fitted_prisms hd Q
  obtain ⟨_,ε,_,hε,hext⟩ :=
    SecantAmbient.exists_uniform hp B.error B.error_nonneg B.lip
  obtain ⟨K,hK⟩ := Q.uniform_shifted_lipschitz hd (P.proxySmooth 2)
    P.height P.heightLipschitz
  obtain ⟨M,hM,hvertical⟩ := P.vertical_ambient hp K
  have hb := P.heightLipschitz.continuousOn
  have hlim : Tendsto (fun m => 2 * Q.interpolationError P.height m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Q.interpolationError_tendsto_zero P.height hb).const_mul (2:ℝ)
  obtain ⟨m,hs,hc⟩ := ((heightScale_tendsto_zero.eventually
    (Iio_mem_nhds (lt_min hδ hε))).and
    (hlim.eventually (Iio_mem_nhds (lt_min hδ (half_pos P.lower_pos))))).exists
  let a := Q.interpolationError P.height m
  let u := fun x => Q.nodal m P.height x - a
  have ha : 0 ≤ a := Q.interpolationError_nonneg P.height m
  have hm : heightScale m ≤ min δ ε := (show heightScale m < min δ ε from hs).le
  have hsmall : 2*a ≤ min δ (P.lower/2) := (show 2*a < min δ (P.lower/2) from hc).le
  have hgap (x : E d) (hx : x ∈ frontier (P.proxy : Set (E d))) :
      0 ≤ P.height x - u x ∧ P.height x - u x ≤ 2*a := by
    have h : |P.height x - Q.nodal m P.height x| ≤ a :=
      Q.interpolationError_controls P.proxyBounded P.height hb m x hx
    unfold u
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  obtain ⟨T⟩ := hfit m a (hm.trans (min_le_left _ _))
    (fun x hx => ⟨(hgap x hx).1,(hgap x hx).2.trans (hsmall.trans (min_le_left _ _))⟩)
  obtain ⟨V,hV,_,hf,hi⟩ := hvertical u (2*a) (by positivity)
    (hsmall.trans (min_le_right _ _)) (hK m a) hgap
  obtain ⟨X⟩ := hext (heightScale m) (heightScale_pos m).le
    (hm.trans (min_le_right _ _)) (T.U : Set (E d)) T.Y T.displacement T.residual
  have hVU : V '' (Ω : Set (E d)) = (T.U : Set (E d)) := hV.trans T.subgraph.symm
  have hXD : X.map '' (T.U : Set (E d)) = (T.D : Set (E d)) :=
    (X.image_eq Subset.rfl).trans T.secants
  refine ⟨T.D,T.mesh,V.trans X.map,2*M,by positivity,?_,?_,?_⟩
  · refine Eq.trans ?_ hXD
    refine Eq.trans ?_ (congrArg (fun S : Set (E d) => X.map '' S) hVU)
    rw [Set.image_image] <;> rfl
  · intro x y
    calc
      _ ≤ 2 * dist (V x) (V y) := X.forward _ _
      _ ≤ 2 * (M * dist x y) := mul_le_mul_of_nonneg_left (hf x y) (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm
  · intro x y
    calc
      _ ≤ M * dist (X.map.symm x) (X.map.symm y) := hi _ _
      _ ≤ M * (2 * dist x y) := mul_le_mul_of_nonneg_left (X.backward x y) hM.le
      _ = _ := by ring

end RitzPk.Completion.Public
