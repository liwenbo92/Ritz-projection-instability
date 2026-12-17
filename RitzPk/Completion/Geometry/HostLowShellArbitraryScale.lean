import RitzPk.Completion.Geometry.HostLowShellUnsplit
import RitzPk.Completion.Geometry.HostDyadicRadius

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise

variable {d : ℕ} {Q U : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqShellScale : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

def lowShellScaledDerivative (A : E d ≃L[ℝ] E d) (t : ℝ) (ht : 0<t) :
    E d ≃L[ℝ] E d :=
  (show E d ≃ₗ[ℝ] E d from
    { toFun := fun x => t • A x
      invFun := fun y => t⁻¹ • A.symm y
      left_inv := by
        intro x
        simp only [map_smul,A.symm_apply_apply,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
      right_inv := by
        intro y
        simp only [map_smul,A.apply_symm_apply,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
      map_add' := by intro x y; simp only [map_add,smul_add]
      map_smul' := by intro s x; simp only [map_smul,smul_smul,RingHom.id_apply]; congr 1; ring }).toContinuousLinearEquiv

@[simp] theorem lowShellScaledDerivative_apply (A : E d ≃L[ℝ] E d)
    (t : ℝ) (ht : 0<t) (x : E d) : lowShellScaledDerivative A t ht x=t • A x := rfl

@[simp] theorem lowShellScaledDerivative_symm_apply (A : E d ≃L[ℝ] E d)
    (t : ℝ) (ht : 0<t) (x : E d) :
    (lowShellScaledDerivative A t ht).symm x=t⁻¹ • A.symm x := rfl

theorem lowShellScaledDerivative_bounds (A : E d ≃L[ℝ] E d)
    {L t : ℝ} (hL : 0<L) (ht : 0<t) (htlo : (1/2 : ℝ)<t) (hthi : t≤1)
    (hA : ‖A.toContinuousLinearMap‖≤L) (hAi : ‖A.symm.toContinuousLinearMap‖≤L) :
    ‖(lowShellScaledDerivative A t ht).toContinuousLinearMap‖≤2*L ∧
      ‖(lowShellScaledDerivative A t ht).symm.toContinuousLinearMap‖≤2*L := by
  have hf : (lowShellScaledDerivative A t ht).toContinuousLinearMap=t • A.toContinuousLinearMap := by
    ext x
    rfl
  have hi : (lowShellScaledDerivative A t ht).symm.toContinuousLinearMap=
      t⁻¹ • A.symm.toContinuousLinearMap := by
    ext x
    rfl
  have htinv : t⁻¹≤2 := by
    rw [← one_div]
    apply (div_le_iff₀ ht).mpr
    linarith
  constructor
  · rw [hf,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_le_mul hthi hA (norm_nonneg _) (by norm_num)).trans (by nlinarith [hL])
  · rw [hi,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul htinv hAi (norm_nonneg _) (by norm_num)

/-- This is equality of the complete affine equivalences. It does not
alter the actual derivative used in the low-moment metric field. -/
theorem lowShellScaledDerivative_insertion (p : E d) (A : E d ≃L[ℝ] E d)
    {σ β : ℝ} (hσ : 0<σ) (hβ : 0<β) :
    lowAffineInsertion p (lowShellScaledDerivative A (β/σ) (div_pos hβ hσ)) β hβ=
      lowAffineInsertion p A σ hσ := by
  ext ξ : 1
  simp only [lowAffineInsertion_apply,lowShellScaledDerivative_symm_apply,smul_smul]
  rw [show β * (β / σ)⁻¹ = σ by field_simp [hβ.ne',hσ.ne']]

theorem exists_lowShell_auxiliary_scale {ρ σ : ℝ} (hρ : 0<ρ) (hσ : 0<σ) (hσρ : σ≤ρ) :
    ∃ N : ℕ, σ/2<ρ*lowShellDyadicScale N ∧ ρ*lowShellDyadicScale N≤σ := by
  obtain ⟨N,hNpos,hNlo,hNhi,hNmax,hNlargest⟩ :=
    exists_host_dyadic_radius ρ σ 1 hρ hσ zero_lt_one
      (by simpa only [mul_one] using hσρ) 1 1 zero_lt_one le_rfl le_rfl
  refine ⟨N,?_,?_⟩
  · simpa only [one_pow,mul_one,div_one,RitzMain.Analysis.ScaleSelection.dyadic,
      lowShellDyadicScale] using hNlo
  · simpa only [one_pow,mul_one,div_one,RitzMain.Analysis.ScaleSelection.dyadic,
      lowShellDyadicScale] using hNhi

/-- Every sufficiently small prescribed sigma is supported. The
returned geometric minimum is a structural constant times sigma h,
independently of the host centre, true derivative, source and signal. -/
theorem exists_lowShell_arbitraryScaleUnsplit (hd : 0<d)
    (b₀ : AffineBasis (Fin (d+1)) ℝ (E d)) (V : Finset (E d))
    (h0 : (0 : E d)∈interior (convexHull ℝ (V : Set (E d))))
    (B : BoundaryFittedMesh Q)
    (hBspace : B.complex.space=convexHull ℝ (V : Set (E d)))
    (hQ : (Q : Set (E d))=interior (convexHull ℝ (V : Set (E d))))
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hU : (U : Set (E d))=interior (affineBasisHull b))
    (L r Cm κ : ℝ) (hL : 0<L) (hr : 0<r) (hCm : 0<Cm) (hκ : 0<κ) :
    ∃ σcap c κout : ℝ, 0<σcap ∧ 0<c ∧ 0<κout ∧
      ∀ (p : E d) (A : E d ≃L[ℝ] E d),
        ‖A.toContinuousLinearMap‖≤L → ‖A.symm.toContinuousLinearMap‖≤L →
        closedBall p r⊆affineBasisHull b →
        ∀ (σ h : ℝ) (hσ : 0<σ), σ≤σcap → 0<h → h≤1 →
        ∀ R : BoundaryFittedMesh Q, R.ShapeBound κ → Cm*h≤R.minDiameter →
          traceFaceSets R (frontier (Q : Set (E d)))=
            traceFaceSets B (frontier (Q : Set (E d))) →
          ∃ F : BoundaryFittedMesh U,
            traceFaceSets F (frontier (U : Set (E d)))=
              traceFaceSets (SuppliedFamily.unsplitReferenceTemplate b hU)
                (frontier (U : Set (E d))) ∧
            lowAffineInsertion p A σ hσ '' closure (Q : Set (E d))⊆interior (affineBasisHull b) ∧
            (∀ s∈R.complex.faces,s.image (lowAffineInsertion p A σ hσ).toAffineMap∈F.complex.faces) ∧
            (∀ s∈F.complex.faces,
              (∃ t∈R.complex.faces,s=t.image (lowAffineInsertion p A σ hσ).toAffineMap) ∨
                Disjoint (convexHull ℝ (s : Set (E d)))
                  (lowAffineInsertion p A σ hσ '' (Q : Set (E d)))) ∧
            c*σ*h≤F.minDiameter ∧ F.ShapeBound κout := by
  obtain ⟨ρ,hρ,ar,ac,κs,har,hac,hκs,hmesh⟩ := exists_lowShell_unsplitInsertions
    hd b₀ V h0 B hBspace hQ b hU (2*L) r (by positivity) hr
  let m : ℝ := min (ρ*min Cm ar) ac
  let c : ℝ := m/(4*ρ*L)
  let κout : ℝ := (2*L)^2*max κ κs
  have hm : 0<m := lt_min (mul_pos hρ (lt_min hCm har)) hac
  have hc : 0<c := div_pos hm (by positivity)
  have hκout : 0<κout := mul_pos (sq_pos_of_pos (by positivity))
    (hκ.trans_le (le_max_left _ _))
  refine ⟨ρ,c,κout,hρ,hc,hκout,?_⟩
  intro p A hA hAi hclear σ h hσ hσρ hh hh1 R hRshape hRmin hRtrace
  obtain ⟨N,hβlo,hβhi⟩ := exists_lowShell_auxiliary_scale hρ hσ hσρ
  let β : ℝ := ρ*lowShellDyadicScale N
  have hβ : 0<β := mul_pos hρ (lowShellDyadicScale_pos N)
  let t : ℝ := β/σ
  have ht : 0<t := div_pos hβ hσ
  have htlo : (1/2 : ℝ)<t := (lt_div_iff₀ hσ).mpr (by simpa only [β,div_eq_mul_inv,one_mul,mul_comm] using! hβlo)
  have hthi : t≤1 := (div_le_one hσ).mpr hβhi
  let A' := lowShellScaledDerivative A t ht
  obtain ⟨hA',hAi'⟩ := lowShellScaledDerivative_bounds A hL ht htlo hthi hA hAi
  obtain ⟨F,hFtrace,hFpatch,hFcore,hFoutside,hFmin,hFshape⟩ :=
    hmesh p A' hA' hAi' hclear R κ hRshape hRtrace N
  have heq : lowAffineInsertion p A' β hβ=lowAffineInsertion p A σ hσ :=
    lowShellScaledDerivative_insertion p A hσ hβ
  change lowAffineInsertion p A' β hβ '' _⊆_ at hFpatch
  change ∀ s∈R.complex.faces,s.image (lowAffineInsertion p A' β hβ).toAffineMap∈F.complex.faces at hFcore
  change ∀ s∈F.complex.faces,
    (∃ t∈R.complex.faces,s=t.image (lowAffineInsertion p A' β hβ).toAffineMap) ∨
      Disjoint (convexHull ℝ (s : Set (E d)))
        (lowAffineInsertion p A' β hβ '' (Q : Set (E d))) at hFoutside
  rw [heq] at hFpatch hFcore hFoutside
  refine ⟨F,hFtrace,hFpatch,hFcore,hFoutside,?_,hFshape⟩
  have hcharge := lowShell_uniformFilling_minimum_from_resolution hρ har hac hCm hh hh1 hRmin N
  have hring : (lowShellDyadicScale N*m*h)/(2*L)≤F.minDiameter :=
    (div_le_div_of_nonneg_right hcharge (by positivity : 0≤2*L)).trans hFmin
  apply le_trans _ hring
  apply (le_div_iff₀ (by positivity : 0<2*L)).mpr
  have hβweak : σ/2≤ρ*lowShellDyadicScale N := hβlo.le
  have hweighted := mul_le_mul_of_nonneg_left hβweak (mul_nonneg (div_nonneg hm.le hρ.le) hh.le)
  convert! hweighted using 1 <;> (try dsimp only [c]) <;> field_simp [hρ.ne',hL.ne'] <;> ring

end RitzPk.Completion.Geometry.Host
