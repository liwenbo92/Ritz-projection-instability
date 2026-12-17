import RitzPk.Completion.Geometry.PieceNormalClosedFields
import RitzMain.Analysis.BarycentricGradients

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open scoped BigOperators

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem affineBasis_sum_coord_sub (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (x ξ : E d) : (∑ j, b.coord j x • (b j-ξ))=x-ξ := by
  simp only [smul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_smul,b.sum_coord_apply_eq_one,one_smul]
  congr 1
  rw [← Finset.affineCombination_eq_linear_combination _ _ _
    (b.sum_coord_apply_eq_one x),b.affineCombination_coord_eq_self]

/-- No dimension-counting or artificial face basis is needed to recover
the whole tangent space from the original closed facet. -/
theorem facet_directions_eq_ker (P : BoundaryPresentation Ω q) (i : Fin P.count)
    {ξ : E d} (hξ : ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i)) :
    originalFacetDirections P i=LinearMap.ker (facetInwardCovector P i).toLinearMap := by
  classical
  apply le_antisymm
  · intro v hv
    exact facetInwardCovector_tangent P i v hv
  · intro v hv
    change facetInwardCovector P i v=0 at hv
    let b := FixedChart.referenceBasis P.realization.mesh (P.cell i)
    have hcoord : b.coord (facetOmittedIndex P i) (ξ+v)=0 := by
      have he := facetInwardCovector_sub P i (ξ+v) ξ
      rw [add_sub_cancel_left,facet_omitted_coordinate_zero P i hξ,sub_zero,hv] at he
      exact he.symm
    have hsum : (∑ j, b.coord j (ξ+v) • (b j-ξ))=v := by
      simpa only [add_sub_cancel_left] using affineBasis_sum_coord_sub b (ξ+v) ξ
    rw [← hsum]
    apply Submodule.sum_mem
    intro j hj
    by_cases hjo : j=facetOmittedIndex P i
    · subst j
      rw [hcoord,zero_smul]
      exact Submodule.zero_mem _
    · have hjface : j ∈ P.face i := by
        rw [facet_eq_univ_erase P i]
        exact Finset.mem_erase.mpr ⟨hjo,Finset.mem_univ _⟩
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨b j,?_,ξ,hξ,rfl⟩
      exact subset_convexHull ℝ _ (mem_image_of_mem _ hjface)

/-- An acute pair of unit normals is quantitatively determined by the
actual tangent maps. All hypotheses are linear identities on an actual
subspace; no normal-error estimate is supplied as an argument. -/
theorem unit_normal_comparison_of_tangent_maps
    (V : Submodule ℝ (E d)) (A B F G : E d →L[ℝ] E d)
    {n m : E d} (hn : ‖n‖=1) (hm : ‖m‖=1) (hangle : 0≤ inner ℝ n m)
    (hAB : A.comp B=ContinuousLinearMap.id ℝ (E d))
    (hpreimage : ∀ w : E d, inner ℝ n w=0 → B w ∈ V)
    (hFA : ∀ v ∈ V, F v=A v)
    (hmG : ∀ v ∈ V, inner ℝ m (G v)=0) :
    dist n m ≤ 2*‖B‖*‖F-G‖ := by
  let a : ℝ := inner ℝ n m
  let w : E d := m-a • n
  have ha : 0≤a := hangle
  have ha1 : a≤1 := by simpa only [hn,hm,mul_one] using real_inner_le_norm n m
  have hcomm : inner ℝ m n=inner ℝ n m := real_inner_comm n m
  have hsq : ‖w‖^2=1-a^2 := by
    dsimp only [w,a]
    simp only [norm_sub_sq_real,inner_smul_right,hcomm,norm_smul,
      Real.norm_eq_abs,hn,hm,mul_one,sq_abs]
    ring
  have hsubsq : ‖n-m‖^2=2-2*a := by
    simp only [norm_sub_sq_real,hn,hm,a]
    ring
  have hchord : ‖n-m‖≤2*‖w‖ := by
    have hp : 0≤a*(1-a) := mul_nonneg ha (sub_nonneg.mpr ha1)
    nlinarith [norm_nonneg (n-m),norm_nonneg w]
  have hperp : inner ℝ n w=0 := by
    simp only [w,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hn,a]
    ring
  have hmw : inner ℝ m w=1-a^2 := by
    simp only [w,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hm,hcomm,a]
    ring
  have hV : B w ∈ V := hpreimage w hperp
  have hright : A (B w)=w := by
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
      congrArg (fun L : E d →L[ℝ] E d => L w) hAB
  have hpair : ‖w‖^2=inner ℝ m ((F-G) (B w)) := by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,hmG _ hV,hFA _ hV,hright,sub_zero]
    exact hsq.trans hmw.symm
  have hbound : ‖w‖^2≤(‖B‖*‖F-G‖)*‖w‖ := by
    calc
      ‖w‖^2 = inner ℝ m ((F-G) (B w)) := hpair
      _ ≤ ‖m‖*‖(F-G) (B w)‖ := real_inner_le_norm _ _
      _ = ‖(F-G) (B w)‖ := by rw [hm,one_mul]
      _ ≤ ‖F-G‖*‖B w‖ := (F-G).le_opNorm _
      _ ≤ ‖F-G‖*(‖B‖*‖w‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm w) (norm_nonneg _)
      _ = (‖B‖*‖F-G‖)*‖w‖ := by ring
  have hw : ‖w‖≤‖B‖*‖F-G‖ := by
    by_cases hz : ‖w‖=0
    · rw [hz]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hp : 0<‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      apply (mul_le_mul_iff_left₀ hp).mp
      simpa only [pow_two] using hbound
  rw [dist_eq_norm]
  calc
    ‖n-m‖ ≤ 2*‖w‖ := hchord
    _ ≤ 2*(‖B‖*‖F-G‖) := mul_le_mul_of_nonneg_left hw (by norm_num)
    _ = 2*‖B‖*‖F-G‖ := by ring

end RitzPk.Completion.Geometry.PieceNormal
