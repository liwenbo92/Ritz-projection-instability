import V09Audit.Reflect
import V09Audit.SimplexExtGeom

/-! Local extension at a point of any abstract simplex. A positive
barycentric coordinate absorbs slack, so only the vanishing coordinates
have to be reflected. The size of the neighborhood may decrease at
each step and is never assumed uniform over the face. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d q : ℕ}
private def corner (I : Finset (Fin N)) : Set (E N) :=
  {x | ∀ i ∈ I, 0 ≤ x i}

private theorem corner_unique (I : Finset (Fin N)) : UniqueDiffOn ℝ (corner I) := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab i hi
    exact add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))
  · let x : E N := WithLp.toLp 2 (fun _ => 1)
    refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
    have h : ∀ᶠ y in 𝓝 x, ∀ i : Fin N, 0 < y i := by
      apply eventually_all.mpr
      intro i
      exact (scalar_smooth i).continuous.continuousAt.eventually
        (lt_mem_nhds (show 0 < x i from zero_lt_one))
    filter_upwards [h] with y hy i _
    exact (hy i).le

private theorem extend_corner
    (I : Finset (Fin N)) (x : E N) (hx : ∀ i ∈ I, x i = 0)
    (U : Set (E N)) (ho : IsOpen U) (hu : x ∈ U)
    (f : E N → ℝ) (hf : ContDiffOn ℝ q f (corner I ∩ U)) :
    ∃ g : E N → ℝ, ContDiffAt ℝ q g x ∧ g =ᶠ[𝓝[corner I] x] f := by
  induction I using Finset.induction_on generalizing U f with
  | empty =>
    refine ⟨f,hf.contDiffAt ?_,EventuallyEq.rfl⟩
    simpa [corner] using ho.mem_nhds hu
  | @insert i I hi ih =>
    let φ : E N →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) i
    let v := vertex i
    let r (k : Fin (q+1)) (y : E N) := y + (-((k.val:ℝ)+2) * φ y) • v
    have hc (k) : Continuous (r k) :=
      continuous_id.add ((continuous_const.mul φ.continuous).smul continuous_const)
    let V := U ∩ ⋂ k, (r k) ⁻¹' U
    have hv : IsOpen V := ho.inter (isOpen_iInter_of_finite fun k => ho.preimage (hc k))
    have hvx : x ∈ V := by
      have hix : φ x = 0 := hx i (Finset.mem_insert_self _ _)
      refine ⟨hu,mem_iInter.mpr fun k => ?_⟩
      simpa only [mem_preimage,r,hix,mul_zero,zero_smul,add_zero] using hu
    have hp : ∀ y ∈ corner I ∩ V, 0 ≤ φ y → y ∈ corner (insert i I) ∩ U := by
      intro y hy h
      refine ⟨?_,hy.2.1⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact h
      · exact hy.1 j hj
    have hn : ∀ k, ∀ y ∈ corner I ∩ V, φ y ≤ 0 → r k y ∈ corner (insert i I) ∩ U := by
      intro k y hy h
      refine ⟨?_,mem_iInter.mp hy.2.2 k⟩
      intro j hj
      change 0 ≤ y j + (-((k.val:ℝ)+2) * y i) * v j
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have hvj : v j = 1 := by simp [v,vertex,EuclideanSpace.basisFun_apply]
        rw [hvj,mul_one]
        have hle : y j ≤ 0 := h
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k.val) hle]
      · have hvj : v j = 0 := by
          simp [v,vertex,EuclideanSpace.basisFun_apply,ne_of_mem_of_not_mem hj hi]
        rw [hvj,mul_zero,add_zero]
        exact hy.1 j hj
    obtain ⟨g,hg,he⟩ := Reflect.extend q φ v ((corner_unique _).inter ho) hp hn hf
    obtain ⟨w,hw,hwg⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj)) V hv hvx g hg
    have hsub : corner (insert i I) ⊆ corner I :=
      fun y hy j hj => hy j (Finset.mem_insert_of_mem hj)
    refine ⟨w,hw,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hvx),
      hwg.filter_mono (nhdsWithin_mono x hsub)] with y hy hyV hwy
    exact hwy.trans (he ⟨⟨hsub hy,hyV⟩,hy i (Finset.mem_insert_self _ _)⟩)

private theorem face_germ
    (σ : Finset (Fin N)) (f : E N → ℝ) (hf : ContDiffOn ℝ q f (face σ))
    (x : E N) (hx : x ∈ face σ) :
    ∃ g : E N → ℝ, ContDiffAt ℝ q g x ∧ g =ᶠ[𝓝[face σ] x] f := by
  obtain ⟨j,hj,hpos⟩ : ∃ j ∈ σ, 0 < x j := by
    by_contra! hn
    have h := Finset.sum_nonpos hn
    rw [sum_face hx] at h
    exact one_pos.not_ge h
  let I := σ.filter (fun i => x i = 0)
  have hnear : ∀ᶠ y in 𝓝 x, ∀ i ∈ σ, 0 < x i → 0 < collapse σ j y i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro hi
    apply eventually_all.mpr
    intro hxi
    have hc : Continuous (fun y => collapse σ j y i) :=
      (scalar_smooth i).continuous.comp (collapse_smooth σ j).continuous
    exact hc.continuousAt.eventually (lt_mem_nhds (by rwa [collapse_fixed σ j hx] :
      0 < collapse σ j x i))
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp hnear
  have hm : MapsTo (collapse σ j) (corner I ∩ U) (face σ) := by
    intro y hy
    apply collapse_face hj
    intro i hi
    rcases (hx.1 i).eq_or_lt with h|h
    · have hne : i ≠ j := fun e => by subst i; exact hpos.ne h
      simpa [collapse,hi,hne] using hy.1 i (Finset.mem_filter.mpr ⟨hi,h.symm⟩)
    · exact (hU hy.2 i hi h).le
  obtain ⟨g,hg,he⟩ := extend_corner I x (fun i hi => (Finset.mem_filter.mp hi).2)
    U ho hu _ (hf.comp (collapse_regular σ j q).contDiffOn hm)
  refine ⟨g,hg,?_⟩
  have hsub : face σ ⊆ corner I := fun _ hy i _ => hy.1 i
  filter_upwards [self_mem_nhdsWithin,he.filter_mono (nhdsWithin_mono x hsub)] with y hy hey
  exact hey.trans (congrArg f (collapse_fixed σ j hy))

/-- An intrinsic order-q map on a closed abstract face has an order-q
extension. The input carries no prescribed values on a neighborhood. -/
theorem face_extension
    (σ : Finset (Fin N)) (f : E N → E d) (hf : ContDiffOn ℝ q f (face σ)) :
    ∃ g : E N → E d, ContDiff ℝ q g ∧ EqOn g f (face σ) := by
  have h (i : Fin d) : ∃ g : E N → ℝ, ContDiff ℝ q g ∧ EqOn g (fun x => f x i) (face σ) := by
    have hfi : ContDiffOn ℝ q (fun x => f x i) (face σ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff.comp_contDiffOn hf
    obtain ⟨g,U,hU,hsub,hg,he⟩ := Completion.Geometry.compact_scalar_extension_of_finite_order
      (n := q) (by simp) (face_compact σ) _ (face_germ σ _ hfi)
    let G : E N → E 1 := fun x => WithLp.toLp 2 (fun _ => g x)
    have hG : ContDiffOn ℝ q G U := (contDiffOn_piLp 2).mpr (fun _ => hg)
    obtain ⟨w,hw,hwg⟩ := globalize (face_compact σ).isClosed hU hsub hG
    exact ⟨fun x => w x 0, (contDiff_piLp 2).mp hw 0,fun x hx =>
      (congrArg (fun v : E 1 => v 0) (hwg x hx).eq_of_nhds).trans (he hx)⟩
  choose g hg he using h
  refine ⟨fun x => WithLp.toLp 2 (fun i => g i x),(contDiff_piLp 2).mpr hg,?_⟩
  intro x hx
  ext i
  exact he i hx

end RitzPk.Presentation
end
