import RitzPk.FitV8Signed

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Inputs
open MeasureTheory Set Filter Completion.Geometry.FaithfulLift
open scoped Topology Distributions NNReal
variable {d k q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
    {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {R : FixedRealization Ω} {K : ℝ≥0} {G : PolynomialGeometryConstants}

theorem transport_fixed (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (j : ℕ) (hl : LipschitzWith K (X.globalHomeomorphism j)) (u : H01 Ω)
    (v : E d → ℝ) (hv : H01_value Ω u =ᵐ[volume] v) (hs : tsupport v ⊆ C.support) :
    H01_inclusion (F.inner j) ((X.transport j).map u) = H01_inclusion X.ambientContains u := by
  let T := X.transport j
  let e := X.globalHomeomorphism j
  have he (x : E d) : T.inverse x = e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (congrFun (X.globalMap j) _).trans (T.forward_inverse x)
  have hp (x) (hx : v x ≠ 0) : e x = x :=
    (congrFun (X.globalMap j) _).trans (X.supportFixed j x (hs (subset_tsupport _ hx)))
  have hi (x) : v (e.symm x) = v x := by
    by_cases h : v x = 0
    · by_cases h' : v (e.symm x) = 0
      · exact h'.trans h.symm
      · exact congrArg v ((hp _ h').symm.trans (e.apply_symm_apply x))
    · exact congrArg v (e.injective ((e.apply_symm_apply _).trans (hp x h).symm))
  apply H01_value_injective B
  rw [H01_inclusion_value,H01_inclusion_value]
  apply Lp.ext
  filter_upwards [T.representation u,ae_symm e hl hv,hv] with x hx ha hb
  refine hx.trans ?_
  rw [Function.comp_apply,he]
  exact ha.trans ((hi x).trans hb.symm)

theorem signed_inputs (Z : Reading R q K G F) (hd3 : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℕ → ℝ), (∃ M : ℝ, ∀ j, |a j| ≤ M) →
      ∃ u : H01 Ω, let v := fun x => ∑' j, a j * F.source j x
                   H01_value Ω u =ᵐ[volume] v ∧ tsupport v ⊆ C.support ∧
                   (Tendsto a atTop (𝓝 0) → Continuous v) ∧
                   (∀ x, x ≠ Z.separated.limitPoint → ContDiffAt ℝ (↑(⊤ : ℕ∞)) v x) ∧
                   (∀ j, H01_inclusion (F.inner j) ((Z.motion.transport j).map u) =
                     Z.motion.fixedInput u) ∧
                   ∀ j, |a j| * c * C.growth^(j+1) ≤
                     (physicalEssentialSup B ((F.stage j).ambientOperator B (F.inner j) hd
                       (Z.motion.fixedInput u))).toReal := by
  obtain ⟨D,_,_,hC,hs,hout,hg,_,_⟩ := Z.fixed hd3
  refine ⟨D.c / D.reaction,div_pos D.c_pos D.reaction_pos,?_⟩
  rintro a ⟨M,ha⟩
  obtain ⟨u,hu⟩ := restrict_input D hd a ha R.mesh.bounded Z.motion.ambientContains
    (hC.subset.trans Z.motion.supportOriginal)
  obtain ⟨hv,hct⟩ := realize D hd a ha
  have hval : H01_value Ω u =ᵐ[volume] D.value a := by
    rwa [← hu,H01_inclusion_value] at hv
  have he : (fun x => ∑' j, a j * F.source j x) = D.value a := by
    funext x
    exact tsum_congr fun j => by rw [hs j]
  have ht := (D.value_support a).trans hC.subset
  refine ⟨u,?_⟩
  dsimp only
  rw [he]
  refine ⟨hval,ht,hct,?_,fun j => transport_fixed Z.motion j (Z.lip j) u _ hval ht,?_⟩
  · intro x hx
    obtain ⟨U,hU,hxU,hfin⟩ := Z.separated.locallyFinite x hx
    let s := hfin.toFinset
    have hl : D.value a =ᶠ[𝓝 x] fun y => ∑ i ∈ s, a i * D.source i y := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      apply tsum_eq_sum
      intro i hi
      rw [hs i]
      have hz : F.source i y = 0 := by
        by_contra hn
        exact hi (hfin.mem_toFinset.mpr ⟨y,hy,Z.support i (subset_tsupport _ hn)⟩)
      rw [hz,mul_zero]
    exact (ContDiffAt.sum (fun i _ => contDiffAt_const.mul
      ((D.source i).contDiff.contDiffAt))).congr_of_eventuallyEq hl
  · intro j
    change _ ≤ (physicalEssentialSup B ((F.stage j).ambientOperator B (F.inner j) hd
      (H01_inclusion Z.motion.ambientContains u))).toReal
    rw [hu,← hout,← hg]
    exact le_trans (le_of_eq (by ring)) (signed_growth D hd a ha j)

end RitzPk.FitV8
