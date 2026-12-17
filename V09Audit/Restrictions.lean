import RitzPk.Completion.Public.RegularTransportPieces
import RitzPk.Completion.Public.AffineCommonInput
import RitzPk.FixedV9Common
import V09Audit.Alternatives

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open Completion Completion.Public Completion.Geometry Completion.Geometry.Host
open Completion.Public.ChartsV09 DomainV5.FixedV09
open scoped Classical ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {M : MappedMesh Ω}
    {R : FixedRealization Ω} {m : WithTop ℕ∞}

def Regular (M : MappedMesh Ω) (m : WithTop ℕ∞) : Prop :=
  ∀ i, ∃ (f : E d → E d) (U : Set (E d)),
    EqOn f (M.T i).forward (M.T i).refCell ∧ IsOpen U ∧ (M.T i).refCell ⊆ U ∧
    ContDiffOn ℝ m f U ∧ ∀ x ∈ U, ∃ A : E d ≃L[ℝ] E d,
      fderiv ℝ f x = A.toContinuousLinearMap

theorem restrict_regular (S : FixedRefinement R M) (hm : m ≠ 0) (hr : Regular R.mesh m) :
    Regular M m := by
  intro i
  let a := S.reference i
  have hi : Function.Injective a := by
    apply AvailableHost.affine_injective_of_injOn (U := (M.T i).refCell)
    · rw [← AvailableHost.referenceBasis_hull M i]
      exact affineBasisHull_interior_nonempty _
    intro x hx y hy h
    apply chart_forward_injOn (M.T i) hx hy
    rw [S.forwardIdentity i hx,S.forwardIdentity i hy]
    exact congrArg (R.mesh.T (S.parent i)).forward h
  let A := LinearEquiv.ofBijective a.linear
    ⟨a.linear_injective_iff.mpr hi,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp
        (a.linear_injective_iff.mpr hi)⟩
  let L := A.toContinuousLinearEquiv
  have eq : (a : E d → E d) = fun x => L.toContinuousLinearMap x + a 0 := by
    funext x
    simpa only [vadd_eq_add,add_zero] using! a.map_vadd (0 : E d) x
  have ha : ContDiff ℝ m (a : E d → E d) := by
    rw [eq]
    exact L.toContinuousLinearMap.contDiff.add contDiff_const
  obtain ⟨f,U,hf,ho,hs,hr',hD⟩ := hr (S.parent i)
  refine ⟨f ∘ a,a ⁻¹' U,?_,ho.preimage ha.continuous,fun x hx => hs (S.referenceInto i hx),
    hr'.comp ha.contDiffOn (fun _ h => h),?_⟩
  · exact fun x hx => (hf (S.referenceInto i hx)).trans (S.forwardIdentity i hx).symm
  intro x hx
  obtain ⟨B,hB⟩ := hD (a x) hx
  have hdx : HasFDerivAt a L.toContinuousLinearMap x := by
    rw [eq]
    exact L.toContinuousLinearMap.hasFDerivAt.add_const (a 0)
  have hy := ((hr'.contDiffAt (ho.mem_nhds hx)).differentiableAt hm).hasFDerivAt
  exact ⟨L.trans B,by rw [(hy.comp x hdx).fderiv,hB]; rfl⟩

def AllRows (hd : 2 ≤ d) (P : MappedMesh Ω → Prop) :=
  ∃ R : FixedRealization Ω,
    (∀ M, FixedRefinement R M → P M) ∧ Nested R hd ∧
    (∀ hd3 : 3 ≤ d, ∀ ell ε : ℝ, 0 < ell → 0 < ε → Common R hd3 ell ε)

theorem rows_of_realization (hd : 2 ≤ d) (P : MappedMesh Ω → Prop)
    (R : FixedRealization Ω) (h : ∀ M, FixedRefinement R M → P M) :
    AllRows hd P := ⟨R,h,nested hd R,common R⟩

theorem rows_of_charts (hd : 2 ≤ d) (hm : m ≠ 0)
    {W : Ambient Ω} {q : ℕ} (R : Realized W q) (h : Through W m) :
    AllRows (Ω := Ω) hd (fun M => Regular M m) := by
  apply rows_of_realization hd _ R.toRegularRealization.toFixedRealization
  intro M S
  apply restrict_regular S hm
  intro i
  obtain ⟨f,U,hf,ho,hK,hg,hi⟩ := h (R.enumeration i)
  rw [← R.reference i] at hf hK
  exact ⟨f,U,hf.trans (R.agrees i).symm,ho,hK,hg,hi⟩

theorem nested_and_common (hd : 2 ≤ d) (hb : Bornology.IsBounded (Ω : Set (E d)))
    (hn : (Ω : Set (E d)).Nonempty) :
    (BoundaryFittedMesh Ω → AllRows (Ω := Ω) hd (fun M => ∀ i, M.WholeMapAffine i)) ∧
    (HasOneSidedLipschitzBoundary (Ω : Set (E d)) → AllRows (Ω := Ω) hd (fun _ => True)) ∧
    (∀ q : ℕ, 1 ≤ q → HasOneSidedRegularBoundary (Ω : Set (E d)) q →
      AllRows (Ω := Ω) hd (fun M => Regular M q)) ∧
    (HasOneSidedSmoothBoundary (Ω : Set (E d)) → AllRows (Ω := Ω) hd (fun M => Regular M ∞)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro M
    obtain ⟨R,hR⟩ := identity_fixed_realization M hn
    exact rows_of_realization hd _ R fun _ S => identity_refinement_affine hR S
  · intro h
    obtain ⟨W,R,_⟩ := lemma_7_1 hd hb hn h
    exact rows_of_realization hd _ R fun _ _ => trivial
  · intro q hq h
    obtain ⟨W,R,hR⟩ := ChartsV09.finite hd hq hb hn h
    have hq' : (q : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    exact rows_of_charts hd hq' R (through R hq' hR)
  intro h
  obtain ⟨W,R,hR⟩ := ChartsV09.smooth hd hb hn h
  exact rows_of_charts hd (by simp) R (through R (by simp) hR)
end RitzPk.V09Audit
end
