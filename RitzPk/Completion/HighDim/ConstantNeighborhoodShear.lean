import RitzPk.Completion.HighDim.NodalShear

/-!
# Actual preservation of a trial under the supported nodal shear

Pairwise disjoint open constant neighborhoods are invariant under the
actual near-identity isotopy when the shear coefficient vanishes outside
their union.  Consequently the same scalar trial survives the shear and
its inverse.  The proof fixes the boundary of each neighborhood throughout
the isotopy; it does not infer domain preservation from boundary-set
equality alone, nor presume the tangential projection is fixed.

The nodal corollary consumes complete incident-cell containment, exactly
the condition produced by the constant-network common-mesh construction.
The separate zero-boundary argument still supplies the Lipschitz nodal
coefficient before the final finite-facet vector is selected.
-/
noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.Completion.HighDim.LocalizedShear
open Set
open scoped Classical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [Nontrivial V] {ι : Type*}

theorem frontier_avoids_disjoint_open_union (U : ι → Set V)
    (hU : ∀ a, IsOpen (U a)) (hdis : Pairwise (fun a b => Disjoint (U a) (U b)))
    (a : ι) {x : V} (hx : x ∈ frontier (U a)) : x ∉ ⋃ b, U b := by
  intro hxU
  obtain ⟨b,hb⟩ := mem_iUnion.mp hxU
  by_cases hab : a=b
  · subst b
    rw [frontier,(hU a).interior_eq] at hx
    exact hx.2 hb
  · have hsub : U a ⊆ (U b)ᶜ := by
      intro y hy hby
      exact Set.disjoint_left.mp (hdis hab) hy hby
    exact (closure_minimal hsub (hU b).isClosed_compl (frontier_subset_closure hx)) hb

theorem trial_invariant_on_disjoint_constant_neighborhoods
    {L : ℝ≥0} (η : V → ℝ) (hη : LipschitzWith L η)
    (U : ι → Set V) (hU : ∀ a, IsOpen (U a))
    (hdis : Pairwise (fun a b => Disjoint (U a) (U b)))
    (hzero : ∀ x, x ∉ ⋃ a, U a → η x=0)
    (f : V → ℝ) (c : ι → ℝ) (hconstant : ∀ a x, x ∈ U a → f x=c a)
    (v : V) (hsmall : L*‖v‖₊ < 1) :
    let F := homeomorph η v hη hsmall
    (∀ a, F '' U a=U a) ∧ f ∘ F=f ∧ f ∘ F.symm=f := by
  let F := homeomorph η v hη hsmall
  have himage (a : ι) : F '' U a=U a :=
    image_open_eq_of_boundary_zero η v hη hsmall (U a) (hU a)
      (fun x hx => hzero x (frontier_avoids_disjoint_open_union U hU hdis a hx))
  have hforward (x : V) : f (F x)=f x := by
    by_cases hx : x ∈ ⋃ a, U a
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      have hFa : F x ∈ U a := by rw [← himage a]; exact ⟨x,ha,rfl⟩
      exact (hconstant a (F x) hFa).trans (hconstant a x ha).symm
    · rw [show F x=x from fixed_of_coefficient_zero η v hη hsmall (hzero x hx)]
  refine ⟨himage,funext hforward,?_⟩
  funext x
  have h := hforward (F.symm x)
  rw [F.apply_symm_apply] at h
  exact h.symm

end RitzPk.Completion.HighDim.LocalizedShear

namespace RitzPk.Completion.HighDim.NodalShear
open Set RitzMain.Analysis.Sobolev
open scoped Classical

variable {d : ℕ} {ι : Type*}

/-- Closed carrier vertices, including normal-zero boundary contacts,
are marked.  Only nonzero nodal values activate their complete stars. -/
theorem activeStarsInside_of_carrier_stars
    (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (ℓ : E d →ₗ[ℝ] ℝ) (C U : ι → Set (E d))
    (hstar : ∀ a, ∀ s ∈ K.faces,
      (convexHull ℝ (s : Set (E d)) ∩ C a).Nonempty →
      convexHull ℝ (s : Set (E d)) ⊆ U a) :
    ActiveStarsInside K ℓ (⋃ a, C a) (⋃ a, U a) := by
  intro s z hz hmarked _hnormal
  obtain ⟨a,ha⟩ := mem_iUnion.mp hmarked
  intro x hx
  exact mem_iUnion.mpr ⟨a,hstar a s.val s.property.1
    ⟨z,subset_convexHull ℝ _ hz,ha⟩ hx⟩

/-- A consumer of the actual resolved carrier stars and the actual
boundary-zero nodal coefficient.  It uses one coefficient and one
global map; constants are not independently reselected on image cells. -/
theorem nodal_shear_preserves_constant_trial [NeZero d]
    (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (ℓ : E d →ₗ[ℝ] ℝ) (C U : ι → Set (E d))
    (hU : ∀ a, IsOpen (U a)) (hdis : Pairwise (fun a b => Disjoint (U a) (U b)))
    (hstar : ∀ a, ∀ s ∈ K.faces,
      (convexHull ℝ (s : Set (E d)) ∩ C a).Nonempty →
      convexHull ℝ (s : Set (E d)) ⊆ U a)
    (f : E d → ℝ) (c : ι → ℝ) (hconstant : ∀ a x, x ∈ U a → f x=c a)
    {L : ℝ≥0} (hLip : LipschitzWith L (coefficient K ℓ (⋃ a, C a)))
    (v : E d) (hsmall : L*‖v‖₊ < 1) :
    let F := LocalizedShear.homeomorph (coefficient K ℓ (⋃ a, C a)) v hLip hsmall
    (∀ a, F '' U a=U a) ∧ f ∘ F=f ∧ f ∘ F.symm=f := by
  apply LocalizedShear.trial_invariant_on_disjoint_constant_neighborhoods
    (coefficient K ℓ (⋃ a, C a)) hLip U hU hdis
      (fun x hx => coefficient_zero_outside K ℓ (⋃ a, C a) (⋃ a, U a)
        (activeStarsInside_of_carrier_stars K ℓ C U hstar) hx)
    f c hconstant v hsmall

end RitzPk.Completion.HighDim.NodalShear
