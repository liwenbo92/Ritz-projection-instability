import RitzPk.Completion.Public.RegularFilteredFamilies

/-!
# One normalization for a smooth sequence of stages

Every finite derivative estimate uses the same canonical affine maps.
The inverse bound at order r is selected from the uniform finite-order
estimate at order r+1. This choice only affects constants and is made
before the mesh, grading pair or any physical point is specified.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev Set Metric
open RitzPk.Completion.Geometry
open PolynomialHistory.NodalImage
open scoped Classical

variable {d : ℕ} {a κ D L K : ℝ} {H : ℕ → ℝ}

/-- Only the forward sequence is specified here. The metric estimate
supplies both first derivatives. -/
def smoothConstants (ha : 0 < a) (hL : 0 < L) (hK : 0 < K) (hH : ∀ r, 0 ≤ H r) :
    RegularGeometryConstants where
  metric := L
  transport := 12*a
  layer := 1
  forward r := L + H r * K^r
  inverse _ := L
  metric_pos := hL
  transport_pos := by positivity
  layer_pos := zero_lt_one
  forward_pos r := add_pos_of_pos_of_nonneg hL (mul_nonneg (hH r) (pow_nonneg hK.le r))
  inverse_pos _ := hL

/-- Taking the order diagonal in the constants incurs no change to M.
The spare order avoids a branch on r=0. No extra regularity of a
finite-order presentation is inferred. -/
theorem smooth_inverse_sequence (hd : 0 < d) (G : RegularGeometryConstants) :
    ∃ I : ℕ → ℝ, ∀ {Ω : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh Ω),
      (∀ m : ℕ, ForwardMaps M m G) → (∀ j, (M j).maxDiameter ≤ 1) →
      ∀ m : ℕ, Nonempty (NormalizedRegularMaps M m (inverseBudget G I)) := by
  choose I hi using fun r : ℕ => inverse_package hd (Nat.succ_pos r) G
  refine ⟨fun r => I r r,?_⟩
  intro Ω M V hs m
  refine ⟨(V m).complete (fun r => I r r) ?_⟩
  intro r hr _
  exact hi r M (V (r+1)) hs r hr (Nat.le_succ r)

set_option maxHeartbeats 2200000 in
/-- Simultaneous normalization with actual smooth extensions in both
directions. The input family carries only order-one reconstruction
data, plus smooth witnesses and raw estimates on those exact cells. -/
theorem smooth_package (hd : 2 ≤ d) (ha : 0 < a) (hκ : 0 < κ)
    (hD : 0 < D) (hH : ∀ r, 0 ≤ H r) :
    ∃ G : RegularGeometryConstants, ∀ {Ω : TopologicalSpace.Opens (E d)}
      {k : ℕ} {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω} {b : ℝ}
      {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} (Y : Stages R 1 F a b),
      (∀ j, RefShape (Y.mesh j) κ) →
      (∀ j i, ClosedCellBiLipschitz ((Y.mesh j).T i) D) →
      (∀ j i r, 2 ≤ r → ∀ x ∈ ((Y.mesh j).T i).refCell,
        ‖iteratedFDeriv ℝ r ((Y.mesh j).T i).forward x‖ ≤ H r) →
      (∀ j i, Nonempty (SmoothCellGeometry ((Y.mesh j).T i))) →
      ∃ U : StrongFamily Ω k hd .nonnegative C ell Λ ν, ∃ X : LocalReconstruction R 1 U G a b,
        X.changeMap = Y.changeMap ∧ X.mesh = (fun j => normal (Y.mesh j)) ∧
        (∀ j, (X.mesh j).maxDiameter ≤ 1) ∧
        (∀ j i, Nonempty (SmoothCellGeometry ((X.mesh j).T i))) ∧
        (∀ m : ℕ, Nonempty (NormalizedRegularMaps X.mesh m G)) := by
  have hd' : 0 < d := by omega
  obtain ⟨L,hL,hmetric⟩ := normal_metric hd' hκ hD
  obtain ⟨K,hK,hscale⟩ := reparametrization_bound hd' hκ hD
  let G := smoothConstants ha hL hK hH
  obtain ⟨I,hi⟩ := smooth_inverse_sequence hd' G
  refine ⟨inverseBudget G I,?_⟩
  intro Ω k C ell Λ ν R b F Y hs hbi hraw hsm
  let M := fun j => normal (Y.mesh j)
  let Z (j : ℕ) (i : Fin (M j).n) : SmoothCellGeometry ((M j).T i) :=
    normal_smooth (Y.mesh j) i (Classical.choice (hsm j i))
  have hg : G.metric ≤ G.forward 1 :=
    le_add_of_nonneg_right (mul_nonneg (hH 1) (pow_nonneg hK.le 1))
  let N := first_bounds hd' M G (fun j => hmetric (Y.mesh j) (hs j) (hbi j))
    (fun j i => (Z j i).forward) (fun j i => (Z j i).inverse) hg le_rfl
  have hb : ∀ r : ℕ, 1 ≤ r → ∀ j i x, x ∈ ((M j).T i).refCell →
      ‖iteratedFDeriv ℝ r ((M j).T i).forward x‖ ≤
        G.forward r * diam ((M j).T i).cell ^ r := by
    intro r hr j i x hx
    by_cases e : r = 1
    · subst r
      exact N.forwardBound 1 le_rfl le_rfl j i x hx
    have h := forward_scale (Y.mesh j) i r (hH r) hK (hscale (Y.mesh j) (hs j) (hbi j) i)
      (hraw j i r (by omega)) hx
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le)
      (pow_nonneg diam_nonneg _))
  let V (m : ℕ) : ForwardMaps M m G := {
    first := N
    forwardRegular := fun j i => (Z j i).forwardAtOrder m
    inverseRegular := fun j i => (Z j i).inverseAtOrder m
    forwardBound := fun r hr _ => hb r hr }
  have hAll := hi M V Y.small
  obtain ⟨N₁⟩ := hAll 1
  obtain ⟨U,hu⟩ := Y.normalStrong
  exact ⟨U,Y.normalWith (inverseBudget G I) N₁ le_rfl U hu,
    rfl,rfl,Y.small,fun j i => ⟨Z j i⟩,hAll⟩

end RitzPk.Completion.Public.RegularPhysical
