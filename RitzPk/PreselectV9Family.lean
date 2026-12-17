import RitzPk.PreselectV9Motion
import RitzPk.RadialHostV5Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.V09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry Set MeasureTheory Filter Metric
open NodalImage RawSupply
open scoped Classical ENNReal Distributions Topology NNReal
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {P : BoundaryPresentation Ω q} {J : P.MixedJoins q}
  {ω : ℝ → ℝ}

namespace Row
open SuppliedLocalized
variable (X : Row Ω B q)
  {C : StructuralConstants (n+1) B} {Λ ν : ℝ}

structure Result (hΩ : Ω ≤ B) (A : RegularGeometryConstants)
    (F : StrongFamily B k hd .nonnegative C 1 Λ ν) where
  offset : ℕ
  slope : ℕ
  step : 1 ≤ slope
  replace : ∀ i, OneHostReplacement (X.Y (linearLevel offset slope i)).mesh
  physical : ∀ i, F.stage i = .mapped (X.Y (linearLevel offset slope i)).domain (replace i).mesh
  full : ∀ i p, ((X.Y (linearLevel offset slope i)).mesh.pkStage p).V ≤ ((replace i).mesh.pkStage p).V
  separated : SeparatedHosts Ω C.support (fun i =>
    ((X.Y (linearLevel offset slope i)).mesh.T (replace i).host).cell)
  support : ∀ i, tsupport (F.source i : E (n+1) → ℝ) ⊆
    interior ((X.Y (linearLevel offset slope i)).mesh.T (replace i).host).cell
  polynomial : ∀ i, (replace i).mesh.PolynomialGeometryOn q
  boundary : ∀ i, OnBoundary Ω (replace i).mesh q
  motion : ∀ i, X.MotionAt (linearLevel offset slope i) (replace i).mesh.maxDiameter
  regular : ∀ i, ∃ L : ℝ, ∃ c : ℕ → ℝ, ∃ H : Jets (replace i).mesh q L c,
    let M := H.mesh (by omega)
    (∀ p, M.pkStage p = (replace i).mesh.pkStage p) ∧
    M.PolynomialGeometry q ∧ M.FaceToFace ∧ M.CompatibleMaps ∧ M.BoundaryFitted ∧
    Nonempty (NormalizedRegularMaps (fun _ => M) (q+1) A) ∧
    (∀ j x, iteratedFDeriv ℝ (q+1) (M.T j).forward x = 0) ∧
    ∀ j, physicalInradius (M.T j).cell ≤ diam (M.T j).cell / 2
  energy : X.Energy hΩ (linearLevel offset slope) k hd replace

set_option maxHeartbeats 3400000 in
theorem complete (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hne : (Ω : Set (E (n+1))).Nonempty) :
    ∃ (hΩ : Ω ≤ B) (K : Set (E (n+1))), IsCompact K ∧ K ⊆ (Ω : Set (E (n+1))) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ C : StructuralConstants (n+1) B, C.support = K ∧
        ∃ A : RegularGeometryConstants, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily B k hd .nonnegative C 1 Λ ν, Nonempty (X.Result hΩ A F) := by
  let S := X.data hq hb
  have hd' : 0 < n+1 := by omega
  obtain ⟨H,h⟩ := supplied_separated hd hne S
  refine ⟨S.originalInside,H.compact,H.compactness,H.insideOriginal,?_⟩
  intro k hk
  obtain ⟨C,hC,G,A,go⟩ := h k hk
  let L := S.completedBudget hd' G (Nat.succ_pos q)
  refine ⟨C,hC,L.constants,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨Y,⟨⟨sep⟩,hs⟩,he⟩ := go Λ ν hΛ hν
  let t := (S.plan hd').shift
  let z := linearLevel (t+Y.offset) Y.slope
  have ez : z = fun i => t + linearLevel Y.offset Y.slope i := translated_linear _ _ _
  -- Use the translated form before constructing any dependent cell indices.
  let R : ∀ i, OneHostReplacement (X.Y (t+linearLevel Y.offset Y.slope i)).mesh :=
    fun i => (Y.insert i).replacement
  have hi (i : ℕ) : (S.mesh (t+linearLevel Y.offset Y.slope i) |>.T (R i).host).cell ⊆
      ((X.Y (t+linearLevel Y.offset Y.slope i)).domain : Set (E (n+1))) := by
    have hdom := Y.family.supportInside i
    rw [Y.stage,hC] at hdom
    exact (Y.hostInside i).trans hdom
  have hsep : SeparatedHosts Ω C.support (fun i =>
      ((X.Y (t+linearLevel Y.offset Y.slope i)).mesh.T (R i).host).cell) := hC.symm ▸ sep
  let b := Y.slope
  have haux (u : ℕ → ℕ) (hu : u = fun i => t + linearLevel Y.offset Y.slope i) :
      ∃ R' : ∀ i, OneHostReplacement (X.Y (u i)).mesh,
        (∀ i, Y.family.stage i = .mapped (X.Y (u i)).domain (R' i).mesh) ∧
        Nonempty (SeparatedHosts Ω C.support (fun i => ((X.Y (u i)).mesh.T (R' i).host).cell)) ∧
        (∀ i, tsupport (Y.family.source i : E (n+1) → ℝ) ⊆ interior ((X.Y (u i)).mesh.T (R' i).host).cell) ∧
        (∀ i, OnBoundary Ω (R' i).mesh q) ∧
        ∀ i, Jets (R' i).mesh q G.normalized (S.coefficients G) := by
    subst u
    exact ⟨R,Y.stage,⟨hsep⟩,hs,fun i => preserve_nodes (R i) hq
      (X.Y _).boundary_nodes (hi i),Y.jets⟩
  obtain ⟨U,hU,⟨hsep'⟩,hss,hn,hj⟩ := haux z ez
  refine ⟨Y.family,⟨⟨t+Y.offset,b,Y.slope_pos,U,hU,fun i => (U i).fullSpace_le,hsep',hss,
    fun i => (hj i).polynomial,hn,fun i => X.motion _ (U i),?_,
    X.energy hq S.originalInside hb z (linearLevel_tendsto _ _ Y.slope_pos) U hU he⟩⟩⟩
  intro i
  obtain ⟨hf,hc,hb'⟩ := (hj i).conformity hd' (U i).faceToFace (U i).compatible (U i).boundary
  exact ⟨_,_,hj i,(hj i).trial hd',(hj i).chart_poly hd',hf,hc,hb',⟨L.normalized (hj i)⟩,
    (hj i).above_degree hd' _ (by omega),fun j =>
      physicalInradius_le_half_diam (((U i).mesh.interiorsNonempty j).mono interior_subset)
        ((U i).mesh.T j).compactCell.isBounded⟩

end Row
end RitzPk.Completion.Public.PolynomialHistory.V09
