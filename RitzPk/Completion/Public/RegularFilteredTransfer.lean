import RitzPk.Completion.Public.RegularFilteredProjection
import RitzPk.Completion.Public.RegularMovingStages

/-! A local sufficient target for higher orders. Its inputs concern one
face correction or one mesh, with no infinite history, sources, transport
or instability conclusion among the assumptions. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving
open RitzMain.Analysis.Sobolev Set Metric
open RitzPk.Completion.Geometry PersistentFixed
open PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage (normal RefShape)
open scoped Classical Topology

variable {d m k n : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : ClosedFaces Ω m} {Q : Property d}

/-- A quantified local induction, with the raw shape parameter separate
from the number of degree corrections. -/
structure LocalStep (P : ClosedFaces Ω m) (n : ℕ) (Q : Property d) : Prop where
  restrict : ∀ {κ U V f}, U ⊆ V → Q κ V f → Q κ U f
  inductionData : ∀ κ : ℝ, 0 < κ → ∀ T : RawSubdivision P.realization, RefShape T.mesh κ →
    ∃ B : ℕ → Fin T.mesh.n → (E d → E d) → Prop,
      (∀ r i g, B r i g → Regular P T i g) ∧
      (∀ i, B 0 i (Prism.referenceSecant T.mesh i)) ∧
      FilteredLift.Advances P T n B ∧
      ∀ i g, B P.count i g → Q κ (T.mesh.T i).refCell g

theorem LocalStep.rule (h : LocalStep P n Q) (hd : 0 < d)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1) :
    Rule P Q where
  restrict := h.restrict
  available := by
    intro κ hκ
    obtain ⟨t,ht,make⟩ := FilteredLift.project_filtered_with P hd reg hκ n
    refine ⟨t,hκ.trans_le ht,?_⟩
    intro T hs hh hr
    obtain ⟨B,hreg,base,step,out⟩ := h.inductionData κ hκ T hs
    obtain ⟨Z,hZ⟩ := make T hs _ hh le_rfl hr B hreg base step
    exact ⟨Z,fun i => out i _ (hZ i)⟩

theorem regular_filtered (P : ClosedFaces Ω m) (n : ℕ) : LocalStep P n (basic d) where
  restrict := fun _ _ => trivial
  inductionData := by
    intro κ _ T _
    exact ⟨fun _ => Regular P T,fun _ _ _ h => h,regular_base P T,
      fun _ a i e L hL _ he => FilteredLift.regular_advance P T n a i e L hL he,
      fun _ _ _ => trivial⟩

/-- An actual filtered realization on the full moving family at every
fixed truncation order. No uniform higher derivatives are inferred. -/
theorem filtered_stages (hd : 2 ≤ d) (hm : 1 ≤ m)
    (P : ClosedFaces Ω m) (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧ ∃ C : StructuralConstants d Ω,
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ Y : Stages P.realization m F a b, Extra (basic d) κ Y :=
  stages_of_rule hd hm reg ((regular_filtered P n).rule (by omega) reg) k hk

/-- The normalization test concerns one finite mesh at a time, with
constants chosen before that mesh and a common transport budget. -/
def UniformNormalize (R : FixedRealization Ω) (m : ℕ) (Q : Property d) : Prop :=
  ∀ a κ : ℝ, 0 < a → 0 < κ → ∃ G : RegularGeometryConstants, 12*a ≤ G.transport ∧
    ∀ M : MappedMesh Ω, RefShape M κ → (∀ i, ClosedCellBiLipschitz (M.T i) (bound R)) →
      M.maxDiameter ≤ 1 → (∀ i, RegularCellExtension (M.T i) m) →
      (∀ i, InverseRegularCellExtension (M.T i) m) →
      (∀ i, Q κ (M.T i).refCell (M.T i).forward) →
      Nonempty (NormalizedRegularMaps (fun _ => normal M) m G)

theorem local_of_rule (hd : 2 ≤ d) (hm : 1 ≤ m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (h : Rule P Q) (norm : UniformNormalize P.realization m Q)
    (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) (hell : 0 < ell) :
    ∃ G : RegularGeometryConstants, ∃ a b : ℝ, 0 < b ∧
      StrongTheorem Ω k hd .nonnegative ell (fun _ _ _ F =>
        Nonempty (LocalReconstruction P.realization m F G a b)) := by
  obtain ⟨a,b,κ,ha,hb,hκ,C,run⟩ := stages_of_rule hd hm reg h k hk
  obtain ⟨G,ht,normalize⟩ := norm a κ ha hκ
  refine ⟨G,a,b,hb,C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,Y,hs,hbi,ho⟩ := run ell hell Λ ν hΛ hν
  obtain ⟨U,hu⟩ := Y.normalStrong
  let W := fun j => Classical.choice (normalize (Y.mesh j) (hs j) (hbi j) (Y.small j)
    (Y.regular j) (Y.inverse j) (ho j))
  let N : NormalizedRegularMaps (fun j => normal (Y.mesh j)) m G := {
    forwardRegular j := (W j).forwardRegular 0
    inverseRegular j := (W j).inverseRegular 0
    metric j := (W j).metric 0
    jacobian j := (W j).jacobian 0
    forwardBound r h1 hr j := (W j).forwardBound r h1 hr 0
    inverseBound r h1 hr j := (W j).inverseBound r h1 hr 0 }
  exact ⟨U,⟨Y.normalWith G N ht U hu⟩⟩

end RitzPk.Completion.Public.RegularPhysical.Moving
