import RitzPk.Completion.Public.RegularFilteredRule

/-! Single-cell tests for a smooth extension with a varying filter degree. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev Set Metric
open RitzPk.Completion.Geometry PersistentFixed
open PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage
open scoped Classical BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (P : ClosedFaces Ω 1)

theorem smooth_old (hg : P.GlobalSmooth) (r : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ a,
      AtOrder r (P.realization.mesh.referenceFace (P.cell a) (P.face a)) H (P.extension a).map := by
  let U (a : Fin P.count) := P.realization.mesh.referenceFace (P.cell a) (P.face a)
  have reg (a : Fin P.count) (x : E d) (_ : x ∈ U a) : ContDiffAt ℝ r (P.extension a).map x :=
    ((hg a).of_le (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤))).contDiffAt
  have hc (a : Fin P.count) : IsCompact (U a) :=
    ((P.face a).finite_toSet.image (P.realization.mesh.vertices (P.cell a))).isCompact_convexHull ℝ
  choose C hC h using fun a => JetEstimate.compact_bound (hc a) _ (reg a)
  have hsum : 0 ≤ ∑ a, C a := Finset.sum_nonneg (fun a _ => hC a)
  refine ⟨1+∑ a, C a,add_pos_of_pos_of_nonneg zero_lt_one hsum,?_⟩
  intro a
  exact ⟨reg a,fun x hx => (h a r le_rfl x hx).trans
    ((Finset.single_le_sum (fun b _ => hC b) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one))⟩

def SmoothStep (κ : ℝ) (n r : ℕ) (B D C : ℝ)
    (s : Set ℝ) (j : ℕ) : Prop :=
  ∀ (T : RawSubdivision P.realization), RefShape T.mesh κ →
    ∀ (a : Fin P.count) (i : Fin T.mesh.n)
      (e : Fin T.mesh.n → E d → E d) (u v : E d → E d),
    (BoundaryProjection.marked T.mesh (wall P a) i).Nonempty →
    diam (T.mesh.T i).refCell ∈ s →
    AtOrder r (T.mesh.T i).refCell B u → AtOrder j (T.mesh.T i).refCell D u →
    Regular P T i u → Regular P T i v →
    (∀ x ∈ (T.mesh.T i).refCell, u x = (T.mesh.T i).forward x + e i x) →
    (∀ x ∈ (T.mesh.T i).refCell, v x = (T.mesh.T i).forward x +
      clearFace T.mesh (wall P a) e n i x) →
    AtOrder r (T.mesh.T i).refCell C v

end RitzPk.Completion.Public.FilteredLift
