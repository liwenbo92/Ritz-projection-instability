import RitzPk.RawSupply
import RitzPk.Completion.Public.PrescribedCommonInput

/-!
# M04 and I06 from raw polynomial supply

The parameter translation below is a literal reindexing. Its additive
offset precedes the degree, the grading parameters, and any request for
a small common input. Each countable entry keeps its own ambient set.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Inputs
open Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal

variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

theorem translated_linear (n b l : ℕ) :
    linearLevel (n+b) l = fun J => n + linearLevel b l J := by
  funext J
  exact Nat.add_assoc _ _ _

namespace Data
variable (S : Data O)

def entry (hd : 0 < d) : P27FamilyEntry O where
  ambient := S.ambient
  geometryDegree := S.q
  geometryDegree_pos := S.q_pos
  family := S.family hd
  control := S.control hd
  ell := S.ell
  ell_pos := S.ell_pos
  dyadic := S.clock hd
  subpower := S.family_subpower hd

theorem entry_mesh (hd : 0 < d) (m : ℕ) :
    (S.entry hd).family.mesh m = S.mesh ((S.plan hd).shift + m) := rfl

/-- Every sufficiently late original level works. The approximants do
not require any host insertion, or a mesh-refinement relation. -/
theorem original_approximation (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k)
    (u : H01 O) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∃ hm : S.domain m ≤ S.ambient,
      ∃ v : extendedTrial (S.domain m) S.ambient hm ((S.mesh m).pkStage k).V,
        ‖H01_inclusion S.originalInside u - (v : H01 S.ambient)‖ < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (SuppliedOriginalApproximation.allLater_original_approximation hd
      (S.family hd) (S.control hd) k hk u ε hε)
  filter_upwards [eventually_ge_atTop ((S.plan hd).shift + N)] with m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans hm)
  exact ⟨(S.plan hd).inside j,hN j (Nat.le_of_add_le_add_left hm)⟩

end Data

/-- The full public M04 contract on the original indices with the
original constants C j in the specified order range. -/
theorem M04 (hd : 2 ≤ d) (hne : (O : Set (E d)).Nonempty) (S : Data O)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : StructuralConstants d S.ambient, C.support ⊆ (O : Set (E d)) ∧
      ∃ factor : ℝ, 1 ≤ factor ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν,
        ∃ offset slope : ℕ, (S.plan (by omega)).shift ≤ offset ∧ 1 ≤ slope ∧
        ∃ R : ∀ J, OneHostReplacement (S.mesh (linearLevel offset slope J)),
          (∀ J, F.stage J = .mapped (S.domain (linearLevel offset slope J)) (R J).mesh) ∧
          (∀ J, (R J).mesh.PolynomialGeometryOn S.q) ∧
          (∀ j : ℕ, 2 ≤ j → j ≤ S.q → ∀ J i x,
            x ∈ ((R J).mesh.T i).refCell →
              ‖iteratedFDeriv ℝ j ((R J).mesh.T i).forward x‖ ≤
                factor * S.C j * (diam ((R J).mesh.T i).cell)^j) ∧
          (∀ u : H01 O, Tendsto (fun J => ‖H01_gradient S.ambient
            (H01_inclusion S.originalInside u -
              (F.stage J).ambientOperator S.ambient (F.inner J) hd
                (H01_inclusion S.originalInside u))‖) atTop (𝓝 0)) := by
  have hd' : 0 < d := by omega
  obtain ⟨C,hC,a,ha,h⟩ := Completion.Public.M04 hd k S.q hk S.q_pos O hne
    (S.family hd') (S.control hd') S.ell S.ell_pos (S.clock hd') (S.family_subpower hd')
  refine ⟨C,hC,a,ha,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,b,l,hl,R,hF,hP,hj,hg⟩ := h Λ ν hΛ hν
  refine ⟨F,(S.plan hd').shift+b,l,Nat.le_add_right _ _,hl,?_⟩
  rw [translated_linear]
  refine ⟨R,hF,hP,?_,hg⟩
  intro j hj2 hjq J i x hx
  rw [← S.forward_eq hd' hj2 hjq]
  exact hj j hj2 hjq J i x hx

/-- The catalogue is prescribed before the common input. Normalization
of each raw entry is independent even of the energy request. -/
theorem I06 (hd : 3 ≤ d) (hne : (O : Set (E d)).Nonempty)
    (collection : ℕ → Data O) (ε : ℝ) (hε : 0 < ε) :
    PrescribedP27CommonInput (fun a => (collection a).entry (by omega)) (by omega) ε :=
  Completion.Public.I06 hd hne (fun a => (collection a).entry (by omega)) ε hε

/-- Extract the original, unshifted supply labels and the exact
supplied jet coefficients from the I06 extras. -/
theorem I06_original_levels {hd : 2 ≤ d} {S : Data O} {ε : ℝ} {U : CommonInput O ε}
    {G : P27CompletionConstants} {k : ℕ} {C : StructuralConstants d S.ambient}
    {Λ ν : ℝ} {F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν}
    (X : PrescribedEntryExtras (S.entry (by omega)) U G k hd C Λ ν F) :
    ∃ R : ∀ J, OneHostReplacement
        (S.mesh (linearLevel ((S.plan (by omega)).shift + X.offset) X.slope J)),
      (∀ J, F.stage J = .mapped
        (S.domain (linearLevel ((S.plan (by omega)).shift + X.offset) X.slope J))
        (R J).mesh) ∧
      (∀ J, (R J).mesh.PolynomialGeometryOn S.q) ∧
      (∀ J, (R J).mesh.MetricBounds G.normalized) ∧
      (∀ J i x, x ∈ ((R J).mesh.T i).refCell →
        ‖iteratedFDeriv ℝ 2 ((R J).mesh.T i).forward x‖ ≤
          G.derivativeFactor * effective S.q S.C 2 * diam ((R J).mesh.T i).cell ^ 2) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ S.q → ∀ J i x, x ∈ ((R J).mesh.T i).refCell →
        ‖iteratedFDeriv ℝ j ((R J).mesh.T i).forward x‖ ≤
          G.derivativeFactor * S.C j * diam ((R J).mesh.T i).cell ^ j) := by
  rw [translated_linear]
  refine ⟨X.replace,X.stage_eq,X.polynomial_geometry,X.normalized,X.secondDerivative,?_⟩
  intro j hj hjq J i x hx
  rw [← S.forward_eq (by omega) hj hjq]
  exact X.higherForward j hj hjq J i x hx

end RitzPk.RawSupply
