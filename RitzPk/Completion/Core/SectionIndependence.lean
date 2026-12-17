import RitzPk.Completion.Core.Seed
import RitzPk.Response.SectionIndependence

/-! The stationary physical response does not depend on the selected
zero-child section.  The energy, root, complete child maps and weights
must agree literally; equal dimensions alone would not suffice. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open scoped BigOperators

section SamePhysics
variable {H X I : Type*} [AddCommGroup H] [Module ℝ H]
  [FiniteDimensional ℝ H] [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X] [Fintype I]

structure SamePhysics (F G : ResponseFrame H X I) : Prop where
  bare : F.bare = G.bare
  root : F.root = G.root
  child : F.child = G.child
  weight : F.weight = G.weight

namespace SamePhysics
variable {F G : ResponseFrame H X I} (h : SamePhysics F G)

include h in
theorem loaded (A : RealAction X) : F.loaded A = G.loaded A := by
  simp only [ResponseFrame.loaded, ResponseFrame.childAction, h.bare, h.child, h.weight]

include h in
theorem lift (A : RealAction X) (hAs : actionSymmetric A) (hA : actionPSD A) :
    F.lift A hA = G.lift A hA := by
  ext x
  apply finiteFibreLift_unique (G.loaded A) (G.loaded_symm A hAs)
    (actionPositive_psd _ (G.loaded_positive A hA)) G.root G.zeroChild
    G.rootSection (G.loaded_kernel_positive A hA)
  have hv := F.lift_minimizes A hAs hA x
  simpa only [h.loaded A, h.root] using hv

include h in
theorem response (A : RealAction X) (hAs : actionSymmetric A) (hA : actionPSD A) :
    F.response A hA = G.response A hA := by
  unfold ResponseFrame.response
  rw [h.loaded A, h.lift A hAs hA]

include h in
theorem iterate (n : ℕ) : F.iterate n = G.iterate n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Subtype.ext
    change F.response (F.iterate n).val (F.iterate n).property =
      G.response (G.iterate n).val (G.iterate n).property
    rw [h.response _ (F.iterate_symm n) _, ih]

include h in
theorem iterateForms : F.iterateForms = G.iterateForms := by
  funext n
  exact congrArg Subtype.val (h.iterate n)

include h in
theorem limitForm : F.limitForm = G.limitForm := by
  unfold ResponseFrame.limitForm
  congr 1
  exact h.iterateForms

include h in
theorem stationaryForm : F.stationaryResponse.S = G.stationaryResponse.S :=
  h.limitForm

include h in
theorem stationaryTransfer : F.transfer F.stationaryResponse =
    G.transfer G.stationaryResponse := by
  exact F.stationary_transfer_eq_of_same_data G h.bare h.root h.child h.weight

include h in
theorem stationaryWeightedSum (β : I → ℝ) :
    childSum (F.transfer F.stationaryResponse) (fun i => F.weight i * β i) =
    childSum (G.transfer G.stationaryResponse) (fun i => G.weight i * β i) := by
  rw [h.stationaryTransfer, h.weight]

end SamePhysics
end SamePhysics

namespace EnclosedSeed
variable {d k : ℕ} (S : EnclosedSeed d k) (hk : 0 < k)

def canonicalFrame := S.geometry.meshResponseFrame S.traceGeometry k hk

theorem samePhysics : SamePhysics
    (S.geometry.responseFrame S.traceGeometry k S.frozen.compactCells S.frozen.traceGate)
    (S.canonicalFrame hk) := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  funext i
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The expansion is on the same complete physical trace space.  Only
the harmless choice of linear section changes in the canonical code. -/
theorem canonicalExpanding : Nonempty (ExpandingPair
    (childSum ((S.canonicalFrame hk).transfer (S.canonicalFrame hk).stationaryResponse)
      (fun i => (S.canonicalFrame hk).weight i * S.frozen.β i))) := by
  rw [← (S.samePhysics hk).stationaryWeightedSum S.frozen.β]
  exact S.frozen.expanding

end EnclosedSeed
end RitzPk.Completion
