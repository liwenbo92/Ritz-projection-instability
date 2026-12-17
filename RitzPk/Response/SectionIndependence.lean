import RitzPk.Geometry.PhysicalCapTree
import RitzPk.Response.RelativeConvergence

noncomputable section
set_option autoImplicit false
namespace RitzPk
open Filter
open scoped BigOperators Topology

namespace ResponseFrame
variable {H X ι : Type*} [AddCommGroup H] [Module ℝ H]
  [FiniteDimensional ℝ H] [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X] [Fintype ι]
variable (F G : ResponseFrame H X ι)

/-- Both linear maps solve the same strictly convex trace fibre problem.
The loaded form and the entire root trace are the data, not the section. -/
theorem lift_eq_of_same_data (hbare : F.bare = G.bare) (hroot : F.root = G.root)
    (hchild : F.child = G.child) (hweight : F.weight = G.weight)
    (A : RealAction X) (hs : actionSymmetric A) (hp : actionPSD A) :
    F.lift A hp = G.lift A hp := by
  have hload : F.loaded A = G.loaded A := by
    ext u v
    simp only [loaded_apply, hbare, hchild, hweight]
  ext x
  symm
  apply finiteFibreLift_unique (F.loaded A) (F.loaded_symm A hs)
    (actionPositive_psd _ (F.loaded_positive A hp)) F.root F.zeroChild
    F.rootSection (F.loaded_kernel_positive A hp) x
  simpa only [hload,hroot] using G.lift_minimizes A hs hp x

theorem response_eq_of_same_data (hbare : F.bare = G.bare) (hroot : F.root = G.root)
    (hchild : F.child = G.child) (hweight : F.weight = G.weight)
    (A : RealAction X) (hs : actionSymmetric A) (hp : actionPSD A) :
    F.response A hp = G.response A hp := by
  have hload : F.loaded A = G.loaded A := by
    ext u v
    simp only [loaded_apply, hbare, hchild, hweight]
  unfold response
  rw [F.lift_eq_of_same_data G hbare hroot hchild hweight A hs hp,hload]

theorem iterate_eq_of_same_data (hbare : F.bare = G.bare) (hroot : F.root = G.root)
    (hchild : F.child = G.child) (hweight : F.weight = G.weight) (n : ℕ) :
    F.iterate n = G.iterate n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Subtype.ext
    change F.response (F.iterate n).val (F.iterate n).property =
      G.response (G.iterate n).val (G.iterate n).property
    rw [F.response_eq_of_same_data G hbare hroot hchild hweight _ (F.iterate_symm n) _,ih]

theorem stationary_form_eq_of_same_data (hbare : F.bare = G.bare)
    (hroot : F.root = G.root) (hchild : F.child = G.child) (hweight : F.weight = G.weight) :
    F.stationaryResponse.S = G.stationaryResponse.S := by
  have he : F.iterateForms = G.iterateForms := by
    funext n
    exact congrArg Subtype.val (F.iterate_eq_of_same_data G hbare hroot hchild hweight n)
  ext x y
  change F.limitForm x y = G.limitForm x y
  change actionLimitPair F.iterateForms x y = actionLimitPair G.iterateForms x y
  rw [he]

theorem stationary_transfer_eq_of_same_data (hbare : F.bare = G.bare)
    (hroot : F.root = G.root) (hchild : F.child = G.child) (hweight : F.weight = G.weight) :
    F.transfer F.stationaryResponse = G.transfer G.stationaryResponse := by
  have hS := F.stationary_form_eq_of_same_data G hbare hroot hchild hweight
  funext i
  unfold transfer
  rw [F.lift_eq_of_same_data G hbare hroot hchild hweight _ F.stationaryResponse.symm _,hchild]
  simp only [hS]
end ResponseFrame

namespace PhysicalFrameGeometry
open RitzMain.Analysis.Sobolev
variable {d : ℕ} (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ)

/-- The physical quotient child maps and the true energy coincide even if
the seed used a different certified right inverse of the same root map. -/
theorem seed_transfer_eq_mesh (hk : 0 < k)
    (hc : ∀ i : G.Cell, IsCompact (G.cells i)) (gate : G.FullTraceGate g k) :
    let F := G.responseFrame g k hc gate
    let B := G.meshResponseFrame g k hk
    F.transfer F.stationaryResponse = B.transfer B.stationaryResponse := by
  dsimp only
  apply ResponseFrame.stationary_transfer_eq_of_same_data
  · rfl
  · rfl
  · funext i
    ext u
    rfl
  · rfl

/-- Freeze the exact mesh-produced trace gate. Any previously supplied
valid seed on this same literal geometry gives the same expanding pair. -/
theorem mesh_expanding_of_frozenSeed (hk : 0 < k) (P : G.FrozenSeed g k) :
    let F := G.meshResponseFrame g k hk
    Nonempty (ExpandingPair (childSum (F.transfer F.stationaryResponse)
      (fun i => F.weight i * P.β i))) := by
  dsimp only
  have hp := P.expanding
  -- The finite-dimensional instances are proof-valued, so the two instance
  -- choices agree. No change of basis or of physical trace is being made.
  change Nonempty (ExpandingPair (childSum
    ((G.responseFrame g k P.compactCells P.traceGate).transfer
      (G.responseFrame g k P.compactCells P.traceGate).stationaryResponse)
    (fun i => (G.responseFrame g k P.compactCells P.traceGate).weight i * P.β i))) at hp
  rw [G.seed_transfer_eq_mesh g k hk P.compactCells P.traceGate] at hp
  exact hp
end PhysicalFrameGeometry
end RitzPk
