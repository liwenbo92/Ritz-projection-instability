import RitzPk.FitV8Row
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

/-- The dependent pair records every chart and its physical domain.
An unused dyadic index carries no mesh. -/
abbrev Plan (d : ℕ) := ℕ → Option (Σ D : TopologicalSpace.Opens (E d), MappedMesh D)

theorem schedule (level : ℕ → ℕ → ℕ)
    (h : ∀ r, ∃ t : ℕ, ∀ j, level r j = siblingLevel (retainedRow (fun _ => 0) r t) j)
    (M : ℕ → ℕ → Σ D : TopologicalSpace.Opens (E (n+1)), MappedMesh D) :
    ∃ T : Plan (n+1), (∀ r j, T (level r j) = some (M r j)) ∧
      (∀ i, T i ≠ none → ∃ r j, level r j = i) := by
  let f := fun p : ℕ × ℕ => level p.1 p.2
  have hi : Function.Injective f := by
    rintro ⟨r,i⟩ ⟨s,j⟩ he
    change level r i = level s j at he
    obtain ⟨t,ht⟩ := h r
    obtain ⟨u,hu⟩ := h s
    rw [ht,hu] at he
    have h1 : (retainedRow (fun _ => 0) r t,i) = (retainedRow (fun _ => 0) s u,j) :=
      siblingLevel_pair_injective he
    have h2 : (r,t) = (s,u) :=
      retainedRow_pair_injective (fun _ => 0) (congrArg Prod.fst h1)
    have hr : r = s := congrArg Prod.fst h2
    have hj : i = j := congrArg Prod.snd h1
    exact Prod.ext hr hj
  let g := fun p : ℕ × ℕ => some (M p.1 p.2)
  refine ⟨Function.extend f g (fun _ => none),fun r j => hi.extend_apply g _ (r,j),?_⟩
  intro i hn
  by_contra h'
  have hx : ¬ ∃ p, f p = i := fun ⟨p,hp⟩ => h' ⟨p.1,p.2,hp⟩
  exact hn (by simp [Function.extend,hx])

def Follows (T : Plan (n+1)) {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F) (v : ℕ → ℕ) (lo up : ℝ) : Prop :=
  StrictMono v ∧ 0 < lo ∧ 0 < up ∧ ∀ j,
    T (v j) = some ⟨(F.stage j).trial.D,X.mesh j⟩ ∧
    lo * dyadic (v j) ≤ (F.stage j).maximum ∧ (F.stage j).maximum ≤ up * dyadic (v j)

theorem increasing {v : ℕ → ℕ} {r : ℕ}
    (h : ∃ t : ℕ, ∀ j, v j = siblingLevel (retainedRow (fun _ => 0) r t) j)
    (m : ℕ) : StrictMono (fun j : ℕ => v (2*j+m)) := by
  obtain ⟨t,ht⟩ := h
  intro i j hij
  dsimp only
  rw [ht,ht,siblingLevel,siblingLevel]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

def Common (Ω : TopologicalSpace.Opens (E (n+1))) (ε : ℝ) (S : Set (E (n+1))) (u : H01 Ω) : Prop :=
  3 ≤ n+1 → ∃ U : CommonInput Ω ε, U.u = u ∧ ‖H01_gradient Ω U.u‖ < ε ∧ tsupport U.value ⊆ S

end RitzPk.FitV9
