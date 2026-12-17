import RitzPk.FitV8Joint
import RitzPk.TraceV9Plan
import RitzPk.PreselectV9Smooth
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

abbrev Entry (d : ℕ) := Σ D : TopologicalSpace.Opens (E d), MappedMesh D

def Good (Ω : TopologicalSpace.Opens (E (n+1))) (q : ℕ) (A : Entry (n+1)) : Prop :=
  A.2.FaceToFace ∧ A.2.CompatibleMaps ∧ A.2.BoundaryFitted ∧ A.2.PolynomialGeometryOn q ∧
  PolynomialHistory.V09.OnBoundary Ω A.2 q

def Full (Ω : TopologicalSpace.Opens (E (n+1))) (q : ℕ) (T : Plan (n+1)) : Prop :=
  ∀ i, ∃ A, T i = some A ∧ Good Ω q A

def Preserved (Ω : TopologicalSpace.Opens (E (n+1))) (q : ℕ) (T U : Plan (n+1)) : Prop :=
  ∀ i A, T i = some A → Good Ω q A → U i = some A

variable {F : StrongFamily B k hd .nonnegative C ell Λ ν} {T U : Plan (n+1)}
    {v : ℕ → ℕ} {l u : ℝ} {D : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}

theorem good (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F) (j : ℕ) :
    Good Ω q ⟨(F.stage j).trial.D,X.mesh j⟩ :=
  ⟨(X.compatible j).1,(X.compatible j).2.1,(X.compatible j).2.2,X.polynomial j,X.boundaryNodes j⟩

theorem Follows.transfer (h : Follows T D v l u) (hp : Preserved Ω q T U) : Follows U D v l u :=
  ⟨h.1,h.2.1,h.2.2.1,fun j => ⟨hp _ _ (h.2.2.2 j).1 (good D j),(h.2.2.2 j).2⟩⟩

/-- Fill omitted levels using an already selected progression. The bounded
gap changes the lower diameter constant by a single fixed dyadic factor. -/
theorem totalize {r m : ℕ}
    (ha : ∃ t : ℕ, ∀ j, v j = siblingLevel (retainedRow (fun _ => 0) r t) j)
    (h : Follows T D (fun j => v (2*j+m)) l u) :
    ∃ U : Plan (n+1), Full Ω q U ∧ Preserved Ω q T U ∧
      ∃ a : ℝ, 0 < a ∧ ∀ i, T i = none → ∃ A, U i = some A ∧
        a * dyadic i ≤ A.2.maxDiameter ∧ A.2.maxDiameter ≤ u * dyadic i := by
  obtain ⟨t,ht⟩ := ha
  let p := 2^(retainedRow (fun _ => 0) r t+1)
  let f := fun i : ℕ => i/(4*p)+1
  let c := p*(2*m+1)+4*p
  have hb (i : ℕ) : i ≤ v (2*f i+m) ∧ v (2*f i+m) ≤ c+i := by
    rw [ht]
    have e : siblingLevel (retainedRow (fun _ => 0) r t) (2*f i+m) = c+4*p*(i/(4*p)) := by
      change p*(2*(2*f i+m)+1) = _
      unfold c f
      ring
    rw [e]
    have hpos : 0 < 4*p := by unfold p; positivity
    have h1 := Nat.mod_lt i hpos
    have h2 := Nat.mod_add_div i (4*p)
    unfold c
    omega
  let M := fun j => (⟨(F.stage j).trial.D,D.mesh j⟩ : Entry (n+1))
  let U : Plan (n+1) := fun i => if hex : ∃ A, T i = some A ∧ Good Ω q A
    then some hex.choose else some (M (f i))
  refine ⟨U,?_,?_,l*dyadic c,mul_pos h.2.1 (dyadic_pos _),?_⟩
  · intro i
    unfold U
    split
    next hex => exact ⟨_,rfl,hex.choose_spec.2⟩
    next => exact ⟨_,rfl,good D _⟩
  · intro i A hi hg
    have hex : ∃ A, T i = some A ∧ Good Ω q A := ⟨A,hi,hg⟩
    unfold U
    rw [dif_pos hex]
    exact hex.choose_spec.1.symm.trans hi
  intro i hi
  refine ⟨M (f i),by simp [U,hi],?_⟩
  have hs : (M (f i)).2.maxDiameter = (F.stage (f i)).maximum := by
    change (D.mesh (f i)).maxDiameter = _
    exact congrArg PhysicalStage.maximum (D.stage_eq (f i)).symm
  rw [hs,mul_assoc,show dyadic c * dyadic i = dyadic (c+i) from (pow_add _ c i).symm]
  have hdia := (h.2.2.2 (f i)).2
  exact ⟨(mul_le_mul_of_nonneg_left (dyadic_le_of_le (hb i).2) h.2.1.le).trans hdia.1,
    hdia.2.trans (mul_le_mul_of_nonneg_left (dyadic_le_of_le (hb i).1) h.2.2.1.le)⟩
end RitzPk.FitV9
