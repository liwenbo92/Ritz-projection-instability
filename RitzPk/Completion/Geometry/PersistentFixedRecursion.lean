import RitzPk.Completion.Geometry.PersistentSiblingBank
import RitzPk.Completion.Geometry.PersistentReferenceBirthInvariant

/-!
# The actual infinite persistent fixed-map construction

The enclosed-seed bank supplies each filling on the actual current mesh.
The recursion retains the reservoir state, every cell's actual birth
history and its proved bounds, a fresh positive whole-dual certificate,
and the full subdivision from the preceding mesh. Source depth is the
literal stage index. Strictly increasing chosen levels affect only the
global dyadic subdivision gap. No history, approximation, or successful
instability conclusion is supplied as an original premise.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric
open PersistentReference
open scoped Classical Topology ENNReal Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R}

/-- Fixed creation budgets are chosen before all levels and grading.
Initial cells and later inserted cells use the same bounds. -/
structure BirthBudget (I : Grid.InitialReservoir R) (B : SiblingBank I k) where
  (a b kappa : ℝ)
  a_pos : 0<a
  b_pos : 0<b
  kappa_pos : 0<kappa
  a_le_bank : a≤B.a
  initial_diameter : diam (affineBasisHull I.basis)≤b
  bank_shape : B.kappaRef≤kappa
  initial : MeshBirthInvariant (initialLineage I.subdivision.realization I.order)
    0 a b B.rho kappa

theorem birthBudget_exists (hd : 0<d) (I : Grid.InitialReservoir R)
    (B : SiblingBank I k) : Nonempty (BirthBudget I B) := by
  obtain ⟨a,b,κ,ha,hb,hκ,hinit⟩ := exists_initial_birth_invariant hd
    I.subdivision.realization I.order
  have hdiam : diam (affineBasisHull I.basis)≤b := by
    simpa only [initialLineage, CellLineage.root, dyadic, pow_zero, mul_one,
      Grid.InitialReservoir.basis] using! (hinit B.rho I.cell).maximum
  exact ⟨{
    a:=min a B.a, b:=b, kappa:=max κ B.kappaRef
    a_pos:=lt_min ha B.a_pos, b_pos:=hb,
    kappa_pos:=hκ.trans_le (le_max_left _ _)
    a_le_bank:=min_le_right _ _, initial_diameter:=hdiam,
    bank_shape:=le_max_right _ _
    initial:=(hinit B.rho).weaken (min_le_left _ _) le_rfl (le_max_left _ _) B.rho_pos.le }⟩

structure ConstructionState (I : Grid.InitialReservoir R) (B : SiblingBank I k)
    (A : BirthBudget I B) (J level : ℕ) where
  state : ReservoirState I level
  lineage : MeshLineage state.subdivision.realization state.order level
  invariant : MeshBirthInvariant lineage J A.a A.b B.rho A.kappa

namespace ConstructionState
variable {B : SiblingBank I k} {A : BirthBudget I B}

def initial : ConstructionState I B A 0 0 where
  state := ReservoirState.start I
  lineage := initialLineage I.subdivision.realization I.order
  invariant := A.initial

end ConstructionState

/-- Every certificate belongs to the literal completed mesh of this
state. Its compact support is the same fixed initial reservoir. -/
structure CertifiedState (I : Grid.InitialReservoir R) (B : SiblingBank I k)
    (A : BirthBudget I B) (J level : ℕ) extends ConstructionState I B A J level where
  certificate : SignedStageCertificate ((state.subdivision.mesh).pkStage k)
    I.support (B.signal*B.gamma^J) B.reaction
  positive : ∀x,0≤certificate.input x
  energySquared : ‖H01_gradient D (H01_test D certificate.input)‖^2≤
    (dyadic level)^(d-2)*(B.energy*B.normBase^J)^2

namespace CertifiedState
variable {B : SiblingBank I k} {A : BirthBudget I B} {J level next : ℕ}

/-- Transport only the arithmetic level index; the mesh and every
physical input and dual are unchanged. -/
def relevel (X : CertifiedState I B A J level) (he : level=next) :
    CertifiedState I B A J next := by
  subst next
  exact X

@[simp] theorem relevel_mesh (X : CertifiedState I B A J level) (he : level=next) :
    (X.relevel he).state.subdivision.mesh = X.state.subdivision.mesh := by
  subst next
  rfl

@[simp] theorem relevel_subdivision (X : CertifiedState I B A J level) (he : level=next) :
    (X.relevel he).state.subdivision = X.state.subdivision := by
  subst next
  rfl

end CertifiedState

structure Transition {B : SiblingBank I k} {A : BirthBudget I B}
    {J level : ℕ} (X : ConstructionState I B A J level) (n gap : ℕ) where
  target : CertifiedState I B A n (level+gap)
  refinement : ∀l,MappedSubdivision (fun _=>l) X.state.subdivision.mesh.T
    (fun _=>l) target.state.subdivision.mesh.T

/-- One actual fresh filling, its literal new mesh, and its new birth
data. The old creation estimates are retained without an extra factor. -/
def advance (hd : 2≤d) {B : SiblingBank I k} {A : BirthBudget I B}
    {J level : ℕ} (X : ConstructionState I B A J level)
    (n : ℕ) (hn : J≤n) (gap : ℕ) (hgap : 0<gap) : Transition X n gap := by
  let S := X.state
  let P := Classical.choice (B.insert level S gap hgap n)
  let N := S.step (by omega : 0<d) gap hgap P.filling P.boundary
  let Lfine := Grid.lineageRefine S.subdivision.realization S.order X.lineage gap
  let Lnext := replacementLineage (S.fine gap).realization (S.fineOrder gap)
    Lfine n (S.host gap hgap) P.filling P.boundary
  have hold : MeshBirthInvariant Lfine n A.a A.b B.rho A.kappa :=
    (X.invariant.monoStage hn).grid gap
  have hmin : A.a*dyadic (level+gap)*B.rho^n≤P.filling.minDiameter :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right A.a_le_bank (dyadic_pos _).le)
      (pow_nonneg B.rho_pos.le n)).trans P.minimumReference
  have hmax : diam ((S.fine gap).mesh.T (S.host gap hgap)).refCell≤
      A.b*dyadic (level+gap) := by
    rw [host_referenceDiameter]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left A.initial_diameter (dyadic_pos (level+gap)).le
  have hshape : P.filling.ShapeBound A.kappa :=
    fun s=>⟨(P.shapeReference s).1,(P.shapeReference s).2.trans A.bank_shape⟩
  have hnew : MeshBirthInvariant Lnext n A.a A.b B.rho A.kappa :=
    replacement_birthInvariant (S.fine gap).realization (S.fineOrder gap)
      Lfine n (S.host gap hgap) P.filling P.boundary hold hmin hmax hshape
  let C : SignedStageCertificate (N.subdivision.mesh.pkStage k)
      I.support (B.signal*B.gamma^n) B.reaction := {
    input:=P.certificate.input
    support:=fun x hx=>S.host_inside_support gap hgap (P.certificate.support hx)
    unit:=P.certificate.unit
    dual:=P.certificate.dual
    signal_bound:=P.certificate.signal_bound
    allProbe:=P.certificate.allProbe }
  refine {
    target:={
      toConstructionState:={state:=N,lineage:=Lnext,invariant:=hnew}
      certificate:=C,positive:=P.positive,energySquared:=P.energySquared }
    refinement:=fun l=>S.stepSubdivision (by omega : 0<d) gap hgap P.filling P.boundary l }

section Sequence
variable (hd : 2≤d) (B : SiblingBank I k) (A : BirthBudget I B)
  (level : ℕ→ℕ) (hmono : StrictMono level) (hstart : 1≤level 0)

def first : CertifiedState I B A 0 (level 0) :=
  (advance hd (ConstructionState.initial (I:=I) (B:=B) (A:=A))
    0 le_rfl (level 0) (by omega)).target.relevel (Nat.zero_add _)

/-- The next state is chosen together with its actual full subdivision
from this preceding state. Independent per-index meshes are not used. -/
def successor (J : ℕ) (X : CertifiedState I B A J (level J)) :
    Σ Y : CertifiedState I B A (J+1) (level (J+1)),
      ∀l,MappedSubdivision (fun _=>l) X.state.subdivision.mesh.T
        (fun _=>l) Y.state.subdivision.mesh.T := by
  let gap := level (J+1)-level J
  have hlt : level J<level (J+1) := hmono (Nat.lt_succ_self J)
  have hgap : 0<gap := Nat.sub_pos_of_lt hlt
  let T := advance hd X.toConstructionState (J+1) (Nat.le_succ J) gap hgap
  have he : level J+gap=level (J+1) := by dsimp only [gap]; omega
  refine ⟨T.target.relevel he,?_⟩
  intro l
  rw [CertifiedState.relevel_mesh]
  exact T.refinement l

/-- The recursion is on dependent state data, with each literal next
mesh returned by the preceding operation. -/
def stages : ∀J,CertifiedState I B A J (level J) :=
  Nat.rec (first hd B A level hstart)
    (fun J X=>(successor hd B A level hmono J X).1)

@[simp] theorem stages_zero : stages hd B A level hmono hstart 0=first hd B A level hstart := rfl

@[simp] theorem stages_succ (J : ℕ) :
    stages hd B A level hmono hstart (J+1)=
      (successor hd B A level hmono J (stages hd B A level hmono hstart J)).1 := rfl

def stagesSubdivision (J l : ℕ) :
    MappedSubdivision (fun _=>l) (stages hd B A level hmono hstart J).state.subdivision.mesh.T
      (fun _=>l) (stages hd B A level hmono hstart (J+1)).state.subdivision.mesh.T :=
  (successor hd B A level hmono J (stages hd B A level hmono hstart J)).2 l

end Sequence
end RitzPk.Completion.Geometry.PersistentFixed
