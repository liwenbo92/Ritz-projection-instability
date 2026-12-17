import RitzPk.Completion.Geometry.PersistentFixedRecursion

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric
open PersistentReference PersistentFixed
open scoped Classical Topology ENNReal Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R}

/-- The concrete insertion is consumed literally. The previous lineage
is refined once, and the replacement creates new birth data only for
the newly inserted cells. All older creation bounds are retained. -/
def advanceWithInsertion (hd : 2≤d) {B : SiblingBank I k} {A : BirthBudget I B}
    {J level : ℕ} (X : ConstructionState I B A J level)
    (n : ℕ) (hn : J≤n) (gap : ℕ) (hgap : 0<gap)
    (P : HostInsertion (X.state.fine gap).realization (X.state.host gap hgap) k
      (dyadic (level+gap)) n B.a B.rho B.energy B.normBase
      B.signal B.gamma B.reaction B.kappaRef) : Transition X n gap := by
  let S := X.state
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
  exact {
    target:={
      toConstructionState:={state:=N,lineage:=Lnext,invariant:=hnew}
      certificate:=C,positive:=P.positive,energySquared:=P.energySquared }
    refinement:=fun l=>S.stepSubdivision (by omega : 0<d) gap hgap P.filling P.boundary l }

section Projections
variable (hd : 2≤d) {B : SiblingBank I k} {A : BirthBudget I B}
  {J level : ℕ} (X : ConstructionState I B A J level)
  (n : ℕ) (hn : J≤n) (gap : ℕ) (hgap : 0<gap)
  (P : HostInsertion (X.state.fine gap).realization (X.state.host gap hgap) k
    (dyadic (level+gap)) n B.a B.rho B.energy B.normBase
    B.signal B.gamma B.reaction B.kappaRef)

@[simp] theorem advanceWithInsertion_state :
    (advanceWithInsertion hd X n hn gap hgap P).target.state=
      X.state.step (by omega : 0<d) gap hgap P.filling P.boundary := rfl

@[simp] theorem advanceWithInsertion_input :
    (advanceWithInsertion hd X n hn gap hgap P).target.certificate.input=
      P.certificate.input := rfl

/-- Equality is in the ambient H01 space; membership proofs on the
literal new full FE space are retained rather than projected away. -/
@[simp] theorem advanceWithInsertion_dual :
    ((advanceWithInsertion hd X n hn gap hgap P).target.certificate.dual.val:H01 D)=
      (P.certificate.dual.val:H01 D) := rfl

end Projections

/-- Arithmetic reindexing of the level changes no source. -/
@[simp] theorem relevel_input {B : SiblingBank I k} {A : BirthBudget I B}
    {n level next : ℕ} (X : CertifiedState I B A n level) (he : level=next) :
    (X.relevel he).certificate.input=X.certificate.input := by
  subst next
  rfl

/-- Arithmetic reindexing also retains the entire ambient dual. -/
@[simp] theorem relevel_dual {B : SiblingBank I k} {A : BirthBudget I B}
    {n level next : ℕ} (X : CertifiedState I B A n level) (he : level=next) :
    ((X.relevel he).certificate.dual.val:H01 D)=(X.certificate.dual.val:H01 D) := by
  subst next
  rfl

end RitzPk.Completion.Geometry.PersistentFrozen
