import RitzPk.Completion.Geometry.PersistentFrozenLocalization
import RitzPk.Completion.Inputs.OpenHostSeriesBase

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open PersistentReference
open scoped Classical Topology Distributions

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R}

/-- All primitive fields of the analytic open-host series are produced
from actual frozen packets and the initial compact reservoir. -/
def openHostSources (hd : 2≤d) (degree : ℕ→ℕ)
    (seed : ∀j,EnclosedSeed d (degree j)) (bank : ∀j,PacketBank I (seed j))
    (level depth : ℕ→ℕ) (hlevel : ∀j,0<level j) (hinj : Function.Injective level) :
    Inputs.OpenHostSources D where
  host j:=(bank j).localHost (level j) (hlevel j)
  inside j:=(bank j).inside (level j) (hlevel j)
  disjoint:=by
    intro i j hij
    exact (bank i).localHost_disjoint (by omega : 0<d) (bank j) (hlevel i) (hlevel j)
      (fun h=>hij (hinj h))
  profile j:=(bank j).localInput (level j) (hlevel j) (depth j)
  range j x:=(bank j).localInput_range hd (level j) (hlevel j) (depth j) x
  peak j:=(bank j).localInput_peak hd (level j) (hlevel j) (depth j)
  locality:=D
  localityBounded:=R.mesh.bounded
  localityInside:=le_rfl
  common:=I.support
  commonCompact:=I.support_compact
  commonInside:=I.support_inside
  commonLocal:=I.support_inside
  hostCommon j:=by
    rw [(bank j).localHost_eq_anchor]
    exact anchorOpen_subset_support (level j) (hlevel j)
  accumulation:=accumulation I
  accumulationInside:=accumulation_inside
  atAccumulation j:=(bank j).localInput_at_accumulation (by omega : 0<d)
    (level j) (hlevel j) (depth j)
  locallyFiniteOff:=by
    intro x hx
    obtain ⟨U,hU,hxU,hfinite⟩ := anchors_locallyFiniteOff level hlevel hinj x hx
    refine ⟨U,hU,hxU,hfinite.subset ?_⟩
    rintro j ⟨y,hy,hprofile⟩
    refine ⟨y,hy,?_⟩
    have hmem:=((bank j).localInput (level j) (hlevel j) (depth j)).tsupport_subset
      (subset_tsupport _ hprofile)
    rw [(bank j).localHost_eq_anchor] at hmem
    exact hmem

@[simp] theorem openHostSources_source (hd : 2≤d) (degree : ℕ→ℕ)
    (seed : ∀j,EnclosedSeed d (degree j)) (bank : ∀j,PacketBank I (seed j))
    (level depth : ℕ→ℕ) (hlevel : ∀j,0<level j) (hinj : Function.Injective level) (j : ℕ) :
    (openHostSources hd degree seed bank level depth hlevel hinj).source j=
      (bank j).input (level j) (hlevel j) (depth j) := rfl

/-- The analytic constructor uses precisely the local inclusion carried
by the bank; this is the same entire dual later inserted in a row mesh. -/
@[simp] theorem openHostSources_dual (hd : 2≤d) (degree : ℕ→ℕ)
    (seed : ∀j,EnclosedSeed d (degree j)) (bank : ∀j,PacketBank I (seed j))
    (level depth : ℕ→ℕ) (hlevel : ∀j,0<level j) (hinj : Function.Injective level) (j : ℕ) :
    H01_inclusion ((openHostSources hd degree seed bank level depth hlevel hinj).inside j)
      ((bank j).localDual (level j) (hlevel j) (depth j))=
      (bank j).dual (level j) (hlevel j) (depth j) := rfl

end RitzPk.Completion.Geometry.PersistentFrozen
