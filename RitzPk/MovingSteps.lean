import RitzPk.MovingSetup

/-!
# Refinement with a moving affine host and retained physical copies

The base grid keeps its original charts. Only the current reconstructed
mesh supplies the physical host. The next grid receives its triangulation
in the old reference coordinates, and the placed tests stay physical.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving.Direct
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference RitzPk.Completion.Geometry.PersistentFrozen
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d n k m j p : ℕ}
  {Ω : TopologicalSpace.Opens (E (n+1))} {P : ClosedFaces Ω m}
  {U : Grid.InitialReservoir P.realization} {W : SiblingBank U k}
  {G : BirthBudget U W} {D : Bounds G} {K : Buffer U} {Q : MappedCell (n+1) → Prop}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {I : S.CanonicalInputs hk}
  {A : Supply W I}

structure Step (T : Start P D K Q) (A : Supply W I) (j p : ℕ) where
  X : State G j p
  Y : Pair T.hd X.state.subdivision m
  rate : Rate P.realization Y.move (multiplier P T.cost) Y.V.mesh.maxDiameter
  quality : ∀ i, Q (Y.V.mesh.T i)
  copy : Copy I j Y.V.mesh
  lo : dyadic p * A.lower ≤ copy.radius
  hi : copy.radius ≤ dyadic p * A.upper
  pos : 0 < p
  inside : copy.body ⊆ cthickening K.width U.support
  image : copy.body ⊆ Y.move.home T.hd '' (anchorCell U p pos).cell
  move : ∀ x : E (n+1), dist (Y.move.home T.hd x) x ≤ movingTolerance U * dyadic p

abbrev Advance (T : Start P D K Q) (A : Supply W I) (X : State G j p) (r q : ℕ) :=
  Σ Y : Step T A r q,
    ChartRestrictions X.state.subdivision.mesh Y.X.state.subdivision.mesh id

namespace Start
variable (T : Start P D K Q) (A : Supply W I)

set_option maxHeartbeats 4200000 in
theorem grow (X : State G j p) (r : ℕ) (hn : j ≤ r)
    (g : ℕ) (hg : 0 < g) (hr : T.start ≤ p+g) :
    Nonempty (Advance T A X r (p+g)) := by
  let S₀ := X.fine g
  let t := X.state.host g hg
  have hd : 0 < n+1 := by omega
  obtain ⟨hs,hu⟩ := D.fine_size hd X g
  have hh := (FixedChart.diameters_pos hd S₀.mesh).2
  have hsmall := (T.ready (p+g) hr _ hh hu).1
  obtain ⟨Z,hZ⟩ := T.rule.make (p+g) S₀ hs hu (Moving.Smooth.boundary_size D X g) hh hsmall
  let V := projected Z T.hd T.hm
  have ha : V.mesh.WholeMapAffine t := by
    have hdis : Disjoint (S₀.mesh.T t).cell (frontier (Ω : Set (E (n+1)))) := by
      apply Set.disjoint_left.mpr
      intro x hx hf
      exact hf.2 (by rw [Ω.isOpen.interior_eq]; exact X.state.host_inside_domain g hg hx)
    exact ⟨_,Z.interior t hdis⟩
  obtain ⟨N,L,hN,hmin,hshape,hbody,hlo,hhi⟩ := A.fill p X.state g hg V t rfl
    V.chartBiLipschitz ha r
  let X' := X.fill hd g hg N hN r hn hmin hshape
  let Y : Pair T.hd X'.state.subdivision m :=
    place Z T.hd T.hm t N hN (X.state.host_inside_domain g hg)
  have hmove := T.motion hr hh hu Z
  have hsupport : L.body ⊆ cthickening K.width U.support := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hbody hy
    exact mem_cthickening_of_dist_le _ x K.width U.support
      (X.state.host_inside_support g hg hx) (hmove x).1
  have he : (V.mesh.T t).cell = Y.move.home T.hd '' (anchorCell U (p+g) (by omega)).cell := by
    rw [← host_cell_eq_anchor X.state g hg]
    rfl
  have hrate : Rate P.realization Y.move (multiplier P T.cost) Y.V.mesh.maxDiameter :=
    rate_after T.reg T.cost_pos Z T.hd (FixedHost.maximumLower V t N T.hd hN)
  let M := right Z T.hd T.hm t N hN
  have hq (i : Fin Y.V.mesh.n) : Q (Y.V.mesh.T i) :=
    T.rule.restrict M i (hZ (M.parent i))
  let O : Step T A r (p+g) := ⟨X',Y,hrate,hq,L,hlo,hhi,by omega,
    hsupport,hbody.trans_eq he,fun x => (hmove x).2⟩
  exact ⟨⟨O,rawCover ((X.state.fine g).trans (X.state.inserted g hg N hN))⟩⟩

theorem advance (X : State G j p) (r : ℕ) (hn : j ≤ r)
    (q : ℕ) (hp : p < q) (hr : T.start ≤ q) :
    Nonempty (Advance T A X r q) := by
  have he : q = p+(q-p) := by omega
  have ha := T.grow A X r hn (q-p) (by omega) (by omega)
  rwa [← he] at ha

variable (level : ℕ → ℕ) (hmono : StrictMono level) (hstart : 0 < level 0)
    (hr : ∀ j, T.start ≤ level j)

def first : Step T A 0 (level 0) :=
  (Classical.choice (T.advance A (State.start G) 0 le_rfl _ hstart (hr 0))).1

def successor (j : ℕ) (X : Step T A j (level j)) : Advance T A X.X (j+1) (level (j+1)) :=
  Classical.choice (T.advance A X.X (j+1) (Nat.le_succ j) _ (hmono (Nat.lt_succ_self j)) (hr _))

def stream : ∀ j, Step T A j (level j) :=
  Nat.rec (motive := fun j => Step T A j (level j)) (T.first A level hstart hr)
    (fun j X => (T.successor A level hmono hr j X).1)

def step (j : ℕ) :
    ChartRestrictions (T.stream A level hmono hstart hr j).Y.V.mesh
      (T.stream A level hmono hstart hr (j+1)).Y.V.mesh
      ((T.stream A level hmono hstart hr j).Y.move.between
        (T.stream A level hmono hstart hr (j+1)).Y.move T.hd) :=
  let X := T.stream A level hmono hstart hr j
  let E' := T.successor A level hmono hr j X
  X.Y.next E'.1.Y E'.2

end Start
end RitzPk.Completion.Public.RegularPhysical.Moving.Direct
