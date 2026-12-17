import RitzPk.Completion.Geometry.PersistentSiblingBank

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric
open PersistentReference PersistentFixed
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R}

/-- Regard the current fine grid as a raw subdivision of the first
realization, retaining its literal original parent map. -/
def fineRaw {level : ℕ} (S : ReservoirState I level) (gap : ℕ) : RawSubdivision R :=
  S.subdivision.trans (S.fine gap)

def anchorRaw (I : Grid.InitialReservoir R) (m : ℕ) : RawSubdivision R :=
  fineRaw (ReservoirState.start I) m

def anchorIndex (I : Grid.InitialReservoir R) (m : ℕ) (hm : 0<m) :
    Fin (anchorRaw I m).mesh.n :=
  (ReservoirState.start I).host m hm

def anchorCell (I : Grid.InitialReservoir R) (m : ℕ) (hm : 0<m) : MappedCell d :=
  (anchorRaw I m).mesh.T (anchorIndex I m hm)

def anchorOpen (I : Grid.InitialReservoir R) (m : ℕ) (hm : 0<m) :
    TopologicalSpace.Opens (E d) :=
  ⟨interior (anchorCell I m hm).cell,isOpen_interior⟩

theorem fineRaw_host_parent {level : ℕ} (S : ReservoirState I level)
    (gap : ℕ) (hgap : 0<gap) :
    (fineRaw S gap).parent (S.host gap hgap)=I.subdivision.parent I.cell := by
  change S.subdivision.parent ((S.fine gap).parent (S.host gap hgap))=_
  rw [S.host_parent]
  exact S.parent_eq

theorem anchor_parent (m : ℕ) (hm : 0<m) :
    (anchorRaw I m).parent (anchorIndex I m hm)=I.subdivision.parent I.cell :=
  fineRaw_host_parent (ReservoirState.start I) m hm

/-- The true reference host depends only on the absolute level. -/
theorem host_reference_eq_anchor {level : ℕ} (S : ReservoirState I level)
    (gap : ℕ) (hgap : 0<gap) :
    ((S.fine gap).mesh.T (S.host gap hgap)).refCell=
      (anchorCell I (level+gap) (by omega)).refCell := by
  change ((S.fine gap).mesh.T (S.host gap hgap)).refCell=
    (((ReservoirState.start I).fine (level+gap)).mesh.T
      ((ReservoirState.start I).host (level+gap) (by omega))).refCell
  calc
    _=siblingSimilarity I (level+gap) '' affineBasisHull I.basis :=
      (siblingSimilarity_image S gap hgap).symm
    _=_ := by
      simpa only [Nat.zero_add] using
        siblingSimilarity_image (ReservoirState.start I) (level+gap) (by omega)

/-- Equality holds for the entire original forward functions, not only
an estimate of their distortion on the host. -/
theorem host_forward_eq_anchor {level : ℕ} (S : ReservoirState I level)
    (gap : ℕ) (hgap : 0<gap) :
    ((S.fine gap).mesh.T (S.host gap hgap)).forward=
      (anchorCell I (level+gap) (by omega)).forward := by
  change ((fineRaw S gap).mesh.T (S.host gap hgap)).forward=
    ((anchorRaw I (level+gap)).mesh.T (anchorIndex I (level+gap) (by omega))).forward
  rw [(fineRaw S gap).forward_eq,(anchorRaw I (level+gap)).forward_eq,
    fineRaw_host_parent S gap hgap,anchor_parent (level+gap) (by omega)]

theorem host_cell_eq_anchor {level : ℕ} (S : ReservoirState I level)
    (gap : ℕ) (hgap : 0<gap) :
    ((S.fine gap).mesh.T (S.host gap hgap)).cell=
      (anchorCell I (level+gap) (by omega)).cell := by
  unfold anchorCell
  rw [←FixedChart.forward_image (S.fine gap).mesh (S.host gap hgap),
    ←FixedChart.forward_image (anchorRaw I (level+gap)).mesh
      (anchorIndex I (level+gap) (by omega)),
    host_forward_eq_anchor S gap hgap,host_reference_eq_anchor S gap hgap] <;> rfl

theorem anchorOpen_subset_support (m : ℕ) (hm : 0<m) :
    (anchorOpen I m hm:Set (E d))⊆I.support :=
  interior_subset.trans ((ReservoirState.start I).host_inside_support m hm)

def anchorInside (m : ℕ) (hm : 0<m) : anchorOpen I m hm≤D :=
  (anchorOpen_subset_support m hm).trans I.support_inside

/-- A direct finite grid state with no inserted certificates. This is
constructed only to compare physical hosts at different absolute levels;
it introduces no independent unstable family or successful-history premise. -/
def unfilledState (I : Grid.InitialReservoir R) (m : ℕ) : ReservoirState I m where
  subdivision:=anchorRaw I m
  order:=(ReservoirState.start I).fineOrder m
  reservoir:=(ReservoirState.start I).corner m
  parent_eq:=by
    change I.subdivision.parent
      (((ReservoirState.start I).fine m).parent ((ReservoirState.start I).corner m))=_
    rw [(ReservoirState.start I).corner_parent]
    rfl
  basis_eq a:=by
    simpa only [Nat.zero_add] using! (ReservoirState.start I).corner_basis m a
  support_subset:=((ReservoirState.start I).corner_subset m).trans
    (ReservoirState.start I).support_subset

theorem unfilled_reservoir_disjoint_anchor (hd : 0<d) (m : ℕ) (hm : 0<m) :
    Disjoint
      ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).cell
      (anchorOpen I m hm:Set (E d)) :=
  SuppliedNormalized.original_exterior_disjoint_interior
    ((ReservoirState.start I).fine m).realization
    ((ReservoirState.start I).host m hm) ((ReservoirState.start I).corner m)
    ((ReservoirState.start I).corner_ne_host hd m hm)

/-- A later anchored host lies in the earlier retained corner, even
when the gap skips arbitrarily many dyadic levels. -/
theorem later_anchor_subset_reservoir {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (hmn : m<n) :
    (anchorCell I n hn).cell⊆
      ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).cell := by
  let gap := n-m
  have hgap : 0<gap := Nat.sub_pos_of_lt hmn
  have he : m+gap=n := by dsimp only [gap]; omega
  have h := (unfilledState I m).host_subset gap hgap
  rw [host_cell_eq_anchor (unfilledState I m) gap hgap] at h
  simpa only [he] using h

theorem anchorOpen_disjoint_of_lt (hd : 0<d) {m n : ℕ}
    (hm : 0<m) (hn : 0<n) (hmn : m<n) :
    Disjoint (anchorOpen I m hm:Set (E d)) (anchorOpen I n hn:Set (E d)) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  have hxr := later_anchor_subset_reservoir hm hn hmn (interior_subset hxn)
  exact Set.disjoint_left.mp (unfilled_reservoir_disjoint_anchor hd m hm) hxr hxm

theorem anchorOpen_disjoint (hd : 0<d) {m n : ℕ}
    (hm : 0<m) (hn : 0<n) (hmn : m≠n) :
    Disjoint (anchorOpen I m hm:Set (E d)) (anchorOpen I n hn:Set (E d)) := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact anchorOpen_disjoint_of_lt hd hm hn h
  · exact (anchorOpen_disjoint_of_lt hd hn hm h).symm

/-- One degree-independent list of all positive-level physical hosts.
The theorem asserts open-interior disjointness only. -/
theorem anchorOpen_pairwise (hd : 0<d) :
    Pairwise (fun i j : ℕ=>Disjoint
      (anchorOpen I (i+1) (by omega):Set (E d))
      (anchorOpen I (j+1) (by omega):Set (E d))) := by
  intro i j hij
  apply anchorOpen_disjoint hd (by omega) (by omega)
  omega

end RitzPk.Completion.Geometry.PersistentFrozen
