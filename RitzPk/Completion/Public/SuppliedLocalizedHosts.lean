import RitzPk.Completion.Public.SuppliedScheduleInterface
import RitzPk.Completion.Geometry.FixedChartBounds

/-!
# Original supplied hosts in one compact subset of the original domain

ControlledPolynomialSupply exhausts O, which may be strictly smaller than
the common ambient set Omega. This construction uses exactly one closed
ball in O and its own eventual containment. It never manufactures an
all-Omega CompactExhaustion or a NormalizedSupply on Omega.
The selected cells belong to the original supplied meshes, without any
preparation, global refinement or grading-dependent choice.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedLocalized
open RitzMain.Analysis.Sobolev (E)
open Set Filter Metric
open scoped Topology Classical

variable {d q : ℕ} {Ω O : TopologicalSpace.Opens (E d)}

structure HostSelection (O : TopologicalSpace.Opens (E d)) (B : SuppliedMappedFamily Ω) where
  host : ∀m,Fin (B.mesh m).n
  compact : Set (E d)
  compactness : IsCompact compact
  insideOriginal : compact⊆(O:Set (E d))
  compactInStage : ∀ᶠm in atTop,compact⊆(B.domain m:Set (E d))
  hostInCompact : ∀ᶠm in atTop,((B.mesh m).T (host m)).cell⊆compact

/-- Pick any original cell through the fixed center after that center is
available. Its actual diameter tends to zero, so the whole cell fits the
same fixed compact ball. Arbitrary early choices do not affect the tail. -/
theorem hostSelection_exists (B : SuppliedMappedFamily Ω)
    (P : ControlledPolynomialSupply O B q) (hne : (O:Set (E d)).Nonempty) :
    Nonempty (HostSelection O B) := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (O.isOpen.mem_nhds hx)
  let K : Set (E d) := closedBall x r
  have hK : IsCompact K := isCompact_closedBall x r
  have hxK : x∈K := mem_closedBall_self hr.le
  have havailable := P.exhaustive K hK hball
  have hcell (m:ℕ) (hm:x∈(B.domain m:Set (E d))) :
      ∃i:Fin (B.mesh m).n,x∈((B.mesh m).T i).cell := by
    have hxcl := subset_closure hm
    rw [(B.mesh m).cover] at hxcl
    exact mem_iUnion.mp hxcl
  let host : ∀m,Fin (B.mesh m).n := fun m =>
    if hm:x∈(B.domain m:Set (E d)) then Classical.choose (hcell m hm)
    else ⟨0,(B.mesh m).nPos⟩
  have hpoint (m:ℕ) (hm:x∈(B.domain m:Set (E d))) :
      x∈((B.mesh m).T (host m)).cell := by
    dsimp only [host]
    rw [dif_pos hm]
    exact Classical.choose_spec (hcell m hm)
  have hsmall : ∀ᶠm in atTop,(B.mesh m).maxDiameter<r :=
    B.fine.eventually (gt_mem_nhds hr)
  have hinside : ∀ᶠm in atTop,((B.mesh m).T (host m)).cell⊆K := by
    filter_upwards [havailable,hsmall] with m hKm hHm
    intro y hy
    have hxcell := hpoint m (hKm hxK)
    have hdia := (Geometry.FixedChart.cell_diameter_bounds (B.mesh m) (host m)).2
    exact (((dist_le_diam_of_mem ((B.mesh m).T (host m)).compactCell.isBounded hy hxcell).trans
      hdia).trans_lt hHm).le
  exact ⟨{
    host := host
    compact := K
    compactness := hK
    insideOriginal := hball
    compactInStage := havailable
    hostInCompact := hinside }⟩

def hostSize (B : SuppliedMappedFamily Ω) (H : HostSelection O B) (m : ℕ) : ℝ :=
  diam ((B.mesh m).T (H.host m)).cell

theorem hostSize_bounds (B : SuppliedMappedFamily Ω) (H : HostSelection O B) (m : ℕ) :
    (B.mesh m).minDiameter≤hostSize B H m ∧ hostSize B H m≤(B.mesh m).maxDiameter :=
  Geometry.FixedChart.cell_diameter_bounds (B.mesh m) (H.host m)

end RitzPk.Completion.Public.SuppliedLocalized
