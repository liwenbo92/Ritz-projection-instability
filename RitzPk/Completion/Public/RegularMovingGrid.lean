import RitzPk.Completion.Geometry.PersistentFixedRecursion
import RitzPk.Completion.Public.RegularFirstFamily

/-! A reference history for the direct supplied branch. Only the reference
filling is retained between stages. Its physical certificate is selected
on the current reconstructed chart, with a uniform bound independent
of both the stage and the grading parameters. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d k m j p : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
  {I : Grid.InitialReservoir R} {B : SiblingBank I k} {A : BirthBudget I B}

/-- The raw and moved host bounds are paid for by one invocation of H10.
The raw specialization lets us use the existing birth budget unchanged. -/
def Mobile (B : SiblingBank I k) : Prop :=
  ∀ level (S : ReservoirState I level) gap (hg : 0 < gap)
    (V : FixedRealization Ω) (i : Fin V.mesh.n),
    (V.mesh.T i).refCell = ((S.fine gap).mesh.T (S.host gap hg)).refCell →
    ClosedCellBiLipschitz (V.mesh.T i) (2*FixedChart.commonChartBound R) →
    ∀ n, Nonempty (HostInsertion V i k (dyadic (level+gap)) n B.a B.rho B.energy
      B.normBase B.signal B.gamma B.reaction B.kappaRef)

theorem mobile_exists (hd : 2 ≤ d) (hk : 1 ≤ k) (I : Grid.InitialReservoir R)
    (seed : EnclosedSeed d k) : ∃ B : SiblingBank I k, Mobile B := by
  let q := SuppliedFamily.canonicalReferenceBasis seed
  let D := FixedChart.commonChartBound R
  have hD : 0 < D := FixedChart.commonChartBound_pos R
  obtain ⟨C,hC,he⟩ := basisChange_bounds (by omega : 0 < d) q I.basis
  obtain ⟨a,ρ,E',b,c,γ,T,κ,ha,hρ,hρ1,hE,hb,hc,hγ,hT,hκ,h⟩ :=
    hostInsertions_of_enclosedSeed seed hd hk (2*D) C (by positivity) hC
  have insert (level : ℕ) (S : ReservoirState I level) (gap : ℕ) (hg : 0 < gap)
      (V : FixedRealization Ω) (i : Fin V.mesh.n)
      (href : (V.mesh.T i).refCell = ((S.fine gap).mesh.T (S.host gap hg)).refCell)
      (hbi : ClosedCellBiLipschitz (V.mesh.T i) (2*D)) (n : ℕ) :=
    h Ω V i (dyadic (level+gap)) (dyadic_pos _) (siblingReferenceMap I q (level+gap))
      ((siblingReferenceMap_image S gap hg q).trans href.symm) hbi
      (siblingReferenceMap_scaled_bounds I q hC he _) n
  let W : SiblingBank I k := {
    a := a, rho := ρ, energy := E', normBase := b, signal := c, gamma := γ
    reaction := T, kappaRef := κ, a_pos := ha, rho_pos := hρ, rho_lt_one := hρ1
    energy_pos := hE, normBase_gt_one := hb, signal_pos := hc, gamma_gt_one := hγ
    reaction_pos := hT, kappaRef_pos := hκ
    insert := by
      intro level S gap hg n
      refine insert level S gap hg (S.fine gap).realization (S.host gap hg) rfl ?_ n
      have h0 := (S.subdivision.trans (S.fine gap)).common_biLipschitz (S.host gap hg)
      have hle : D ≤ 2*D := by linarith
      refine ⟨by positivity,?_⟩
      intro x hx y hy
      obtain ⟨hl,hu⟩ := h0.2 x hx y hy
      exact ⟨(div_le_div_of_nonneg_left dist_nonneg hD hle).trans hl,
        hu.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩ }
  exact ⟨W,insert⟩

/-- A cell touching the frontier has never been born by insertion. -/
def Clean {U : FixedRealization Ω} {O : Order U.mesh} (L : MeshLineage U O p) : Prop :=
  ∀ i, ((U.mesh.T i).cell ∩ frontier (Ω : Set (E d))).Nonempty → (L i).birthStage = 0

structure State (A : BirthBudget I B) (j p : ℕ) extends ConstructionState I B A j p where
  clean : Clean lineage

namespace State
def start (A : BirthBudget I B) : State A 0 0 :=
  ⟨ConstructionState.initial,fun _ _ => rfl⟩

variable (X : State A j p)
def fine (g : ℕ) := X.state.subdivision.trans (X.state.fine g)

def children (g : ℕ) :=
  Grid.lineageRefine X.state.subdivision.realization X.state.order X.lineage g

theorem clean_children (g : ℕ) : Clean (X.children g) := by
  rintro i ⟨x,hx,hf⟩
  exact X.clean ((X.state.fine g).parent i) ⟨x,(X.state.fine g).physical_subset i hx,hf⟩

section Fill
variable (hd : 0 < d) (g : ℕ) (hg : 0 < g)
  (N : BoundaryFittedMesh (FixedHost.referenceOpen (X.fine g).mesh (X.state.host g hg)))
  (hN : simplexBoundaryComplex (FixedChart.referenceBasis (X.fine g).mesh
    (X.state.host g hg)) ≤ N.complex)

def post (n : ℕ) := replacementLineage (X.state.fine g).realization
  (X.state.fineOrder g) (X.children g) n (X.state.host g hg) N hN

set_option maxHeartbeats 1200000 in
theorem clean_post (n : ℕ) : Clean (X.post g hg N hN n) := by
  intro i hi
  rcases FixedHost.index_cases (X.state.fine g).realization (X.state.host g hg) N i with
    ⟨t,ht,rfl⟩ | ⟨s,rfl⟩
  · unfold post
    rw [replacementLineage_exterior_birthStage]
    apply X.clean_children g t
    change (((FixedHost.mesh (X.state.fine g).realization _ N).T
      (FixedHost.exteriorIndex _ _ _ t ht)).cell ∩ _).Nonempty at hi
    rwa [FixedHost.exterior_cell] at hi
  · obtain ⟨x,hx,hf⟩ := hi
    change x ∈ ((FixedHost.mesh (X.state.fine g).realization _ N).T
      (FixedHost.insertedIndex _ _ _ s)).cell at hx
    rw [FixedHost.inserted_cell] at hx
    have hsub := FixedHost.insertedCell_subset (X.state.fine g).realization
      (X.state.host g hg) N s
    have hΩ : x ∈ (Ω : Set (E d)) := X.state.host_inside_domain g hg (hsub hx)
    exact (hf.2 (by rw [Ω.isOpen.interior_eq]; exact hΩ)).elim

def fill (n : ℕ) (hn : j ≤ n)
    (hmin : B.a*dyadic (p+g)*B.rho^n ≤ N.minDiameter) (hs : N.ShapeBound B.kappaRef) :
    State A n (p+g) where
  state := X.state.step hd g hg N hN
  lineage := X.post g hg N hN n
  invariant := by
    refine replacement_birthInvariant (X.state.fine g).realization (X.state.fineOrder g)
      (X.children g) n (X.state.host g hg) N hN ?_ ?_ ?_ ?_
    · exact (X.invariant.monoStage hn).grid g
    · exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right A.a_le_bank (dyadic_pos _).le)
        (pow_nonneg B.rho_pos.le _)).trans hmin
    · change diam (((X.state.fine g).mesh.T (X.state.host g hg)).refCell) ≤ _
      rw [host_referenceDiameter]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left A.initial_diameter (dyadic_pos (p+g)).le
    · exact fun s => ⟨(hs s).1,(hs s).2.trans A.bank_shape⟩
  clean := X.clean_post g hg N hN n

end Fill
end State

/-- The boundary floor has no exponential depth factor. Both it and
the graded floor come from one descendant estimate on the same cell. -/
structure Bounds (A : BirthBudget I B) where
  (l u κ : ℝ)
  hl : 0 < l
  hu : 0 < u
  hκ : 0 < κ
  control : ∀ {V : FixedRealization Ω} {O : Order V.mesh} {p j : ℕ}
    (L : MeshLineage V O p), MeshBirthInvariant L j A.a A.b B.rho A.kappa →
    Clean L → ∀ i, l*dyadic p*B.rho^j ≤ diam (V.mesh.T i).refCell ∧
      diam (V.mesh.T i).refCell ≤ u*dyadic p ∧
      (0 < physicalInradius (V.mesh.T i).refCell ∧
        diam (V.mesh.T i).refCell / physicalInradius (V.mesh.T i).refCell ≤ κ) ∧
      (((V.mesh.T i).cell ∩ frontier (Ω : Set (E d))).Nonempty →
        l*dyadic p ≤ diam (V.mesh.T i).refCell)

theorem bounds_exist (hd : 0 < d) (A : BirthBudget I B) : Nonempty (Bounds A) := by
  obtain ⟨l,u,κ,hl,hu,hκ,h⟩ := exists_birth_descendant_bounds hd A.kappa A.kappa_pos
  refine ⟨⟨l*A.a,u*A.b,κ,mul_pos hl A.a_pos,mul_pos hu A.b_pos,hκ,?_⟩⟩
  intro V O p j L inv clean i
  have hi := inv i
  have ht := h (L i).birth hi.inradius hi.shape (L i).descendant
  rw [(L i).basis_eq] at ht
  have low (n : ℕ) (hn : (L i).birthStage ≤ n) :=
    (L i).lower_of_birth A.a_pos.le hl.le B.rho_pos.le B.rho_lt_one.le hn hi.minimum ht.1
  have up := (L i).upper_of_birth hu.le hi.maximum ht.2.1
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [orderedReferenceBasis_hull] using low j hi.stage
  · simpa only [orderedReferenceBasis_hull] using up
  · simpa only [orderedReferenceBasis_hull] using ht.2.2
  · intro hf
    simpa only [pow_zero,mul_one,orderedReferenceBasis_hull] using low 0 (clean i hf).le

end RitzPk.Completion.Public.RegularPhysical.Moving
