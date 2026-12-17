import RitzPk.Completion.HighDim.Coordinates
import RitzPk.Interface.PhysicalCapCells
import RitzPk.Seeds.EnergySpectrum

/-!
# Actual material geometry and complete fields

The normal form is tied to integrals of actual polynomial derivatives on
thin cells. Its kernel is not an arbitrary prescribed subspace. None of
the structures in this file assumes expansion or a spectral gap.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators

structure MaterialGeometry (d k : ℕ) (p : PacketParameters d k) where
  G : PhysicalFrameGeometry d
  g : G.TraceGeometry
  parent_eq : (G.parent : Set (E d)) = p.parentSet
  count_eq : G.count = p.childCount
  childRatio : ∀ i, (G.child i).ratio = p.ratio
  childRotation : ∀ i x, (G.child i).rotation x = p.rotationFormula x
  childTranslation : ∀ i,
    (G.child i).translation = p.childCenter ⟨i.val, by rw [← count_eq]; exact i.isLt⟩
  compactCells : ∀ i : G.Cell, IsCompact (G.cells i)
  gate : G.FullTraceGate g k
  finiteGauge : FiniteDimensional ℝ (G.Gauge g k)
  finiteTrace : FiniteDimensional ℝ (G.Trace g k)
  slabWidth : ℝ
  slabWidth_pos : 0 < slabWidth
  slabWidth_small : slabWidth < p.ratio/4
  network : Fin 3 → Finset G.Cell
  networkNonempty : ∀ a, (network a).Nonempty
  thinSlab : ∀ a, ∀ i ∈ network a, ∀ x ∈ G.cells i,
    |p.normalCoordinate x| < p.ratio*slabWidth/2
  networkDisjoint : Pairwise (fun a b => Disjoint (network a) (network b))
  networkInteriorConnected : ∀ a,
    IsConnected (interior (⋃ i ∈ network a, G.cells i))
  portBoundary : ∀ i, p.port i ⊆ frontier (G.parent : Set (E d))
  -- Retain the actual routed incidence after forgetting the routing
  -- witness. Without these fields, unrelated thin regions would satisfy
  -- connectivity/projection but could not imply the port identity.
  networkRootContacts : ∀ a,
    (⋃ i ∈ network a, G.cells i) ∩ frontier (G.parent : Set (E d)) =
      ⋃ j : Fin 2, if rootNetwork j = a then p.port j else ∅
  networkChildContacts : ∀ a j,
    (⋃ i ∈ network a, G.cells i) ∩ ((G.child j).apply '' frontier (G.parent : Set (E d))) =
      ⋃ b : Fin 2,
        if childNetwork (p.stage ⟨j.val, by rw [← count_eq]; exact j.isLt⟩) b = a
        then (G.child j).apply '' p.port b else ∅
  -- Whole-facet continuation is retained explicitly. It is checked after
  -- all permitted subdivisions and the final boundary-fixed shear.
  fullProjection : ∀ a, ∀ i ∈ network a, ∀ j ∈ network a,
    (∃ s ∈ G.frameMesh.complex.faces,
      s.card = d ∧ convexHull ℝ (s : Set (E d)) ⊆ G.cells i ∩ G.cells j) →
    (interior (p.tangentialProjection '' (G.cells i ∩ G.cells j))).Nonempty
  -- A legal full-boundary trial is constructed before the final shear.
  -- Its whole moving-slab values, not only its port values, are retained.
  trial : G.Gauge g k
  trialProfile : E (d-1) → ℝ
  trialTangential : ∀ i x, x ∈ G.cells i → |p.normalCoordinate x| ≤ 2*slabWidth →
    (trial.val.val i).val x = trialProfile (p.tangentialProjection x)
  trialRoot : ∀ x : G.Boundary,
    G.rawRoot g k trial x =
      PacketParameters.ridge (x.val ⟨0, by have := p.dimension; omega⟩) -
      PacketParameters.ridge (g.anchor.val ⟨0, by have := p.dimension; omega⟩)
  trialChildren : ∀ i x,
    G.rawChild g k i trial x =
      (1/2 : ℝ)*PacketParameters.ridge (x.val ⟨0, by have := p.dimension; omega⟩) +
        (if p.stage ⟨i.val, by rw [← count_eq]; exact i.isLt⟩ then 1/2 else 0) -
        PacketParameters.ridge (g.anchor.val ⟨0, by have := p.dimension; omega⟩)
  capConnected : ∀ i j : G.CapCell, Relation.ReflTransGen
    (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j
  -- Enclosure is produced on this same geometry, before its compression.
  outerVertices : Fin (d+1) → E d
  outerIndependent : AffineIndependent ℝ outerVertices
  outerHull : closure (G.outer : Set (E d)) = convexHull ℝ (range outerVertices)
  outerActual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d)))

namespace MaterialGeometry
variable {d k : ℕ} {p : PacketParameters d k} (Q : MaterialGeometry d k p)

abbrev H := Q.G.Gauge Q.g k
abbrev X := Q.G.Trace Q.g k
instance : FiniteDimensional ℝ Q.H := Q.finiteGauge
instance : FiniteDimensional ℝ Q.X := Q.finiteTrace

def frame : ResponseFrame Q.H Q.X (Fin Q.G.count) :=
  Q.G.responseFrame Q.g k Q.compactCells Q.gate

def weight (i : Fin Q.G.count) : ℝ := (Q.G.child i).ratio^(d-2)

def contrast : Q.H →ₗ[ℝ] Q.X :=
  (∑ i, Q.weight i • Q.frame.child i) - (3/2 : ℝ) • Q.frame.root

/-- The material argument is explicit because the vector formula only
depends on its packet. All normal-energy maps use this material API. -/
def normalAxis (_Q : MaterialGeometry d k p) : E d :=
  WithLp.toLp 2 (fun i => if i = p.normalIndex then 1 else 0)

def normalPair (u v : Q.H) : ℝ :=
  ∑ a : Fin 3, ∑ i ∈ Q.network a,
    ∫ x in Q.G.cells i,
      inner ℝ (gradient (u.val.val i).val x) Q.normalAxis *
      inner ℝ (gradient (v.val.val i).val x) Q.normalAxis

theorem weight_nonneg (i : Fin Q.G.count) : 0 ≤ Q.weight i :=
  pow_nonneg (Q.G.child i).ratioPos.le _

theorem weight_sum : ∑ i, Q.weight i = 3 := by
  simp only [weight, Q.childRatio]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Q.count_eq] using p.totalWeight

theorem averaging_weight_sum : ∑ i, Q.weight i/2 = (3/2 : ℝ) := by
  rw [← Finset.sum_div, Q.weight_sum]

theorem contrast_apply (u : Q.H) :
    Q.contrast u = (∑ i, Q.weight i • Q.frame.child i u) - (3/2 : ℝ) • Q.frame.root u := by
  simp only [contrast, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply]

end MaterialGeometry

/-- The algebraic action is exactly the displayed physical normal
integrals. These identities prevent replacing the kernel by a convenient
smaller space when applying the spectral argument. -/
structure NormalMaterial {d k : ℕ} {p : PacketParameters d k}
    (Q : MaterialGeometry d k p) where
  N : RealAction Q.H
  formula : ∀ u v, N u v = Q.normalPair u v
  symmetric : actionSymmetric N
  psd : actionPSD N

end RitzPk.Completion.HighDim
