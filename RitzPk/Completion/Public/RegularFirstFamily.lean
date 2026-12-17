import RitzPk.Completion.Public.RegularPhysicalFamily
import RitzPk.Completion.Public.RegularMovingFamily
import RitzPk.Completion.Public.RegularFirstCharts
import RitzPk.Completion.Public.RegularFirstBounds

/-!
# Normalizing the complete exact-domain history at order one

The canonical charts preserve the full physical trial space. The
history on the original reference meshes is retained. Both
old-to-new and new-to-new restrictions are conjugated, with no change
of the ambient motion or of the returned diameter.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzPk.Completion.Geometry PersistentFixed Set Metric Filter
open PolynomialHistory PolynomialHistory.ClosedFaces PolynomialHistory.NodalImage
open scoped Classical Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {M N : MappedMesh Ω}
  {f : E d → E d} {R : FixedRealization Ω}
  {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν a b : ℝ}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}

def normalizeChild (D : ChartRestrictions M N f) : ChartRestrictions M (normal N) f where
  parent := D.parent
  reference i := (D.reference i).comp (toRaw N i).toAffineMap
  referenceInto i := (D.referenceInto i).comp
    (Host.reparametrizeCell_parent (N.T i) (toRaw N i)).1.mapsTo
  forwardIdentity i _ hx := D.forwardIdentity i
    ((Host.reparametrizeCell_parent (N.T i) (toRaw N i)).1.mapsTo hx)

def normalizeParent (D : ChartRestrictions M N f) : ChartRestrictions (normal M) N f where
  parent := D.parent
  reference i := (toRaw M (D.parent i)).symm.toAffineMap.comp (D.reference i)
  referenceInto := by
    intro i x hx
    exact ⟨D.reference i x,D.referenceInto i hx,rfl⟩
  forwardIdentity := by
    intro i x hx
    let A := toRaw M (D.parent i)
    change (N.T i).forward x = f ((M.T (D.parent i)).forward (A (A.symm (D.reference i x))))
    rw [A.apply_symm_apply]
    exact D.forwardIdentity i hx

def constants (ha : 0 < a) (hb : 0 < b) : RegularGeometryConstants where
  metric := b
  transport := 12*a
  layer := 1
  forward _ := b
  inverse _ := b
  metric_pos := hb
  transport_pos := by positivity
  layer_pos := zero_lt_one
  forward_pos _ := hb
  inverse_pos _ := hb

/-- Canonical chart data can be installed at any regularity order.
The motion and the original reconstruction constants are retained. -/
def Stages.normalWith {m : ℕ} (Q : Stages R m F a b) (G : RegularGeometryConstants)
    (bounds : NormalizedRegularMaps (fun j => normal (Q.mesh j)) m G) (ht : 12*a ≤ G.transport)
    (U : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (hu : ∀ j, U.stage j = .mapped Ω (normal (Q.mesh j))) :
    LocalReconstruction R m U G a b where
  mesh := fun j => normal (Q.mesh j)
  stage := hu
  compatible j := conformity (Q.realization j)
  normalized := bounds
  vertex := by
    intro j i hi
    obtain ⟨v,hv⟩ := Q.vertex j i (fun h => hi ((normal_whole_iff (Q.mesh j) i).mpr h))
    exact ⟨v,by rw [normal_vertex]; exact hv⟩
  size j hj i hi := Q.size j hj i (fun h => hi ((normal_whole_iff (Q.mesh j) i).mpr h))
  changeMap := Q.changeMap
  start := normalizeChild Q.start
  step j := normalizeParent (normalizeChild (Q.step j))
  positive := Q.positive
  transportBound := ht
  value := Q.value
  lip := Q.lip

def Stages.first (Q : Stages R 1 F a b)
    {L : ℝ} (hL : 0 < L) (h : ∀ j, (normal (Q.mesh j)).MetricBounds L)
    (U : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (hu : ∀ j, U.stage j = .mapped Ω (normal (Q.mesh j))) :
    LocalReconstruction R 1 U (constants Q.positive hL) a b :=
  Q.normalWith (constants Q.positive hL)
    (first_bounds (by omega) (fun j => normal (Q.mesh j))
    (constants Q.positive hL) h
    (fun j i => normal_forward (Q.mesh j) i (Q.regular j i))
    (fun j i => normal_inverse (Q.mesh j) i (Q.inverse j i)) le_rfl le_rfl) le_rfl U hu

theorem uniform_metric (hd : 0 < d) (P : ClosedFaces Ω 1) {κ : ℝ} (hκ : 0 < κ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (S : RawSubdivision P.realization),
      RefShape S.mesh κ →
      ∀ {t : ℝ} (Z : ProjectionAt P S t) (hd' : 2 ≤ d),
        (normal (Z.output hd' le_rfl)).MetricBounds L := by
  obtain ⟨L,hL,h⟩ := normal_metric hd hκ (mul_pos (by norm_num : (0:ℝ) < 2)
    (FixedChart.commonChartBound_pos P.realization))
  refine ⟨L,hL,?_⟩
  intro S hs t Z hd'
  refine h (Z.output hd' le_rfl) hs ?_
  intro i
  exact (Z.image hd').tile_bound i (S.common_biLipschitz i)

section History
variable {n s g : ℕ} {D : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H D}
  {W : Levels 1 (fun t => t^1) s g}

def rerun (J : GeometricRun D A W)
    (hf : ∀ j, (normal (J.mesh j)).FaceToFace) : GeometricRun D A W where
  domain := J.domain
  mesh j := normal (J.mesh j)
  inner := J.inner
  supportInside := J.supportInside
  shape := J.shape
  faces := hf
  reference := J.reference
  transitions := J.transitions
  ledger := J.ledger
  physicalCell := J.physicalCell
  physicalCellLower := J.physicalCellLower
  boundaryWitness := J.boundaryWitness
  boundary := J.boundary
  maximum := J.maximum
  patch j := {
    center := (J.patch j).center
    body := (J.patch j).body
    embed := (J.patch j).embed
    sourceCell := (J.patch j).sourceCell
    targetCell := (J.patch j).targetCell
    affine t := (normal_whole_iff _ _).mpr ((J.patch j).affine t) }
  inserted := J.inserted
  wrapper := J.wrapper
end History

set_option maxHeartbeats 3500000 in
theorem first_local (hd : 2 ≤ d) (S : RegularRealization Ω 1)
    (K : AffineRealizationReservoir S.toFixedRealization) (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ G : RegularGeometryConstants, ∃ C : StructuralConstants d Ω,
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ Q : LocalReconstruction S.toFixedRealization 1 F G a b, Q.Preserves K := by
  cases d with
  | zero => omega
  | succ n =>
    let P := ClosedFaces.fromVolume S
    obtain ⟨H,A,κ,s,g,hs,hκ,hready,h⟩ := scheduled hd P S.regularCell K k hk
    obtain ⟨L,hL,hmetric⟩ := uniform_metric (by omega : 0 < n+1) P hκ
    have ha := ProjectionAt.multiplier_pos P hκ
    refine ⟨_,H.boundaryLower/H.coarseUpper,ha,div_pos H.boundaryLower_pos H.coarseUpper_pos,
      constants ha hL,A.structural,?_⟩
    intro ell hell Λ ν hΛ hν
    obtain ⟨W,paid,he,X,sz,hz⟩ := h Λ ν hΛ hν
    let Z := fun j => Classical.choice (hz j)
    obtain ⟨F,Q,hQ,hK,_⟩ := RitzPk.Completion.Public.RegularPhysical.assemble (P := P) (W := W) hd le_rfl S.regularCell K hs hκ
      he X sz Z hready hell hΛ hν paid
    have hm (j : ℕ) : (normal (Q.mesh j)).MetricBounds L := by
      rw [hQ j]
      exact hmetric (X.raw j) (sz.shape j) (Z j) hd
    obtain ⟨U,hu⟩ := Q.normalStrong
    exact ⟨U,Q.first hL hm U hu,hK.support,hK.fixed⟩

end RitzPk.Completion.Public.RegularPhysical
