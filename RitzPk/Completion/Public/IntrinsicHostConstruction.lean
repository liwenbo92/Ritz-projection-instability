import RitzPk.Completion.Core.IntrinsicStages
import RitzPk.Completion.Core.AffineSimplexNormalization
import RitzPk.Completion.Public.AvailableHostGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.IntrinsicHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ : ℝ}

/-- Every cell diameter is bounded by the actual finite-mesh maximum. -/
theorem cell_diameter_le_maximum (M : MappedMesh Ω) (i : Fin M.n) :
    Metric.diam (M.T i).cell ≤ M.maxDiameter :=
  le_csSup M.diameterValues_finite.bddAbove (mem_range_self i)

/-- The exact cover, rather than AE point selection, supplies a cell
through each fixed interior point at every level. -/
theorem cell_through_point (M : MappedMesh Ω) {x : E d} (hx : x ∈ (Ω : Set (E d))) :
    ∃ i : Fin M.n, x ∈ (M.T i).cell := by
  have hc : x ∈ closure (Ω : Set (E d)) := subset_closure hx
  rw [M.cover] at hc
  exact mem_iUnion.mp hc

/-- All selected cells lie in the same compact ball and are affine from
one onset onward. Neither the ball nor the onset is required to precede
the domain or the family. The later normalization constant does precede
both, as made explicit by uniform_host_exists below. -/
theorem eventually_compact_affine_hosts (B : AffineInteriorFamily Ω κ)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ K : Set (E d), IsCompact K ∧ K ⊆ (Ω : Set (E d)) ∧
      ∃ N : ℕ, ∃ host : ∀ J, Fin (B.mesh J).n,
        ∀ J, N ≤ J →
          (B.mesh J).WholeMapAffine (host J) ∧ ((B.mesh J).T (host J)).cell ⊆ K := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  let K : Set (E d) := closedBall x r
  have hK : IsCompact K := isCompact_closedBall x r
  have hKΩ : K ⊆ (Ω : Set (E d)) := hball
  have hxK : x ∈ K := mem_closedBall_self hr.le
  have hsmall : ∀ᶠ J in atTop, (B.mesh J).maxDiameter < r :=
    B.fine.eventually (Iio_mem_nhds hr)
  have haffine := B.eventuallyAffine K hK hKΩ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (haffine.and hsmall)
  choose host hhost using fun J => cell_through_point (B.mesh J) hx
  refine ⟨K,hK,hKΩ,N,host,?_⟩
  intro J hJ
  have hmeet : ((B.mesh J).T (host J)).cell ∩ K ≠ ∅ :=
    (show (((B.mesh J).T (host J)).cell ∩ K).Nonempty from ⟨x,hhost J,hxK⟩).ne_empty
  refine ⟨(hN J hJ).1 (host J) hmeet,?_⟩
  intro y hy
  change dist y x ≤ r
  exact ((Metric.dist_le_diam_of_mem ((B.mesh J).T (host J)).compactCell.isBounded
    hy (hhost J)).trans (cell_diameter_le_maximum (B.mesh J) (host J))).trans
      (hN J hJ).2.le

/-- The full unchanged host record is constructed using its actual
physical simplex, not the metric of the supplied reference chart. -/
def hostData (B : AffineInteriorFamily Ω κ)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (L : ℝ) (hL : 0 < L)
    (hnormal : ∀ b : AffineBasis (Fin (d+1)) ℝ (E d),
      0 < physicalInradius (affineBasisHull b) →
      Metric.diam (affineBasisHull b)/physicalInradius (affineBasisHull b) ≤ κ →
      ∀ x y : E d,
        (Metric.diam (affineBasisHull b)/L)*dist x y ≤
          dist (AffineSimplexNormalization.basisEquiv q b x)
            (AffineSimplexNormalization.basisEquiv q b y) ∧
        dist (AffineSimplexNormalization.basisEquiv q b x)
            (AffineSimplexNormalization.basisEquiv q b y) ≤
          L*Metric.diam (affineBasisHull b)*dist x y)
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d)))
    (N : ℕ) (host : ∀ J, Fin (B.mesh J).n)
    (hhost : ∀ J, N ≤ J →
      (B.mesh J).WholeMapAffine (host J) ∧ ((B.mesh J).T (host J)).cell ⊆ K) :
    AffineHostData B where
  referenceVertices := q
  referenceIndependent := q.ind
  referenceHull := affineBasisHull q
  referenceHull_eq := rfl
  onset := N
  compact := K
  compactness := hK
  inside := hKΩ
  host := fun J _ => host J
  affine := fun J hJ => (hhost J hJ).1
  hostInside := fun J hJ => (hhost J hJ).2
  chart := fun J hJ => AffineSimplexNormalization.basisEquiv q
    (AvailableHost.physicalBasis (B.mesh J) (host J) (hhost J hJ).1)
  chartImage := by
    intro J hJ
    rw [AffineSimplexNormalization.basisEquiv_image,
      AvailableHost.physicalBasis_hull]
  normalizedConstant := L
  positive := hL
  normalized := by
    intro J hJ x _ y _
    have hshape := B.shape J (host J)
    have hhull := AvailableHost.physicalBasis_hull (B.mesh J) (host J) (hhost J hJ).1
    have hn := hnormal (AvailableHost.physicalBasis (B.mesh J) (host J) (hhost J hJ).1)
      (by simpa only [hhull] using hshape.1)
      (by simpa only [hhull] using hshape.2) x y
    simpa only [hhull] using hn

/-- Uniform q and L are chosen from d and physical shape before Omega
or its supplied charts. Every field concerns the same selected cells. -/
theorem uniform_host_exists (hd : 2 ≤ d) (κ : ℝ) (hκ : 0 < κ) :
    ∃ q : Fin (d+1) → E d, AffineIndependent ℝ q ∧
      ∃ L : ℝ, 0 < L ∧ ∀ Ω : TopologicalSpace.Opens (E d),
        (Ω : Set (E d)).Nonempty → ∀ B : AffineInteriorFamily Ω κ,
          ∃ H : AffineHostData B, H.referenceVertices = q ∧ H.normalizedConstant ≤ L := by
  let q := AffineSimplexNormalization.referenceBasis d
  obtain ⟨L,hL,hnormal⟩ := AffineSimplexNormalization.exists_uniform_normalization
    (by omega : 0 < d) q κ hκ
  refine ⟨q,q.ind,L,hL,?_⟩
  intro Ω hne B
  obtain ⟨K,hK,hKΩ,N,host,hhost⟩ := eventually_compact_affine_hosts B hne
  exact ⟨hostData B q L hL hnormal K hK hKΩ N host hhost,rfl,le_rfl⟩

end RitzPk.Completion.Public.IntrinsicHost
