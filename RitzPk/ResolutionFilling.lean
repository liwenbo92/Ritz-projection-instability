import RitzPk.ResolutionCollar
import RitzPk.Completion.Public.SuppliedNormalizedConstruction
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Resolution-dependent completion in a strict core of a normalized host

The input is any legal canonical test. Its two scalar parameters h and s
need not be drawn from a fixed geometric progression. Positive padding
retains the free-trace bound and the entire outer boundary template.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal

variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

local instance (priority := high) decEqResolution : DecidableEq (E d) :=
  fun a b => Classical.propDecidable (a=b)

abbrev Input (Q : TopologicalSpace.Opens (E d)) (k : ℕ) (b : CanonicalHostBounds) (h s : ℝ) :=
  CanonicalHostInput Q k h s b.s₀ b.Cm b.Cz b.Cw b.Cr b.κ

theorem floor {a δ c h s u v s₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hh : 0 < h) (hh1 : h ≤ 1) (hs : 0 < s₀) (hs' : s₀ ≤ s)
    (hu : c*h^3/s ≤ u) (hv : min (δ*u) a ≤ v) :
    min (δ*c) (a*s₀) * h^3 / s ≤ v := by
  have hp : 0 < s := hs.trans_le hs'
  apply le_trans _ hv
  apply le_min
  · calc
      _ ≤ δ*c*h^3/s := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hp.le
      _ = δ*(c*h^3/s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu hδ.le
  · apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ a*s₀*h^3 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ a*s₀ := mul_le_of_le_one_right (mul_nonneg ha.le hs.le) (pow_le_one₀ hh.le hh1)
      _ ≤ a*s := mul_le_mul_of_nonneg_left hs' ha.le

theorem filling (hd : 2 ≤ d) (hk : 1 ≤ k) (q : AffineBasis (Fin (d+1)) ℝ (E d))
    (B₀ : BoundaryFittedMesh Q) (hQ : (Q : Set (E d)) = interior (affineBasisHull q))
    (b : CanonicalHostBounds) (L : ℝ) (hL : 1 ≤ L) :
    ∃ m C κF a : ℝ, 0 < m ∧ 0 < C ∧ 0 < κF ∧ 0 < a ∧
      ∀ (H : OuterHostClass Q B₀ L) (h s : ℝ) (I : Input Q k b h s),
        I.boundaryTemplate = B₀ →
      ∃ F : BoundaryFittedMesh H.host.refDomain,
        simplexBoundaryComplex q ≤ F.complex ∧ m*h^3/s ≤ F.minDiameter ∧ F.ShapeBound κF ∧
        (∀ t : simplicialTopCells F.complex,
          ¬simplicialTopCellHull F.complex t ⊆ (H.host.refDomain : Set (E d)) →
          a ≤ diam (simplicialTopCellHull F.complex t)) ∧
        ∃ Z : PositiveStageCertificate
            ((Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior).pkStage k)
            H.host.chart.cell (s/4) C,
          ‖H01_gradient H.host.U (H01_test H.host.U Z.input)‖ ≤ C*s/h ∧
          ∀ v : FreeMappedProbe
            (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
            (fun _ => k), freeMappedSup v ≠ ⊤ →
              |freeMappedPair v (Z.dual.val : H01 H.host.U)| ≤ C*(freeMappedSup v).toReal := by
  obtain ⟨p,hpQ⟩ := affineBasisHull_interior_nonempty q
  have hp : p ∈ (Q : Set (E d)) := hQ.symm ▸ hpQ
  let δ : ℝ := 1/2
  have hδ : 0 < δ := by norm_num [δ]
  have hδ1 : δ < 1 := by norm_num [δ]
  have hLδ : 1 ≤ L/δ := (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using hδ1.le.trans hL)
  obtain ⟨a,κC,ha,hκC,hfill⟩ := unsplit (by omega : 0 < d)
    q B₀ hQ p hp hδ hδ1
  obtain ⟨c,C,κR,κP,hc,hC,hκR,_,hpadded⟩ :=
    exists_padded_host_completion hd k hk Q B₀ b (L/δ) hLδ
  refine ⟨min (δ*c) (a*b.s₀),C,max κR κC,a,lt_min (mul_pos hδ hc) (mul_pos ha b.s₀_pos),
    hC,hκR.trans_le (le_max_left _ _),ha,?_⟩
  intro H h s I hi
  let Hc := H.strictSignedHost p hp δ hδ hδ1
  obtain ⟨P⟩ := hpadded Hc h s I hi
  rcases H with ⟨⟨U,D,B,T,V,hV,hT,hD,hU,ℓ,hℓ,hBi⟩,hRef,hMesh,hQH,hUH,hFH,hHL⟩
  change D = Q at hRef
  subst D
  let H : NormalizedHost d := ⟨U,Q,B,T,V,hV,hT,hD,hU,ℓ,hℓ,hBi⟩
  have hMeshEq : H.referenceMesh=B₀ := eq_of_heq hMesh
  have hpH : p∈interior H.chart.refCell := hQH ▸ hp
  have htrace : traceFaceSets P.signed.sub.refMesh (frontier (H.refDomain:Set (E d)))=
      traceFaceSets (B₀) (frontier (H.refDomain:Set (E d))) := by
    have he := P.signed.sub.boundarySame
    change traceFaceSets P.signed.sub.refMesh (frontier (H.refDomain:Set (E d)))=
      traceFaceSets H.referenceMesh (frontier (H.refDomain:Set (E d))) at he
    simpa only [hMeshEq] using he
  obtain ⟨F,hboundary,hcore,hexterior,hgeometry⟩ := hfill P.signed.sub.refMesh htrace
  have hgeom := hgeometry κR P.signed.shapeRef
  obtain ⟨Z,hZE,hZR⟩ := positive_transition_from_core H hQH hUH hFH p hpH δ hδ hδ1
    _ _ c C κR κP hC.le P F hcore (fun t ht => (hexterior t ht).imp_right And.left)
  refine ⟨F,hboundary,floor ha hδ I.hPos I.hLeOne b.s₀_pos I.signalLower P.signed.minReference hgeom.1,
    hgeom.2,?_,Z,hZE,hZR⟩
  intro t hnot
  rcases hexterior _ t.property.1 with ⟨u,hu,he⟩ | htr
  · apply False.elim
    apply hnot
    change convexHull ℝ (t.val : Set (E d)) ⊆ (H.refDomain : Set (E d))
    rw [he,convexHull_finset_affineImage,hQH]
    apply Set.Subset.trans _ (Host.innerHomothety_inside H hpH hδ hδ1)
    apply image_mono
    rw [H.refEq]
    exact (P.signed.sub.refMesh.complex.convexHull_subset_space hu).trans
      P.signed.sub.refMesh.carrier_eq.subset
  · exact htr.2 t.property.2

end RitzPk.Resolution
