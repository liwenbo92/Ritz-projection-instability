import RitzPk.Completion.Public.AvailableHostMixedFaces
import RitzPk.Completion.Public.OneHostInterface

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.EnclosedSeed.AvailableHostFilling
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Metric
open Public Public.AvailableHost
open scoped Classical

variable {n k : ℕ} {S : EnclosedSeed (n+1) k} {hk : 0<k} {I : S.CanonicalInputs hk}
  {D : TopologicalSpace.Opens (E (n+1))} {M : MappedMesh D} {host : Fin M.n}
  {haffine : M.WholeMapAffine host} {center : E (n+1)} {ρ a b κ : ℝ}
  {hρ : 0<ρ} {N : ℕ} {hH : 0<Metric.diam (M.T host).cell}
  (F : S.AvailableHostFilling hk I M host haffine center ρ a b κ hρ N hH)

/-- The unchanged original record, filled from actual geometry. All old
face hypotheses are already present in the supplied available-host data. -/
def replacement (hd : 2≤n+1) (hface : M.FaceToFace) (hcompat : M.CompatibleMaps)
    (hboundary : M.BoundaryFitted) (J : ℕ) : OneHostReplacement M where
  host := host
  mesh := F.mappedMesh J
  parent := mixedParent M host (F.mesh J) haffine
  reference := mixedReference M host (F.mesh J) haffine
  referenceInto := mixedReference_into M host (F.mesh J) haffine
  unchanged := mixedUnchanged M host (F.mesh J) haffine
  everyExterior := mixedEveryExterior M host (F.mesh J) haffine
  noExtraExterior := mixedNoExtraExterior M host (F.mesh J) haffine
  wholeOuterFacets := F.mappedMesh_wholeOuterFacets (by omega) J
  faceToFace := mixedFaceToFace M host (F.mesh J) haffine hface hcompat (F.outer J)
  compatible := mixedCompatibleMaps M host (F.mesh J) haffine hface hcompat (F.outer J)
  boundary := F.mappedMesh_boundary hboundary J
  maximumUpper := mixedMaximum_upper M host (F.mesh J) haffine
  maximumLower := by
    rw [F.mappedMesh_maximum_eq hd J]
    have hnonneg : 0≤M.maxDiameter :=
      (Metric.diam_nonneg : 0≤Metric.diam (M.T host).cell).trans
        (le_csSup M.diameterValues_finite.bddAbove ⟨host,rfl⟩)
    linarith
  minimumUpper := F.mappedMesh_minimum_upper J

@[simp] theorem replacement_host (hd : 2≤n+1) (hface : M.FaceToFace)
    (hcompat : M.CompatibleMaps) (hboundary : M.BoundaryFitted) (J : ℕ) :
    (F.replacement hd hface hcompat hboundary J).host=host := rfl

@[simp] theorem replacement_mesh (hd : 2≤n+1) (hface : M.FaceToFace)
    (hcompat : M.CompatibleMaps) (hboundary : M.BoundaryFitted) (J : ℕ) :
    (F.replacement hd hface hcompat hboundary J).mesh=F.mappedMesh J := rfl

end RitzPk.Completion.EnclosedSeed.AvailableHostFilling
