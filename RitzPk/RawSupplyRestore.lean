import RitzPk.RawSupplyRepresentatives

/-!
# Literal exterior records after changing polynomial representatives

A replacement on polynomial extensions can give back each original
exterior record, including any irrelevant off-reference values. The
actual closed-cell maps, trial stage and Ritz operators stay fixed.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply.ForwardRep
open RitzMain.Analysis.Sobolev Completion Completion.Public Set MeasureTheory Metric
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D}
  (P : ForwardRep M) (R : OneHostReplacement P.mesh)

/-- The old and new maps agree on the entire closed cell, even though
the exterior values of the supplied map can be arbitrary. -/
def restore : ForwardRep R.mesh where
  map j := if R.parent j = R.host then (R.mesh.T j).forward else (M.T (R.parent j)).forward
  agrees := by
    intro j
    split
    · exact fun _ _ => rfl
    · next h =>
        rw [R.noExtraExterior j h]
        exact (P.agrees _).symm

private theorem cell_ext {T U : MappedCell d} (hc : T.cell = U.cell)
    (hr : T.refCell = U.refCell) (hf : T.forward = U.forward) (hg : T.inverse = U.inverse) :
    T = U := by
  cases T
  cases U
  dsimp only at *
  subst_vars
  rfl

theorem restore_exterior (j : Fin R.mesh.n) (hj : R.parent j ≠ R.host) :
    (P.restore R).mesh.T j = M.T (R.parent j) := by
  have h := R.noExtraExterior j hj
  apply cell_ext
  · have h' := congrArg MappedCell.cell h
    exact h'
  · have h' := congrArg MappedCell.refCell h
    exact h'
  · exact if_neg hj
  · have h' := congrArg MappedCell.inverse h
    exact h'

theorem parent_eq (i : Fin M.n) (j : Fin R.mesh.n) (he : R.mesh.T j = P.mesh.T i) :
    R.parent j = i := by
  have hs : (M.T i).cell ⊆ (M.T (R.parent j)).cell := by
    intro x hx
    have hxj : x ∈ (R.mesh.T j).cell := by rw [he]; exact hx
    have hl := (R.mesh.T j).mapsInverse hxj
    have hx' := (M.T (R.parent j)).mapsForward (R.referenceInto j hl)
    have hx'' := (P.unchanged R j hl).symm.trans ((R.mesh.T j).rightInverse hxj)
    exact hx'' ▸ hx'
  by_contra hn
  have hzero : volume ((M.T (R.parent j)).cell ∩ (M.T i).cell) = 0 := M.aeDisjoint hn
  rw [inter_eq_self_of_subset_right hs] at hzero
  exact (Measure.measure_pos_of_nonempty_interior volume (M.interiorsNonempty i)).ne' hzero

/-- A literal one-host replacement of the supplied mesh. Its exterior
cells are equal as structures to their old records. -/
def originalReplacement : OneHostReplacement M where
  host := R.host
  mesh := (P.restore R).mesh
  parent := R.parent
  reference := R.reference
  referenceInto := R.referenceInto
  unchanged j := ((P.restore R).agrees j).trans (P.unchanged R j)
  everyExterior := by
    intro i hi
    obtain ⟨j,hj⟩ := R.everyExterior i hi
    have he := P.parent_eq R i j hj
    exact ⟨j,(P.restore_exterior R j (he ▸ hi)).trans (congrArg M.T he)⟩
  noExtraExterior := P.restore_exterior R
  wholeOuterFacets := by
    intro s hs
    obtain ⟨j,t,hj,he⟩ := R.wholeOuterFacets s hs
    exact ⟨j,t,hj,((P.restore R).face j t).trans (he.trans (P.face _ _))⟩
  faceToFace := (P.restore R).faceToFace R.faceToFace
  compatible := (P.restore R).compatible R.compatible
  boundary := (P.restore R).fitted R.boundary
  maximumUpper := R.maximumUpper
  maximumLower := R.maximumLower
  minimumUpper := R.minimumUpper

theorem replacement_stage (k : ℕ) :
    (P.originalReplacement R).mesh.pkStage k = R.mesh.pkStage k := rfl

theorem replacement_ritz (k : ℕ) (hd : 2 ≤ d) :
    ((P.originalReplacement R).mesh.pkStage k).ritz hd = (R.mesh.pkStage k).ritz hd := rfl

theorem replacement_ambientRitz (k : ℕ) (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (h : D ≤ Ω) : ((P.originalReplacement R).mesh.pkStage k).ambientRitz Ω h hd =
      (R.mesh.pkStage k).ambientRitz Ω h hd := rfl

theorem replacement_metric {L : ℝ} (h : R.mesh.MetricBounds L) :
    (P.originalReplacement R).mesh.MetricBounds L := by
  refine ⟨h.1,?_⟩
  intro i x hx y hy
  change diam _ / L * dist x y ≤
      dist ((P.restore R).map i x) ((P.restore R).map i y) ∧
    dist ((P.restore R).map i x) ((P.restore R).map i y) ≤ L * diam _ * dist x y
  rw [(P.restore R).agrees i hx,(P.restore R).agrees i hy]
  exact h.2 i x hx y hy

end RitzPk.RawSupply.ForwardRep
