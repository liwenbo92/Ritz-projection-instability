import RitzPk.RouteV9Cut
import RitzPk.Completion.Public.VolumeTraceRefinement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

open RitzPk.FitV9.Closed
namespace Route

open AffineExpressions Completion.HighDim.SourceRelative
variable {P : BoundaryPresentation Ω q} {B : Data Ω q N}

variable {M₀ : BoundaryFittedMesh O} {f : E d → E d}

def faces (P : BoundaryPresentation Ω q) (M₀ : BoundaryFittedMesh O) (f : E d → E d)
    (i : Fin P.count) : Set (Finset (E d)) :=
  {s | s ∈ M₀.complex.faces ∧ hull s ⊆ frontier (O : Set (E d)) ∧ f '' hull s ⊆ Refinement.refFace P i}

instance (i : Fin P.count) : Fintype (faces P M₀ f i) :=
  (show (faces P M₀ f i).Finite from M₀.finite_faces.subset (fun _ h => h.1)).fintype

abbrev Full (P : BoundaryPresentation Ω q) (M₀ : BoundaryFittedMesh O) (f : E d → E d)
    (i : Fin P.count) := {s : faces P M₀ f i // s.val.card = d}

theorem full_cover (hd : 2 ≤ d) (h : Cuts P M₀ f) (i : Fin P.count) :
    Refinement.refFace P i ⊆ ⋃ s : Full P M₀ f i, f '' hull s.val.val := by
  have closed (s : faces P M₀ f i) : IsClosed (f '' hull s.val) := by
    obtain ⟨a,ha⟩ := h.linear _ s.property.1
    rw [Set.image_congr ha]
    exact ((s.val.finite_toSet.isCompact_convexHull ℝ).image
      (Finish.smooth a (k:=1)).continuous).isClosed
  refine VolumeTrace.prune (convex_convexHull ℝ _)
    (isClosed_iUnion_of_finite (fun s : Full P M₀ f i => closed s.val))
    (fun s : faces P M₀ f i => f '' hull s.val) closed (fun s => s.property.2.2) ?_ ?_
  · intro u hu
    obtain ⟨s,hs,hb,hi,hx⟩ := h.onto i u hu
    exact mem_iUnion.mpr ⟨⟨s,hs,hb,hi⟩,hx⟩
  intro s hn he
  have hs := ResolvedDomain.boundary_face_card_le M₀ s.property.1 s.property.2.1
  have hp := P.facet i
  have hpar := (cut_reference_face_data P.realization.toRegularRealization.toFixedRealization
    (P.cell i) (P.face i) (Finset.card_pos.mp (by omega))).2.1
  change Module.finrank ℝ (vectorSpan ℝ (Refinement.refFace P i)) = (P.face i).card-1 at hpar
  obtain ⟨a,ha⟩ := h.linear _ s.property.1
  have hpos : 0 < s.val.card := by
    by_contra! hh
    simp [hull,Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)] at hn
  have hdim := finrank_vectorSpan_image_finset_le ℝ a s.val (n:=s.val.card-1) (by omega)
  change affineSpan ℝ (f '' hull s.val) = _ at he
  rw [Set.image_congr ha, hull, AffineMap.image_convexHull, affineSpan_convexHull] at he
  rw [Finset.coe_image,← direction_affineSpan,he,direction_affineSpan,hpar] at hdim
  exact fun x hx => mem_iUnion.mpr ⟨⟨s,by omega⟩,hx⟩

end Route
end RitzPk.FitV9.Tube.Fold
end
