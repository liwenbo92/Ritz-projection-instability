import RitzPk.RouteV9Roof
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

attribute [local instance] ord
open Geometry.Staircase

open Refinement
variable {P₀ : BoundaryPresentation D q} {f : E (n+1) → E (n+1)}

def Glue (P₀ : BoundaryPresentation D q) (L : Layer D O' M m) (f : E (n+1) → E (n+1)) :=
  ∀ i x, x ∈ frontier (O' : Set (E (n+1))) → f x ∈ refFace P₀ i →
    L.chart (x,0) = (P₀.extension i).map (f x)

theorem patch (S : L.Start A) (h : Cuts P₀ M f) (g : Glue P₀ L f)
    (a : Fin P₀.count) (s : Full P₀ M f a) :
    ∃ (i : Fin A.n) (t : Finset (Fin (n+1+1))) (b : E (n+1) →ᵃ[ℝ] E (n+1)),
      t.card = n+1 ∧ b '' A.fixed.mesh.referenceFace i t = f '' hull s.val.val ∧
      EqOn (A.fixed.mesh.T i).forward ((P₀.extension a).map ∘ b)
        (A.fixed.mesh.referenceFace i t) := by
  obtain ⟨i,t,ht,hi⟩ := top S s.val.property.1 s.property s.val.property.2.1
  obtain ⟨c,hc⟩ := h.linear _ s.val.property.1
  refine ⟨i,t,c.comp (Foot.projection A i),ht,?_,?_⟩
  · change (c ∘ Prod.fst ∘ (A.chart i).A) '' _ = _
    rw [Set.image_comp,Set.image_comp,hi,Set.image_congr hc]
    have eq : Prod.fst '' roof '' hull s.val.val = hull s.val.val := by
      rw [← Set.image_comp,show (Prod.fst ∘ (roof (d:=n+1))) = id from rfl,Set.image_id]
    rw [eq]
  intro x hx
  obtain ⟨y,hy,hxy⟩ := (show (A.chart i).A x ∈ roof '' hull s.val.val by
    rw [← hi]; exact mem_image_of_mem _ hx)
  have hb := s.val.property.2.1 hy
  have hf := g a y hb (s.val.property.2.2 (mem_image_of_mem _ hy))
  refine ((A.chart i).agrees (FixedChart.referenceFace_subset A.fixed.mesh i t hx)).trans ?_
  change L.G ((A.chart i).A x) = (P₀.extension a).map (c ((A.chart i).A x).1)
  rw [← hxy]
  change L.G (y,0) = (P₀.extension a).map (c y)
  rw [L.eq (show (y,(0:ℝ)) ∈ L.band from ⟨hb,neg_nonpos.mpr L.pos.le,le_rfl⟩),hf,hc hy]

theorem trace (hd : 2 ≤ n+1) (S : L.Start A) (h : Cuts P₀ M f) (g : Glue P₀ L f) :
    Nonempty (BoundaryTraceRefinement P₀ A.fixed) := by
  have ne (a : Fin P₀.count) : Nonempty (Full P₀ M f a) := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (P₀.face a).card by rw [P₀.facet]; omega)
    have hx : P₀.realization.mesh.vertices (P₀.cell a) j ∈ refFace P₀ a :=
      subset_convexHull ℝ _ (mem_image_of_mem _ hj)
    obtain ⟨s,_⟩ := mem_iUnion.mp (full_cover hd h a hx)
    exact ⟨s⟩
  let e := fun a => (Fintype.equivFin (Full P₀ M f a)).symm
  choose i t b ht hi he using fun a j => patch S h g a (e a j)
  refine ⟨⟨_,fun a => Fintype.card_pos_iff.mpr (ne a),i,t,ht,b,?_,he,?_⟩⟩
  · intro a j
    rw [hi]
    exact (e a j).val.property.2.2
  intro a
  have eq (j) : A.fixed.mesh.physicalFace (i a j) (t a j) =
      (P₀.extension a).map '' (f '' hull (e a j).val.val) := by
    unfold MappedMesh.physicalFace
    rw [Set.image_congr (he a j),Set.image_comp,hi]
  simp_rw [eq]
  change _ = (P₀.realization.mesh.T (P₀.cell a)).forward '' refFace P₀ a
  unfold refFace
  rw [← Set.image_congr (P₀.extension a).agrees,← Set.image_iUnion]
  congr 1
  refine Subset.antisymm (iUnion_subset fun j => (e a j).val.property.2.2) ?_
  intro x hx
  obtain ⟨s,hs⟩ := mem_iUnion.mp (full_cover hd h a hx)
  exact mem_iUnion.mpr ⟨(e a).symm s,by simpa using hs⟩

end Route
end RitzPk.FitV9.Tube.Fold
end
