import RitzPk.Seeds.PlanarPositiveGeometry
import RitzPk.Geometry.ActualFacetLinks

/-! Exact finite graph of the eighteen literal planar triangles. The
combinatorial calculation is independent of parameters and is checked by
kernel-reducible finite decisions. The physical lift uses actual cell
hulls and actual interior facet centroids, not merely equal labels. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PlanarGeometry
open RitzMain.Analysis.Sobolev Set
open scoped Classical

def faceLabels (i : Fin 18) : Finset (Fin 14) := Finset.univ.image (frameFaces i)
def frameAdjacent (i j : Fin 18) : Prop := (faceLabels i ∩ faceLabels j).card = 2

instance (i j : Fin 18) : Decidable (frameAdjacent i j) := by unfold frameAdjacent; infer_instance

theorem frameAdjacent_symm : Symmetric frameAdjacent := by
  intro i j h; unfold frameAdjacent at *; rwa [Finset.inter_comm]

/-- Every triangle has three distinct abstract vertex labels. -/
theorem frameFace_card (i : Fin 18) : (faceLabels i).card = 3 := by
  fin_cases i <;> decide

theorem frameAdjacent_ne {i j : Fin 18} (h : frameAdjacent i j) : i ≠ j := by
  rintro rfl; unfold frameAdjacent at h; rw [Finset.inter_self,frameFace_card] at h; omega

/-- The following spanning tree is read from whole-edge incidence, not
point contact. The root can be changed without redoing this finite proof. -/
theorem frame_graph_from_zero (j : Fin 18) : Relation.ReflTransGen frameAdjacent 0 j := by
  have h0 : Relation.ReflTransGen frameAdjacent 0 0 := .refl
  have h1 := h0.tail (show frameAdjacent 0 1 by decide)
  have h9 := h0.tail (show frameAdjacent 0 9 by decide)
  have h2 := h1.tail (show frameAdjacent 1 2 by decide)
  have h8 := h9.tail (show frameAdjacent 9 8 by decide)
  have h4 := h2.tail (show frameAdjacent 2 4 by decide)
  have h7 := h8.tail (show frameAdjacent 8 7 by decide)
  have h3 := h4.tail (show frameAdjacent 4 3 by decide)
  have h10 := h4.tail (show frameAdjacent 4 10 by decide)
  have h6 := h7.tail (show frameAdjacent 7 6 by decide)
  have h17 := h3.tail (show frameAdjacent 3 17 by decide)
  have h15 := h10.tail (show frameAdjacent 10 15 by decide)
  have h5 := h6.tail (show frameAdjacent 6 5 by decide)
  have h11 := h6.tail (show frameAdjacent 6 11 by decide)
  have h16 := h17.tail (show frameAdjacent 17 16 by decide)
  have h14 := h15.tail (show frameAdjacent 15 14 by decide)
  have h13 := h5.tail (show frameAdjacent 5 13 by decide)
  have h12 := h11.tail (show frameAdjacent 11 12 by decide)
  fin_cases j <;> assumption

theorem frame_graph_connected : ∀ i j, Relation.ReflTransGen frameAdjacent i j :=
  reflTransGen_of_symmetric_root frameAdjacent frameAdjacent_symm 0 frame_graph_from_zero

/-- A physical realization of the literal triangle table has exactly
these cells. For each shared edge the physical producer supplies full
bases ordered by the common edge and proves its centroid belongs to the
actual open frame. The local prism and all graph reachability are then
constructed, not assumed. The positive-determinant proof by itself does
not provide this realization. -/
theorem actual_frame_graph (G : PhysicalFrameGeometry 2)
    (label : Fin 18 ≃ G.Cell)
    (hreal : ∀ i j, frameAdjacent i j →
      ∃ (B B' : AffineBasis (Option (Fin 2)) ℝ (E 2)),
        G.cells (label i) = convexHull ℝ (range B) ∧
        G.cells (label j) = convexHull ℝ (range B') ∧
        (∀ s, B (some s) = B' (some s)) ∧
        Finset.univ.centroid ℝ (fun s : Fin 2 => B (some s)) ∈ G.frame)
    (hdisj : Pairwise (fun i j : G.Cell => Disjoint (interior (G.cells i)) (interior (G.cells j)))) :
    ∀ i j : G.Cell, Relation.ReflTransGen (InteriorFacetLink G.frame G.cells) i j := by
  have hlink (i j : Fin 18) (h : frameAdjacent i j) : InteriorFacetLink G.frame G.cells (label i) (label j) := by
    obtain ⟨B,B',hi,hj,he,hcent⟩ := hreal i j h
    have hij := label.injective.ne (frameAdjacent_ne h)
    exact interiorFacetLink_of_shared_bases G.frame G.cells _ _ hij B B' hi hj he (hdisj hij) hcent
  have hpath (i j : Fin 18) : Relation.ReflTransGen (InteriorFacetLink G.frame G.cells) (label i) (label j) := by
    have h := frame_graph_connected i j
    induction h with
    | refl => exact .refl
    | tail h₀ h₁ ih => exact ih.tail (hlink _ _ h₁)
  intro i j
  simpa using hpath (label.symm i) (label.symm j)

end RitzPk.PlanarGeometry
