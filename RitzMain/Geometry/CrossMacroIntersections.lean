import RitzMain.Geometry.MacroGridComplex
import RitzMain.Geometry.SimplexFaceCut
import RitzMain.Geometry.GlobalVertexOrder

/-!
Actual cross-macro common-face intersections of the physical refined cells.

The macro bases are increasing for one rank and satisfy the original macro
common-vertex hull rule. Their shared ordered face embeddings are constructed.
Supporting-face cuts reduce the refined-cell intersection to two faces of the
same lower reference complex. No refined-cell gluing premise is supplied.
Empty macro intersections need no separate nonemptiness assumption.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

section VertexCuts
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d e : ℕ}

def verticesOnSet (p : AffineBasis (Fin (d + 1)) ℝ E) (F : Set E) : Finset E := by
  classical
  exact (basisCellVertices p).filter (fun x => x ∈ F)

@[simp] theorem coe_verticesOnSet (p : AffineBasis (Fin (d + 1)) ℝ E) (F : Set E) :
    (verticesOnSet p F : Set E) = range p ∩ F := by
  classical
  rw [verticesOnSet, Finset.coe_filter]
  change (basisCellVertices p : Set E) ∩ F = range p ∩ F
  rw [coe_basisCellVertices]

theorem verticesOnSet_subset (p : AffineBasis (Fin (d + 1)) ℝ E) (F : Set E) :
    verticesOnSet p F ⊆ basisCellVertices p := by
  classical
  exact Finset.filter_subset _ _

theorem verticesOnSet_mem (p : AffineBasis (Fin (d + 1)) ℝ E) (F : Set E)
    {x : E} (hx : x ∈ verticesOnSet p F) : x ∈ F := by
  change x ∈ (verticesOnSet p F : Set E) at hx
  rw [coe_verticesOnSet] at hx
  exact hx.2

theorem cell_cut_eq_convexHull_verticesOnSet
    (b : AffineBasis (Fin (d + 1)) ℝ E) (p : AffineBasis (Fin (e + 1)) ℝ E)
    (I : Set (Fin (d + 1))) (hp : range p ⊆ convexHull ℝ (range b)) :
    convexHull ℝ (range p) ∩ convexHull ℝ (b '' I) =
      convexHull ℝ (verticesOnSet p (convexHull ℝ (b '' I)) : Set E) := by
  rw [coe_verticesOnSet]
  exact convexHull_cell_inter_vertex_face b p I hp

end VertexCuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d e : ℕ}

/-- One globally consistent macro vertex order and the actual original macro
intersection rule imply the full refined-cell common-vertex hull identity. -/
theorem macroGridCellBasis_inter_of_ordered_macros
    (b : AffineBasis (Fin (d + 1)) ℝ E) (c : AffineBasis (Fin (e + 1)) ℝ E)
    (ρ : E → ℕ) (hb : StrictMono (ρ ∘ b)) (hc : StrictMono (ρ ∘ c))
    (hmacro : convexHull ℝ (range b) ∩ convexHull ℝ (range c) =
      convexHull ℝ (range b ∩ range c))
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (w : Fin e → Fin n)
    (σ : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin e))
    (hv : orderedCellAdmissible n hn v σ) (hw : orderedCellAdmissible n hn w τ) :
    convexHull ℝ (range (macroGridCellBasis b n hn v σ)) ∩
        convexHull ℝ (range (macroGridCellBasis c n hn w τ)) =
      convexHull ℝ (range (macroGridCellBasis b n hn v σ) ∩
        range (macroGridCellBasis c n hn w τ)) := by
  classical
  let p := macroGridCellBasis b n hn v σ
  let q := macroGridCellBasis c n hn w τ
  have hp : range p ⊆ convexHull ℝ (range b) :=
    macroGridCellBasis_vertices_subset_macro b n hn v σ hv
  have hq : range q ⊆ convexHull ℝ (range c) :=
    macroGridCellBasis_vertices_subset_macro c n hn w τ hw
  change convexHull ℝ (range p) ∩ convexHull ℝ (range q) =
    convexHull ℝ (range p ∩ range q)
  ext x
  constructor
  · rintro ⟨hxp, hxq⟩
    let F := convexHull ℝ (range b ∩ range c)
    have hxF : x ∈ F := by
      change x ∈ convexHull ℝ (range b ∩ range c)
      rw [← hmacro]
      exact ⟨convexHull_min hp (convex_convexHull ℝ _) hxp,
        convexHull_min hq (convex_convexHull ℝ _) hxq⟩
    have hcommon : (range b ∩ range c).Nonempty :=
      convexHull_nonempty_iff.mp ⟨x, hxF⟩
    obtain ⟨m, η, θ, hvertices, hηrange⟩ :=
      exists_shared_ordered_face_embeddings ρ b c hb hc hcommon
    have hθrange : range (fun i => c (θ i)) = range b ∩ range c := by
      calc
        _ = range (fun i => b (η i)) :=
          congrArg Set.range (funext (fun i => (hvertices i).symm))
        _ = _ := hηrange
    have hFη : F = convexHull ℝ (range (fun i => b (η i))) :=
      congrArg (convexHull ℝ) hηrange.symm
    have hFθ : F = convexHull ℝ (range (fun i => c (θ i))) :=
      congrArg (convexHull ℝ) hθrange.symm
    have hFb : F = convexHull ℝ (b '' range η) := by
      rw [← Set.range_comp' b η]
      exact hFη
    have hFc : F = convexHull ℝ (c '' range θ) := by
      rw [← Set.range_comp' c θ]
      exact hFθ
    let sp := verticesOnSet p F
    let sq := verticesOnSet q F
    have hpCut : convexHull ℝ (range p) ∩ F = convexHull ℝ (sp : Set E) := by
      dsimp only [sp]
      rw [hFb]
      exact cell_cut_eq_convexHull_verticesOnSet b p (range η) hp
    have hqCut : convexHull ℝ (range q) ∩ F = convexHull ℝ (sq : Set E) := by
      dsimp only [sq]
      rw [hFc]
      exact cell_cut_eq_convexHull_verticesOnSet c q (range θ) hq
    have hxsp : x ∈ convexHull ℝ (sp : Set E) := by rw [← hpCut]; exact ⟨hxp, hxF⟩
    have hxsq : x ∈ convexHull ℝ (sq : Set E) := by rw [← hqCut]; exact ⟨hxq, hxF⟩
    have hspne : sp.Nonempty := convexHull_nonempty_iff.mp ⟨x, hxsp⟩
    have hsqne : sq.Nonempty := convexHull_nonempty_iff.mp ⟨x, hxsq⟩
    have hspface : sp ∈ (macroGridComplex b n hn).faces :=
      _root_.Geometry.SimplicialComplex.down_closed
        (macroGridCellBasis_cell_mem_faces b n hn v σ hv) (verticesOnSet_subset p F) hspne
    have hsqface : sq ∈ (macroGridComplex c n hn).faces :=
      _root_.Geometry.SimplicialComplex.down_closed
        (macroGridCellBasis_cell_mem_faces c n hn w τ hw) (verticesOnSet_subset q F) hsqne
    have hspon : ∀ y ∈ sp, y ∈ convexHull ℝ (range (fun i => b (η i))) := by
      intro y hy
      rw [← hFη]
      exact verticesOnSet_mem p F hy
    have hsqon : ∀ y ∈ sq, y ∈ convexHull ℝ (range (fun i => c (θ i))) := by
      intro y hy
      rw [← hFθ]
      exact verticesOnSet_mem q F hy
    obtain ⟨s, hs, hsp⟩ := (macroReferenceMap_faces_on_convexHull_iff b η n hn sp).mp
      ⟨(macroGridComplex_mem_faces b n hn sp).mp hspface, hspon⟩
    obtain ⟨t, ht, hsq⟩ := (macroReferenceMap_faces_on_convexHull_iff c θ n hn sq).mp
      ⟨(macroGridComplex_mem_faces c n hn sq).mp hsqface, hsqon⟩
    let g := (macroReferenceMap b).comp (orderedFaceAffine η)
    have hg : Function.Injective g :=
      (macroReferenceMap_injective b).comp (orderedFaceAffine_injective η)
    have hchart : g = (macroReferenceMap c).comp (orderedFaceAffine θ) :=
      macroReferenceMap_face_charts_eq b c η θ hvertices
    have hspg : sp = s.image g := hsp
    have hsqg : sq = t.image g := by rw [hchart]; exact hsq
    have hglue : convexHull ℝ (sp : Set E) ∩ convexHull ℝ (sq : Set E) =
        convexHull ℝ ((sp : Set E) ∩ (sq : Set E)) := by
      rw [hspg, hsqg, Finset.coe_image, Finset.coe_image]
      exact affineMap_image_convexHull_inter g hg (s : Set (Fin m → ℝ))
        (t : Set (Fin m → ℝ))
        ((orderedGridReferenceComplex (d := m) n hn).convexHull_inter_convexHull hs ht)
    have hxCut : x ∈ convexHull ℝ ((sp : Set E) ∩ (sq : Set E)) := by
      rw [← hglue]
      exact ⟨hxsp, hxsq⟩
    apply convexHull_mono ?_ hxCut
    intro y hy
    have hyp : y ∈ (verticesOnSet p F : Set E) := hy.1
    have hyq : y ∈ (verticesOnSet q F : Set E) := hy.2
    rw [coe_verticesOnSet] at hyp hyq
    exact ⟨hyp.1, hyq.1⟩
  · intro hx
    exact ⟨convexHull_mono Set.inter_subset_left hx, convexHull_mono Set.inter_subset_right hx⟩

end
end RitzMain.Geometry.OrderedRefinement
