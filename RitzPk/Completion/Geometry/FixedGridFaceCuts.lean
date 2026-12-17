import RitzPk.Completion.Geometry.FixedReferenceGrid
import RitzMain.Geometry.CrossMacroIntersections

/-!
# Exact common-face cuts under an original affine face identification

The two ambient reference simplices need not coincide. Their original
face identification need not be invertible on the ambient space. The
shared ordered lower-face charts reduce both cuts to faces of the same
preserved reference grid. This yields actual subfaces and the restriction
of the original affine map, including all lower-dimensional contacts.
No physical affine geometry is imposed on a nonlinear mapped cell.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedGrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.AffineInterpolation Set
open scoped Classical

variable {d m : ℕ}
local instance (priority := high) decEqFixedFaceCut : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)
set_option maxHeartbeats 700000

/-- Equality on the selected vertices gives equality on the whole
lower coordinate space, even if A has no ambient inverse. -/
theorem affine_face_charts_eq
    (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (η θ : Fin (m+1) ↪o Fin (d+1)) (A : E d →ᵃ[ℝ] E d)
    (hvertices : ∀ a, A (b (η a)) = c (θ a)) :
    A.comp ((macroReferenceMap b).comp (orderedFaceAffine η)) =
      (macroReferenceMap c).comp (orderedFaceAffine θ) := by
  rw [macroReferenceMap_comp_orderedFaceAffine c θ]
  apply nodal_unique
  intro a
  simp only [AffineMap.comp_apply, chainBasis_apply,
    orderedFaceAffine_chainVertex, macroReferenceMap_chainVertex]
  exact hvertices a

theorem affine_face_image
    (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (η θ : Fin (m+1) ↪o Fin (d+1)) (A : E d →ᵃ[ℝ] E d)
    (hvertices : ∀ a, A (b (η a)) = c (θ a)) :
    A '' convexHull ℝ (range (fun a => b (η a))) =
      convexHull ℝ (range (fun a => c (θ a))) := by
  rw [A.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (hvertices a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨b (η a), mem_range_self a, hvertices a⟩

/-- Pulling a finite set of actual simplex vertices back to its literal
vertex labels produces an exact face, including the empty face. -/
theorem vertex_labels (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (s : Finset (E d)) (hs : (s : Set (E d)) ⊆ range b) :
    ∃ u : Finset (Fin (d+1)), b '' (u : Set (Fin (d+1))) = (s : Set (E d)) := by
  let u := Finset.univ.filter (fun i => b i ∈ s)
  refine ⟨u, ?_⟩
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    obtain ⟨i, rfl⟩ := hs hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩, rfl⟩

/-- The nonempty cut of two fine cells across a complete ordered old
face is a genuine vertex subface on both sides. The actual A restricts
to a bijection of those subfaces. Only original face data and actual
grid-face membership enter the hypotheses. -/
theorem compatible_cut_faces
    (b c p q : AffineBasis (Fin (d+1)) ℝ (E d))
    (η θ : Fin (m+1) ↪o Fin (d+1))
    (N : ℕ) (hN : 0 < N) (A : E d →ᵃ[ℝ] E d)
    (hvertices : ∀ a, A (b (η a)) = c (θ a))
    (hAinj : InjOn A (convexHull ℝ (range (fun a => b (η a)))))
    (hp : range p ⊆ convexHull ℝ (range b))
    (hq : range q ⊆ convexHull ℝ (range c))
    (hpface : basisCellVertices p ∈ (macroGridComplex b N hN).faces)
    (hqface : basisCellVertices q ∈ (macroGridComplex c N hN).faces)
    (hne : {x | x ∈ convexHull ℝ (range p) ∧
      x ∈ convexHull ℝ (range (fun a => b (η a))) ∧
      A x ∈ convexHull ℝ (range q)}.Nonempty) :
    ∃ s t : Finset (Fin (d+1)),
      {x | x ∈ convexHull ℝ (range p) ∧
        x ∈ convexHull ℝ (range (fun a => b (η a))) ∧
        A x ∈ convexHull ℝ (range q)} = convexHull ℝ (p '' (s : Set (Fin (d+1)))) ∧
      convexHull ℝ (p '' (s : Set (Fin (d+1)))) ⊆
        convexHull ℝ (range (fun a => b (η a))) ∧
      BijOn A (convexHull ℝ (p '' (s : Set (Fin (d+1)))))
        (convexHull ℝ (q '' (t : Set (Fin (d+1))))) := by
  let Fb := convexHull ℝ (range (fun a => b (η a)))
  let Fc := convexHull ℝ (range (fun a => c (θ a)))
  let sp := verticesOnSet p Fb
  let sq := verticesOnSet q Fc
  let g := (macroReferenceMap b).comp (orderedFaceAffine η)
  let h := (macroReferenceMap c).comp (orderedFaceAffine θ)
  have hg : Function.Injective g :=
    (macroReferenceMap_injective b).comp (orderedFaceAffine_injective η)
  have hh : Function.Injective h :=
    (macroReferenceMap_injective c).comp (orderedFaceAffine_injective θ)
  have hchart : A.comp g = h := affine_face_charts_eq b c η θ A hvertices
  have hAF : A '' Fb = Fc := affine_face_image b c η θ A hvertices
  have hpCut : convexHull ℝ (range p) ∩ Fb = convexHull ℝ (sp : Set (E d)) := by
    unfold sp Fb
    rw [Set.range_comp' b η]
    exact cell_cut_eq_convexHull_verticesOnSet b p (range η) hp
  have hqCut : convexHull ℝ (range q) ∩ Fc = convexHull ℝ (sq : Set (E d)) := by
    unfold sq Fc
    rw [Set.range_comp' c θ]
    exact cell_cut_eq_convexHull_verticesOnSet c q (range θ) hq
  obtain ⟨x, hxp, hxF, hxq⟩ := hne
  have hxFc : A x ∈ Fc := hAF ▸ mem_image_of_mem A hxF
  have hspne : sp.Nonempty := Finset.coe_nonempty.mp <| (convexHull_nonempty_iff (𝕜 := ℝ)).mp
    ⟨x, by rw [← hpCut]; exact ⟨hxp, hxF⟩⟩
  have hsqne : sq.Nonempty := Finset.coe_nonempty.mp <| (convexHull_nonempty_iff (𝕜 := ℝ)).mp
    ⟨A x, by rw [← hqCut]; exact ⟨hxq, hxFc⟩⟩
  have hspface : sp ∈ (macroGridComplex b N hN).faces :=
    _root_.Geometry.SimplicialComplex.down_closed hpface (verticesOnSet_subset p Fb) hspne
  have hsqface : sq ∈ (macroGridComplex c N hN).faces :=
    _root_.Geometry.SimplicialComplex.down_closed hqface (verticesOnSet_subset q Fc) hsqne
  obtain ⟨u, hu, hsp⟩ := (macroReferenceMap_faces_on_convexHull_iff b η N hN sp).mp
    ⟨(macroGridComplex_mem_faces b N hN sp).mp hspface,
      fun y hy => verticesOnSet_mem p Fb hy⟩
  obtain ⟨v, hv, hsq⟩ := (macroReferenceMap_faces_on_convexHull_iff c θ N hN sq).mp
    ⟨(macroGridComplex_mem_faces c N hN sq).mp hsqface,
      fun y hy => verticesOnSet_mem q Fc hy⟩
  have hspHull : convexHull ℝ (sp : Set (E d)) = g '' convexHull ℝ (u : Set (Fin m → ℝ)) := by
    rw [hsp, Finset.coe_image, g.image_convexHull]
  have hsqHull : convexHull ℝ (sq : Set (E d)) = h '' convexHull ℝ (v : Set (Fin m → ℝ)) := by
    rw [hsq, Finset.coe_image, h.image_convexHull]
  let U := (u ∩ v).image g
  let V := (u ∩ v).image h
  have hUsp : U ⊆ sp := by
    rw [hsp]
    exact Finset.image_subset_image Finset.inter_subset_left
  have hVsq : V ⊆ sq := by
    rw [hsq]
    exact Finset.image_subset_image Finset.inter_subset_right
  have hUr : (U : Set (E d)) ⊆ range p := by
    intro y hy
    have hy' : y ∈ (sp : Set (E d)) := hUsp hy
    rw [coe_verticesOnSet] at hy'
    exact hy'.1
  have hVr : (V : Set (E d)) ⊆ range q := by
    intro y hy
    have hy' : y ∈ (sq : Set (E d)) := hVsq hy
    rw [coe_verticesOnSet] at hy'
    exact hy'.1
  have hUface : convexHull ℝ (U : Set (E d)) ⊆ Fb := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro y hy
    exact verticesOnSet_mem p Fb (hUsp hy)
  have hUv : convexHull ℝ (U : Set (E d)) =
      g '' (convexHull ℝ (u : Set (Fin m → ℝ)) ∩
        convexHull ℝ (v : Set (Fin m → ℝ))) := by
    dsimp only [U]
    rw [Finset.coe_image, ← g.image_convexHull,
      (orderedGridReferenceComplex (d := m) N hN).convexHull_inter_convexHull hu hv,
      ← Finset.coe_inter]
  have hCut : {y | y ∈ convexHull ℝ (range p) ∧ y ∈ Fb ∧
      A y ∈ convexHull ℝ (range q)} = convexHull ℝ (U : Set (E d)) := by
    rw [hUv]
    ext y
    constructor
    · rintro ⟨hyp, hyF, hyq⟩
      have hys : y ∈ convexHull ℝ (sp : Set (E d)) := hpCut ▸ ⟨hyp, hyF⟩
      have hyt : A y ∈ convexHull ℝ (sq : Set (E d)) :=
        hqCut ▸ ⟨hyq, hAF ▸ mem_image_of_mem A hyF⟩
      rw [hspHull] at hys
      rw [hsqHull] at hyt
      obtain ⟨z, hzu, rfl⟩ := hys
      obtain ⟨w, hwv, hw⟩ := hyt
      have hwz : w = z := hh (hw.trans (congrArg (fun f => f z) hchart))
      exact ⟨z, ⟨hzu, hwz ▸ hwv⟩, rfl⟩
    · rintro ⟨z, ⟨hzu, hzv⟩, rfl⟩
      have hzsp : g z ∈ convexHull ℝ (sp : Set (E d)) :=
        hspHull.symm ▸ mem_image_of_mem g hzu
      have hzsq : h z ∈ convexHull ℝ (sq : Set (E d)) :=
        hsqHull.symm ▸ mem_image_of_mem h hzv
      rw [← hpCut] at hzsp
      rw [← hqCut] at hzsq
      refine ⟨hzsp.1, hzsp.2, ?_⟩
      have he : A (g z) = h z := congrArg (fun f => f z) hchart
      exact he.symm ▸ hzsq.1
  have hAUV : A '' convexHull ℝ (U : Set (E d)) =
      convexHull ℝ (V : Set (E d)) := by
    rw [A.image_convexHull]
    congr 1
    change A '' ((u ∩ v).image g : Set (E d)) = ((u ∩ v).image h : Set (E d))
    rw [Finset.coe_image, Finset.coe_image, image_image]
    have he : (A : E d → E d) ∘ g = h :=
      funext (fun z => congrArg (fun f => f z) hchart)
    exact congrArg (fun w => w '' (↑(u ∩ v) : Set (Fin m → ℝ))) he
  obtain ⟨s, hs⟩ := vertex_labels p U hUr
  obtain ⟨t, ht⟩ := vertex_labels q V hVr
  refine ⟨s, t, ?_, ?_, ?_⟩
  · simpa only [hs] using hCut
  · simpa only [hs] using hUface
  · rw [hs, ht]
    refine ⟨?_, hAinj.mono hUface, ?_⟩
    · intro y hy
      rw [← hAUV]
      exact mem_image_of_mem A hy
    · intro y hy
      rw [← hAUV] at hy
      exact hy

end RitzPk.Completion.Geometry.FixedGrid
