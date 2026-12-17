import RitzPk.Completion.Geometry.HybridGrid
import RitzPk.Completion.Geometry.PersistentReferenceConformity

/-! The common-face proof of FixedGridFaceCuts needs a macro-grid
hypothesis only on those vertices which actually meet the cut. Derive
that weaker fact from the hybrid trace and retain the same lower chart.
The physical transition need not be an ambient equivalence. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PersistentReference.Hybrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set MeasureTheory
open FixedGrid (affine_face_image affine_face_charts_eq vertex_labels)
open scoped Classical

variable {d m : ℕ}
local instance (priority := high) decEqHybridFace : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

set_option maxHeartbeats 1800000 in
theorem compatible_cut_faces_of_trace
    (b c p q : AffineBasis (Fin (d+1)) ℝ (E d))
    (η θ : Fin (m+1) ↪o Fin (d+1))
    (N : ℕ) (hN : 0 < N) (A : E d →ᵃ[ℝ] E d)
    (hvertices : ∀ a, A (b (η a)) = c (θ a))
    (hAinj : InjOn A (convexHull ℝ (range (fun a => b (η a)))))
    (hp : range p ⊆ convexHull ℝ (range b))
    (hq : range q ⊆ convexHull ℝ (range c))
    (hpface : (verticesOnSet p (convexHull ℝ (range (fun a => b (η a))))).Nonempty →
      verticesOnSet p (convexHull ℝ (range (fun a => b (η a)))) ∈ (macroGridComplex b N hN).faces)
    (hqface : (verticesOnSet q (convexHull ℝ (range (fun a => c (θ a))))).Nonempty →
      verticesOnSet q (convexHull ℝ (range (fun a => c (θ a)))) ∈ (macroGridComplex c N hN).faces)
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
  have hh : Function.Injective h :=
    (macroReferenceMap_injective c).comp (orderedFaceAffine_injective θ)
  have hchart : A.comp g = h := affine_face_charts_eq b c η θ A hvertices
  have hAF : A '' Fb = Fc := affine_face_image b c η θ A hvertices
  have hpCut : convexHull ℝ (range p) ∩ Fb = convexHull ℝ (sp : Set (E d)) := by
    dsimp only [sp,Fb]
    rw [Set.range_comp' b η]
    exact cell_cut_eq_convexHull_verticesOnSet b p (range η) hp
  have hqCut : convexHull ℝ (range q) ∩ Fc = convexHull ℝ (sq : Set (E d)) := by
    dsimp only [sq,Fc]
    rw [Set.range_comp' c θ]
    exact cell_cut_eq_convexHull_verticesOnSet c q (range θ) hq
  obtain ⟨x, hxp, hxF, hxq⟩ := hne
  have hxFc : A x ∈ Fc := hAF ▸ mem_image_of_mem A hxF
  have hspne : sp.Nonempty := convexHull_nonempty_iff.mp
    ⟨x,by rw [← hpCut]; exact ⟨hxp, hxF⟩⟩
  have hsqne : sq.Nonempty := convexHull_nonempty_iff.mp
    ⟨A x,by rw [← hqCut]; exact ⟨hxq, hxFc⟩⟩
  have hspface : sp ∈ (macroGridComplex b N hN).faces :=
    hpface hspne
  have hsqface : sq ∈ (macroGridComplex c N hN).faces :=
    hqface hsqne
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
      have hwz : w = z := hh (hw.trans (DFunLike.congr_fun hchart z))
      exact ⟨z, ⟨hzu, hwz ▸ hwv⟩, rfl⟩
    · rintro ⟨z, ⟨hzu, hzv⟩, rfl⟩
      have hzsp : g z ∈ convexHull ℝ (sp : Set (E d)) :=
        hspHull.symm ▸ mem_image_of_mem g hzu
      have hzsq : h z ∈ convexHull ℝ (sq : Set (E d)) :=
        hsqHull.symm ▸ mem_image_of_mem h hzv
      rw [← hpCut] at hzsp
      rw [← hqCut] at hzsq
      refine ⟨hzsp.1, hzsp.2, ?_⟩
      have he : A (g z) = h z := DFunLike.congr_fun hchart z
      exact he.symm ▸ hzsq.1
  have hAUV : A '' convexHull ℝ (U : Set (E d)) =
      convexHull ℝ (V : Set (E d)) := by
    rw [A.image_convexHull]
    congr 1
    change A '' ((u ∩ v).image g : Set (E d)) = ((u ∩ v).image h : Set (E d))
    rw [Finset.coe_image, Finset.coe_image, image_image]
    have he : (A : E d → E d) ∘ g = h :=
      funext (fun z => DFunLike.congr_fun hchart z)
    exact congrArg (fun f => Set.image f ((u ∩ v : Finset _) : Set _)) he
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

variable {D : TopologicalSpace.Opens (E d)}
    {M : MappedMesh D} {O : PersistentReference.Order M} {N : ℕ} {hN : 0 < N}

theorem trace_of_cut (G : Filling M O N hN) (a : Index G)
    (s : Finset (Fin (d+1))) (hs : s ≠ Finset.univ) :
    (verticesOnSet (fineBasis G a) (M.referenceFace a.1 s)).Nonempty →
    verticesOnSet (fineBasis G a) (M.referenceFace a.1 s) ∈
      (macroGridComplex (orderedReferenceBasis M O a.1) N hN).faces := by
  intro hf
  let f := verticesOnSet (fineBasis G a) (M.referenceFace a.1 s)
  have hsub : f ⊆ a.2.val := by
    intro x hx
    change x ∈ (a.2.val : Set (E d))
    rw [← fineBasis_range G a]
    have h : x ∈ (verticesOnSet (fineBasis G a) (M.referenceFace a.1 s) : Set (E d)) := hx
    rw [coe_verticesOnSet] at h
    exact h.1
  exact G.trace a.1 s hs f
    ((G.complex a.1).down_closed a.2.property.1 hsub hf)
    (fun _ hx => verticesOnSet_mem (fineBasis G a) (M.referenceFace a.1 s) hx)

/-- A complete shared face cannot be the whole first cell, independently
of whether its ambient realization is affine. -/
theorem proper_shared (M : MappedMesh D) (i j : Fin M.n) (hij : i ≠ j)
    (s : Finset (Fin (d+1)))
    (hs : (M.T i).cell ∩ (M.T j).cell = M.physicalFace i s) : s ≠ Finset.univ := by
  intro he
  rw [he,FixedChart.physicalFace_univ] at hs
  have hn : volume (M.T i).cell = 0 := by
    rw [← hs]
    exact M.aeDisjoint hij
  exact (ne_of_gt ((isOpen_interior.measure_pos volume (M.interiorsNonempty i)).trans_le
    (measure_mono interior_subset))) hn

end RitzPk.Completion.Geometry.PersistentReference.Hybrid
