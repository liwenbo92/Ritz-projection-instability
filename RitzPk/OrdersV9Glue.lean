import RitzPk.OrdersV9Labels
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace RitzPk.FitV9.Orders
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation FixedChart
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
variable (M : MappedMesh Ω)

theorem agree (hf : M.FaceToFace) (hc : M.CompatibleMaps) (i j : Fin M.n) {x : E d}
    (hi : x ∈ (M.T i).cell) (hj : x ∈ (M.T j).cell) :
    lift M i ((M.T i).inverse x) = lift M j ((M.T j).inverse x) := by
  by_cases hij : i=j
  · subst j
    rfl
  obtain ⟨s,t,hs,ht⟩ := hf i j hij
  obtain ⟨A,hA,hmap⟩ := hc i j hij s t hs.symm ht.symm
  have heq : EqOn (lift M i)
      ((lift M j).comp A) (M.referenceFace i s) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,hab⟩ := Public.AvailableHost.affine_face_vertex
      (referenceBasis M i) (referenceBasis M j) s t A hA a ha
    have hface : M.vertices i a ∈ M.referenceFace i s :=
      subset_convexHull ℝ _ (mem_image_of_mem _ ha)
    have hphysical : physicalVertex M i a = physicalVertex M j b := by
      exact (hmap hface).symm.trans (congrArg (M.T j).forward hab)
    change lift M i (M.vertices i a) =
      lift M j (A (M.vertices i a))
    change A (M.vertices i a) = M.vertices j b at hab
    rw [up,hab,up,(index_iff M).mpr hphysical]
  have hxface : x ∈ M.physicalFace i s := hs ▸ ⟨hi,hj⟩
  obtain ⟨ξ,hξ,hξx⟩ := hxface
  have hξref := referenceFace_subset M i s hξ
  have hAref := referenceFace_subset M j t (hA.mapsTo hξ)
  have hiinv : (M.T i).inverse x = ξ := by
    rw [← hξx,(M.T i).leftInverse hξref]
  have hjinv : (M.T j).inverse x = A ξ := by
    rw [← hξx,← hmap hξ,Function.comp_apply,(M.T j).leftInverse hAref]
  rw [hiinv,hjinv]
  exact heq hξ

theorem lands (hf : M.FaceToFace) {i j : Fin M.n} {s r : Finset (Fin (d+1))}
    {t : U M} (ht : t ∈ face (labels M i s)) (hr : t ∈ face (labels M j r)) :
    (M.T i).forward (back M i t) ∈ (M.T j).cell := by
  by_cases he : i = j
  · subst j
    rw [← up_image] at ht
    obtain ⟨x,hx,rfl⟩ := ht
    rw [recover _ _ _ hx]
    exact (M.T i).mapsForward (referenceFace_subset M _ _ hx)
  obtain ⟨a,b,h,_⟩ := hf i j he
  have hm : t ∈ face (labels M i a) := by
    refine ⟨ht.1,fun l hl => ?_,ht.2.2⟩
    by_cases h₁ : l ∈ labels M i s
    · by_cases h₂ : l ∈ labels M j r
      · exfalso
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h₂
        apply hl
        apply Finset.mem_image_of_mem
        apply (physical_vertex_mem_face_iff M i a k).mp
        rw [← h]
        exact ⟨physicalVertex_mem M i k,((index_iff M).mp hp) ▸ physicalVertex_mem M j p⟩
      exact hr.2.1 _ h₂
    exact ht.2.1 _ h₁
  rw [← up_image] at hm
  obtain ⟨x,hx,rfl⟩ := hm
  rw [recover _ _ _ hx]
  exact (h.symm.subset (mem_image_of_mem _ hx)).2

variable {M}
theorem value_unique (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    {i j : Fin M.n} {s r : Finset (Fin (d+1))} {t : U M}
    (ht : t ∈ face (labels M i s)) (hr : t ∈ face (labels M j r)) :
    (M.T i).forward (back M i t) = (M.T j).forward (back M j t) := by
  have hm := lands M hf ht hr
  rw [← up_image] at ht
  obtain ⟨x,hx,rfl⟩ := ht
  rw [recover _ _ _ hx] at hm ⊢
  have hx' := referenceFace_subset M i s hx
  have h := agree M hf hc i j ((M.T i).mapsForward hx') hm
  rw [(M.T i).leftInverse hx'] at h
  have hi := (M.T j).mapsInverse hm
  have hb : back M j (lift M j ((M.T j).inverse ((M.T i).forward x))) =
      (M.T j).inverse ((M.T i).forward x) := by
    apply recover _ _ Finset.univ
    simpa only [MappedMesh.referenceFace,Finset.coe_univ,image_univ,← M.refSimplex] using hi
  rw [h,hb,(M.T j).rightInverse hm]

end RitzPk.FitV9.Orders
end
