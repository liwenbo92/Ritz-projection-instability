import RitzPk.Completion.Core.CompatibleNodalAssembly

/-!
# Affine secants on the whole curved mesh

Assemble the vector-valued reference P1 interpolant of the physical
position.  Only affine transition maps on actual interfaces are used.
No off-interface compatibility or ambient extension is assumed.
The vertex intersection result uses injectivity only on the closed
carrier, which can later come from a small global residual.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Prism
open RitzMain.Analysis.Sobolev RitzMain.Geometry.AffineInterpolation
open Set CompatibleNodal
open scoped Classical

variable {d : ℕ} {U : TopologicalSpace.Opens (E d)} (M : MappedMesh U)

def referenceSecant (i : Fin M.n) : E d →ᵃ[ℝ] E d :=
  nodal (referenceBasis M i) (physicalVertex M i)

def secant (i : Fin M.n) : E d → E d :=
  referenceSecant M i ∘ (M.T i).inverse

theorem referenceSecant_vertex (i : Fin M.n) (a : Fin (d+1)) :
    referenceSecant M i (M.vertices i a) = physicalVertex M i a :=
  nodal_vertex (referenceBasis M i) (physicalVertex M i) a

/-- An affine identification between the actual reference faces sends
each vertex of the source face to a vertex with the same physical value. -/
theorem shared_vertex {i j : Fin M.n} {s t : Finset (Fin (d+1))}
    {A : E d →ᵃ[ℝ] E d} (hA : BijOn A (M.referenceFace i s) (M.referenceFace j t))
    (he : EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s))
    (a : Fin (d+1)) (ha : a ∈ s) :
    ∃ b ∈ t, A (M.vertices i a) = M.vertices j b ∧
      physicalVertex M i a = physicalVertex M j b := by
  obtain ⟨b,hb,hab⟩ := Public.AvailableHost.affine_face_vertex
    (referenceBasis M i) (referenceBasis M j) s t A hA a ha
  have hv : M.vertices i a ∈ M.referenceFace i s :=
    subset_convexHull ℝ _ (mem_image_of_mem _ ha)
  exact ⟨b,hb,hab,(he hv).symm.trans (congrArg (M.T j).forward hab)⟩

theorem referenceSecant_agree {i j : Fin M.n} {s t : Finset (Fin (d+1))}
    {A : E d →ᵃ[ℝ] E d} (hA : BijOn A (M.referenceFace i s) (M.referenceFace j t))
    (he : EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s)) :
    EqOn (referenceSecant M i) ((referenceSecant M j).comp A) (M.referenceFace i s) := by
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,_,hab,hv⟩ := shared_vertex M hA he a ha
  rw [AffineMap.comp_apply,referenceSecant_vertex,hab,referenceSecant_vertex,hv]

theorem secant_agree (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i j : Fin M.n) {x : E d} (hi : x ∈ (M.T i).cell) (hj : x ∈ (M.T j).cell) :
    secant M i x = secant M j x := by
  by_cases hij : i = j
  · subst j
    rfl
  obtain ⟨s,t,hs,ht⟩ := hf i j hij
  obtain ⟨A,hA,he⟩ := hc i j hij s t hs.symm ht.symm
  have hface : x ∈ M.physicalFace i s := by
    rw [← hs]
    exact ⟨hi,hj⟩
  obtain ⟨u,hu,rfl⟩ := hface
  have hleft : (M.T i).inverse ((M.T i).forward u) = u :=
    (M.T i).leftInverse (referenceFace_subset M i s hu)
  have hright : (M.T j).inverse ((M.T i).forward u) = A u := by
    have huv : (M.T j).forward (A u) = (M.T i).forward u := he hu
    rw [← huv,(M.T j).leftInverse (referenceFace_subset M j t (hA.mapsTo hu))]
  simp only [secant,Function.comp_apply,hleft,hright]
  exact referenceSecant_agree M hA he hu

/-- The default outside the closed carrier only makes the formula total. -/
def assembled (x : E d) : E d :=
  if h : ∃ i : Fin M.n, x ∈ (M.T i).cell then secant M h.choose x else x

def residual (x : E d) : E d := assembled M x - x

theorem assembled_on_cell (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) : EqOn (assembled M) (secant M i) (M.T i).cell := by
  intro x hx
  unfold assembled
  split_ifs with h
  · exact secant_agree M hf hc h.choose i h.choose_spec hx
  · exact (h ⟨i,hx⟩).elim

theorem residual_on_cell (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) : EqOn (residual M) (fun x => secant M i x - x) (M.T i).cell := by
  intro x hx
  exact congrArg (fun y => y - x) (assembled_on_cell M hf hc i hx)

theorem assembly_formula (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (x : E d) (hx : x ∈ (M.T i).cell) :
    assembled M x = nodal (referenceBasis M i) (physicalVertex M i) ((M.T i).inverse x) :=
  assembled_on_cell M hf hc i hx

theorem assembled_continuous (hf : M.FaceToFace) (hc : M.CompatibleMaps) :
    ContinuousOn (assembled M) (closure (U : Set (E d))) := by
  rw [M.cover]
  apply (locallyFinite_of_finite (fun i : Fin M.n => (M.T i).cell)).continuousOn_iUnion
    (fun i => (M.T i).compactCell.isClosed)
  intro i
  have hi : ContinuousOn (secant M i) (M.T i).cell :=
    (referenceSecant M i).continuous_of_finiteDimensional.comp_continuousOn (M.T i).inverseCont
  exact hi.congr (assembled_on_cell M hf hc i)

theorem residual_continuous (hf : M.FaceToFace) (hc : M.CompatibleMaps) :
    ContinuousOn (residual M) (closure (U : Set (E d))) :=
  (assembled_continuous M hf hc).sub continuousOn_id

theorem assembly_on_ref (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) {u : E d} (hu : u ∈ (M.T i).refCell) :
    assembled M ((M.T i).forward u) =
      nodal (referenceBasis M i) (physicalVertex M i) u := by
  change assembled M ((M.T i).forward u) = referenceSecant M i u
  rw [assembled_on_cell M hf hc i ((M.T i).mapsForward hu),
    secant,Function.comp_apply,(M.T i).leftInverse hu]

theorem assembly_fixes_vertex (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (a : Fin (d+1)) :
    assembled M (physicalVertex M i a) = physicalVertex M i a :=
  (assembly_on_ref M hf hc i (reference_vertex_mem M i a)).trans
    (referenceSecant_vertex M i a)

theorem assembly_image_face (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (s : Finset (Fin (d+1))) :
    assembled M '' M.physicalFace i s =
      convexHull ℝ (physicalVertex M i '' (s : Set (Fin (d+1)))) := by
  have he : assembled M '' M.physicalFace i s =
      referenceSecant M i '' M.referenceFace i s := by
    ext x
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨u,hu,(assembly_on_ref M hf hc i (referenceFace_subset M i s hu)).symm⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,⟨u,hu,rfl⟩,assembly_on_ref M hf hc i (referenceFace_subset M i s hu)⟩
  have hvert : (fun a => referenceSecant M i (M.vertices i a)) = physicalVertex M i :=
    funext (referenceSecant_vertex M i)
  rw [he,MappedMesh.referenceFace,(referenceSecant M i).image_convexHull,image_image,hvert]

theorem assembly_image_cell (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) :
    assembled M '' (M.T i).cell = convexHull ℝ (range (physicalVertex M i)) := by
  have hfull : M.physicalFace i Finset.univ = (M.T i).cell := by
    rw [MappedMesh.physicalFace,MappedMesh.referenceFace,Finset.coe_univ,image_univ,
      ← M.refSimplex i]
    apply Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact (M.T i).mapsForward hu
    · exact fun x hx => ⟨_,(M.T i).mapsInverse hx,(M.T i).rightInverse hx⟩
  rw [← hfull,assembly_image_face M hf hc,Finset.coe_univ,image_univ]

theorem assembly_image_closure (hf : M.FaceToFace) (hc : M.CompatibleMaps) :
    assembled M '' closure (U : Set (E d)) =
      ⋃ i, convexHull ℝ (range (physicalVertex M i)) := by
  rw [M.cover,Set.image_iUnion]
  exact congrArg (fun f : Fin M.n → Set (E d) => ⋃ i, f i)
    (funext (assembly_image_cell M hf hc))

/-- Injectivity on the closed carrier rules out new intersections.
The other inclusion follows from convexity, even on collapsed faces. -/
theorem assembly_vertex_inter (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (hinj : InjOn (assembled M) (closure (U : Set (E d)))) (i j : Fin M.n) :
    convexHull ℝ (range (physicalVertex M i)) ∩ convexHull ℝ (range (physicalVertex M j)) =
      convexHull ℝ (range (physicalVertex M i) ∩ range (physicalVertex M j)) := by
  by_cases hij : i = j
  · subst j
    simp only [inter_self]
  obtain ⟨s,t,hs,ht⟩ := hf i j hij
  obtain ⟨A,hA,he⟩ := hc i j hij s t hs.symm ht.symm
  have hverts : physicalVertex M i '' (s : Set (Fin (d+1))) ⊆
      range (physicalVertex M i) ∩ range (physicalVertex M j) := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,_,_,hab⟩ := shared_vertex M hA he a ha
    exact ⟨mem_range_self a,⟨b,hab.symm⟩⟩
  have hsub (l : Fin M.n) : (M.T l).cell ⊆ closure (U : Set (E d)) := by
    rw [M.cover]
    exact subset_iUnion (fun k => (M.T k).cell) l
  apply Subset.antisymm
  · rw [← assembly_image_cell M hf hc i,← assembly_image_cell M hf hc j]
    rintro x ⟨⟨u,hu,hux⟩,⟨v,hv,hvx⟩⟩
    have huv := hinj (hsub i hu) (hsub j hv) (hux.trans hvx.symm)
    subst v
    have hx : x ∈ assembled M '' M.physicalFace i s := by
      rw [← hs]
      exact ⟨u,⟨hu,hv⟩,hux⟩
    rw [assembly_image_face M hf hc] at hx
    exact convexHull_mono hverts hx
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

end RitzPk.Completion.Geometry.Prism
