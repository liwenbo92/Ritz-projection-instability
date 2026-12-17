import RitzPk.Completion.Geometry.PrismProxyNodal

/-!
# Reference-affine interpolation of a vector function on a mapped mesh

Take the physical values of a single function at the actual vertices.
Compatibility identifies these data on common faces. For each cell the
residual estimate uses one affine comparison in reference coordinates.
The scalar stability input is tested only on globally 1-Lipschitz data.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.ProxyNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry.AffineInterpolation
open Set Metric CompatibleNodal
open scoped NNReal Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D)

def referenceSecant (f : E d → E d) (i : Fin M.n) : E d →ᵃ[ℝ] E d :=
  nodal (referenceBasis M i) (f ∘ physicalVertex M i)

theorem referenceSecant_vertex (f : E d → E d) (i : Fin M.n) (a : Fin (d+1)) :
    referenceSecant M f i (M.vertices i a) = f (physicalVertex M i a) :=
  nodal_vertex (referenceBasis M i) (f ∘ physicalVertex M i) a

/-- Use the existing shared-vertex theorem on the original charts. -/
theorem referenceSecant_agree (f : E d → E d) {i j : Fin M.n}
    {s t : Finset (Fin (d+1))} {A : E d →ᵃ[ℝ] E d}
    (hA : BijOn A (M.referenceFace i s) (M.referenceFace j t))
    (he : EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s)) :
    EqOn (referenceSecant M f i) ((referenceSecant M f j).comp A) (M.referenceFace i s) := by
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,_,hab,hv⟩ := Prism.shared_vertex M hA he a ha
  rw [AffineMap.comp_apply,referenceSecant_vertex,hab,referenceSecant_vertex,hv]

theorem secant_agree (hf : M.FaceToFace) (hc : M.CompatibleMaps) (f : E d → E d)
    (i j : Fin M.n) {x : E d} (hi : x ∈ (M.T i).cell) (hj : x ∈ (M.T j).cell) :
    referenceSecant M f i ((M.T i).inverse x) = referenceSecant M f j ((M.T j).inverse x) := by
  by_cases hij : i = j
  · subst j
    rfl
  obtain ⟨s,t,hs,ht⟩ := hf i j hij
  obtain ⟨A,hA,he⟩ := hc i j hij s t hs.symm ht.symm
  have hface : x ∈ M.physicalFace i s := by rw [← hs]; exact ⟨hi,hj⟩
  obtain ⟨u,hu,rfl⟩ := hface
  have hright : (M.T j).inverse ((M.T i).forward u) = A u := by
    have hmap : (M.T j).forward (A u) = (M.T i).forward u := he hu
    rw [← hmap,(M.T j).leftInverse (referenceFace_subset M j t (hA.mapsTo hu))]
  rw [(M.T i).leftInverse (referenceFace_subset M i s hu),hright]
  exact referenceSecant_agree M f hA he hu

/-- The ambient default makes the residual vanish off the carrier. -/
def assembled (f : E d → E d) (x : E d) : E d :=
  if h : ∃ i : Fin M.n, x ∈ (M.T i).cell then
    referenceSecant M f h.choose ((M.T h.choose).inverse x)
  else f x

def residual (f : E d → E d) (x : E d) : E d := assembled M f x - f x

theorem assembled_on_cell (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (f : E d → E d) :
    EqOn (assembled M f) (fun x => referenceSecant M f i ((M.T i).inverse x))
      (M.T i).cell := by
  intro x hx
  unfold assembled
  split_ifs with h
  · exact secant_agree M hf hc f h.choose i h.choose_spec hx
  · exact (h ⟨i,hx⟩).elim

theorem assembly_on_ref (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (f : E d → E d) {u : E d} (hu : u ∈ (M.T i).refCell) :
    assembled M f ((M.T i).forward u) = referenceSecant M f i u := by
  rw [assembled_on_cell M hf hc i f ((M.T i).mapsForward hu)]
  dsimp only
  rw [(M.T i).leftInverse hu]

theorem affine_on_ref (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (f : E d → E d) :
    EqOn (assembled M f ∘ (M.T i).forward) (referenceSecant M f i) (M.T i).refCell :=
  fun _ hu => assembly_on_ref M hf hc i f hu

theorem assembled_vertex (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (f : E d → E d) (a : Fin (d+1)) :
    assembled M f (physicalVertex M i a) = f (physicalVertex M i a) :=
  (assembly_on_ref M hf hc i f (reference_vertex_mem M i a)).trans
    (referenceSecant_vertex M f i a)

theorem residual_vertex (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (f : E d → E d) (a : Fin (d+1)) :
    residual M f (physicalVertex M i a) = 0 :=
  sub_eq_zero.mpr (assembled_vertex M hf hc i f a)

/-- Only the values of f on the vertex set enter this continuity claim. -/
theorem assembled_continuous (hf : M.FaceToFace) (hc : M.CompatibleMaps) (f : E d → E d) :
    ContinuousOn (assembled M f) (closure (D : Set (E d))) := by
  rw [M.cover]
  apply (locallyFinite_of_finite (fun i : Fin M.n => (M.T i).cell)).continuousOn_iUnion
    (fun i => (M.T i).compactCell.isClosed)
  intro i
  have h : ContinuousOn (fun x => referenceSecant M f i ((M.T i).inverse x)) (M.T i).cell :=
    (referenceSecant M f i).continuous_of_finiteDimensional.comp_continuousOn (M.T i).inverseCont
  exact h.congr (assembled_on_cell M hf hc i f)

/-- Exact reproduction of any chartwise reference-affine field on that cell. -/
theorem exact_on_cell (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (f : E d → E d) (A : E d →ᵃ[ℝ] E d)
    (hA : EqOn (f ∘ (M.T i).forward) A (M.T i).refCell) :
    EqOn (assembled M f) f (M.T i).cell := by
  have he : A = referenceSecant M f i :=
    nodal_unique (referenceBasis M i) (f ∘ physicalVertex M i) A
      (fun a => (hA (reference_vertex_mem M i a)).symm)
  intro x hx
  calc
    assembled M f x = referenceSecant M f i ((M.T i).inverse x) :=
      assembled_on_cell M hf hc i f hx
    _ = A ((M.T i).inverse x) := by rw [he]
    _ = f ((M.T i).forward ((M.T i).inverse x)) := (hA ((M.T i).mapsInverse hx)).symm
    _ = f x := congrArg f ((M.T i).rightInverse hx)

theorem scalar_identity (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (f : E d → E d) (A : E d →ᵃ[ℝ] E d)
    (φ : E d →L[ℝ] ℝ) (q : E d → ℝ)
    (he : EqOn (fun x => φ (f x - A ((M.T i).inverse x))) q (M.T i).cell) :
    ∀ x ∈ (M.T i).cell, φ (residual M f x) = piece M q i x - q x := by
  let B := φ.toLinearMap.toAffineMap.comp (referenceSecant M f i - A)
  have heq : B = referencePiece M q i := by
    change B = nodal (referenceBasis M i) (q ∘ physicalVertex M i)
    apply nodal_unique (referenceBasis M i) (q ∘ physicalVertex M i) B
    intro a
    change φ (referenceSecant M f i (M.vertices i a) - A (M.vertices i a)) =
      q (physicalVertex M i a)
    rw [referenceSecant_vertex,← he (physicalVertex_mem M i a)]
    exact congrArg (fun u => φ (f (physicalVertex M i a) - A u))
      ((M.T i).leftInverse (reference_vertex_mem M i a)).symm
  intro x hx
  have hB : φ (assembled M f x - A ((M.T i).inverse x)) = piece M q i x := by
    rw [assembled_on_cell M hf hc i f hx]
    exact congrArg (fun b : E d →ᵃ[ℝ] ℝ => b ((M.T i).inverse x)) heq
  have hq : φ (f x - A ((M.T i).inverse x)) = q x := he hx
  rw [residual,← hB,← hq,← map_sub,sub_sub_sub_cancel_right]

/-- The bound is measured in physical distance, on the entire closed cell. -/
theorem nodal_bound (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (f : E d → E d) {K η : ℝ≥0} (hη : 0 < η)
    (hK : ∀ q : E d → ℝ, LipschitzWith 1 q → LipschitzOnWith K (piece M q i) (M.T i).cell)
    (A : E d →ᵃ[ℝ] E d)
    (hA : LipschitzOnWith η (fun x => f x - A ((M.T i).inverse x)) (M.T i).cell) :
    LipschitzOnWith (η * (K + 1)) (residual M f) (M.T i).cell := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let r := residual M f
  by_cases hv : r x - r y = 0
  · change dist (r x) (r y) ≤ _
    rw [dist_eq_norm,hv,norm_zero]
    positivity
  have hη' : 0 < (η : ℝ) := hη
  obtain ⟨φ,hvφ,hφ⟩ := PrismProxy.norming_projection hη' hv
  let g := fun z => f z - A ((M.T i).inverse z)
  have hg : LipschitzOnWith 1 (φ ∘ g) (M.T i).cell := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hvm
    rw [NNReal.coe_one,one_mul]
    exact le_of_mul_le_mul_left
      ((hφ (g u) (g v)).trans (hA.dist_le_mul u hu v hvm)) hη'
  obtain ⟨q,hq,he⟩ := hg.extend_real
  have hid := scalar_identity M hf hc i f A φ q he
  have heval : dist (r x) (r y) = (η : ℝ) * dist (φ (r x)) (φ (r y)) := by
    calc
      dist (r x) (r y) = |‖r x - r y‖| := by rw [dist_eq_norm,abs_of_nonneg (norm_nonneg _)]
      _ = |(η : ℝ) * φ (r x - r y)| := congrArg abs hvφ.symm
      _ = _ := by rw [abs_mul,abs_of_nonneg hη'.le,map_sub,Real.dist_eq]
  calc
    dist (r x) (r y) = (η : ℝ) * dist (piece M q i x - q x) (piece M q i y - q y) := by
      rw [heval]
      unfold r
      rw [hid x hx,hid y hy]
    _ ≤ (η : ℝ) * (dist (piece M q i x) (piece M q i y) + dist (q x) (q y)) :=
      mul_le_mul_of_nonneg_left (dist_sub_sub_le _ _ _ _) hη'.le
    _ ≤ (η : ℝ) * ((K : ℝ) * dist x y + ((1 : ℝ≥0) : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left
        (add_le_add ((hK q hq).dist_le_mul x hx y hy) (hq.dist_le_mul x y)) hη'.le
    _ = (↑(η * (K + 1)) : ℝ) * dist x y := by
      rw [NNReal.coe_mul,NNReal.coe_add,← add_mul,mul_assoc]

/-- A zero at a physical vertex turns the Lipschitz seminorm into the
corresponding pointwise error bound at the actual diameter. -/
theorem norm_residual_le (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (f : E d → E d) {L : ℝ≥0}
    (hl : LipschitzOnWith L (residual M f) (M.T i).cell)
    {x : E d} (hx : x ∈ (M.T i).cell) :
    ‖residual M f x‖ ≤ (L : ℝ) * diam (M.T i).cell := by
  have hv := physicalVertex_mem M i 0
  have h := hl.dist_le_mul x hx (physicalVertex M i 0) hv
  rw [residual_vertex M hf hc i f 0,dist_zero_right] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem (M.T i).compactCell.isBounded hx hv) L.coe_nonneg)

end RitzPk.Completion.Geometry.ProxyNodal
