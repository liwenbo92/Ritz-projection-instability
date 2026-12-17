import RitzPk.Completion.Public.LipschitzAnnularPasting

/-!
# Flat interpolation on each annulus with samples from the preceding cap

The test below only needs affine comparison in each unflattened volume
chart and a scaled bound on the inverse barycentric coordinates.
Its old-face error is not propagated recursively over the annular stack.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry.AffineInterpolation Set Metric
open RitzPk.Completion.Geometry CompatibleNodal
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {C h : ℝ}

def budget (C : ℝ) : ℝ := 10*C + 9*C^2

/-- Bounds compare a genuine chart with any one reference-affine
function before the nodes have been moved. -/
def Model (M : MappedMesh Ω) (i : Fin M.n) (C h : ℝ) : Prop :=
  (∀ x ∈ (M.T i).cell, ∀ y ∈ (M.T i).cell,
    (∑ a, ‖coordDerivative (referenceBasis M i) a‖) * h *
      dist ((M.T i).inverse x) ((M.T i).inverse y) ≤ C * dist x y) ∧
  ∃ A : E d →ᵃ[ℝ] E d,
    (∀ x ∈ (M.T i).refCell, dist ((M.T i).forward x) (A x) ≤ C * h^2) ∧
    ∀ x ∈ (M.T i).cell, ∀ y ∈ (M.T i).cell,
      dist (A ((M.T i).inverse x) - x) (A ((M.T i).inverse y) - y) ≤ C*h*dist x y

variable {M : MappedMesh Ω} {i : Fin M.n}

theorem Model.secants (H : Model M i C h) (hC : 0 < C) (hh : 0 ≤ h)
    (hf : M.FaceToFace) (hc : M.CompatibleMaps) (g : E d → E d) {a : ℝ}
    (ha : 0 ≤ a) (hg : ∀ j, dist (g (physicalVertex M i j)) (physicalVertex M i j) ≤
      a * h^2) :
    (∀ x ∈ (M.T i).cell, dist (ProxyNodal.assembled M g x) x ≤ (a + 2*C)*h^2) ∧
    ∀ x ∈ (M.T i).cell, ∀ y ∈ (M.T i).cell,
      dist (ProxyNodal.assembled M g x - x) (ProxyNodal.assembled M g y - y) ≤
        ((a+C)*C+C)*h * dist x y := by
  obtain ⟨hi,A,hA,hL⟩ := H
  let b := referenceBasis M i
  let v := fun j => g (physicalVertex M i j) - A (M.vertices i j)
  let B := (a+C)*h^2
  have hv (j) : ‖v j‖ ≤ B := by
    change ‖g (physicalVertex M i j) - A (M.vertices i j)‖ ≤ _
    rw [← dist_eq_norm]
    exact (dist_triangle _ (physicalVertex M i j) _).trans
      ((add_le_add (hg j) (hA _ (reference_vertex_mem M i j))).trans_eq
        (by unfold B; ring))
  have hn : ProxyNodal.referenceSecant M g i - A = nodal b v := by
    apply nodal_unique
    intro j
    change ProxyNodal.referenceSecant M g i (M.vertices i j) - A (M.vertices i j) = _
    rw [ProxyNodal.referenceSecant_vertex] <;> rfl
  have hrow (x : E d) (hx : x ∈ (M.T i).cell) :
      ProxyNodal.assembled M g x - A ((M.T i).inverse x) = nodal b v ((M.T i).inverse x) := by
    rw [ProxyNodal.assembled_on_cell M hf hc i g hx,← hn] <;> rfl
  constructor
  · intro x hx
    have hr : (M.T i).inverse x ∈ convexHull ℝ (range b) := by
      rw [show convexHull ℝ (range b) = _ from referenceBasis_hull M i]
      exact (M.T i).mapsInverse hx
    have hr' : dist (ProxyNodal.assembled M g x) (A ((M.T i).inverse x)) ≤ B := by
      rw [dist_eq_norm,hrow x hx]
      exact nodal_norm_le b v hr hv
    have he := hA _ ((M.T i).mapsInverse hx)
    rw [(M.T i).rightInverse hx,dist_comm] at he
    exact (dist_triangle _ (A ((M.T i).inverse x)) _).trans
      ((add_le_add hr' he).trans_eq (by unfold B; ring))
  intro x hx y hy
  let G := ∑ j, ‖coordDerivative b j‖
  have hd : ‖nodalDerivative b v‖ ≤ G * B := by
    apply (nodalDerivative_norm_le b v).trans
    unfold G
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _))
  have hstep (u w : E d) : dist (nodal b v u) (nodal b v w) ≤ G * B * dist u w := by
    have h : nodalDerivative b v (u-w) = nodal b v u - nodal b v w :=
      (nodal b v).linearMap_vsub u w
    rw [dist_eq_norm,dist_eq_norm,← h]
    exact ((nodalDerivative b v).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have he (z : E d) (hz : z ∈ (M.T i).cell) :
      ProxyNodal.assembled M g z - z =
        nodal b v ((M.T i).inverse z) - (z - A ((M.T i).inverse z)) := by
    rw [← hrow z hz]; abel
  have hl : dist (x-A ((M.T i).inverse x)) (y-A ((M.T i).inverse y)) ≤ C*h*dist x y := by
    simpa only [neg_sub] using
      (show dist (-(A ((M.T i).inverse x)-x)) (-(A ((M.T i).inverse y)-y)) ≤ C*h*dist x y
        by rw [dist_neg_neg]; exact hL x hx y hy)
  rw [he x hx,he y hy]
  apply (dist_sub_sub_le _ _ _ _).trans
  apply (add_le_add (hstep _ _) hl).trans
  have hdist : G*h*dist ((M.T i).inverse x) ((M.T i).inverse y) ≤ C*dist x y :=
    hi x hx y hy
  unfold B
  linarith only [mul_le_mul_of_nonneg_left hdist
    (mul_nonneg (add_nonneg ha hC.le) hh)]

/-- The reference face on the volume side is parametrized affinely
over a proxy cell. The projected point belongs to the actual frontier.
For the upper sheet the projected vertices must be old proxy vertices.
On the lower sheet that restriction would be false at new midpoints. -/
structure CapFace {P : FixedFlowHeight Ω} (Q : SurfaceP1Hierarchy P.proxy)
    (n : ℕ) (M : MappedMesh Ω) (p : E d) (upper : Bool) where
  i : Fin M.n
  s : Finset (Fin (d+1))
  k : Fin (Q.mesh n).n
  project : E d →ᵃ[ℝ] E d
  into : MapsTo project (M.referenceFace i s) ((Q.mesh n).T k).refCell
  base : ∀ x ∈ M.referenceFace i s,
    ((Q.mesh n).T k).forward (project x) ∈ frontier (P.proxy : Set (E d))
  factor : ∀ x ∈ M.referenceFace i s, (M.T i).forward x =
    P.capSamples Q n (((Q.mesh n).T k).forward (project x))
  hit : ∃ x ∈ M.referenceFace i s, ((Q.mesh n).T k).forward (project x) = p
  old : upper = true → ∀ a ∈ s, ∃ b, project (M.vertices i a) = (Q.mesh n).vertices k b

variable {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

theorem CapFace.agrees {n : ℕ} {p : E d} {u : Bool} (F : CapFace (P := P) Q n M p u)
    (hf : M.FaceToFace) (hc : M.CompatibleMaps) (g : E d → E d)
    (hg : ∀ z ∈ frontier (P.proxy : Set (E d)), g (P.capSamples Q n z) =
      if u then P.capSamples Q n z else P.interfaceTrace Q n z) :
    ProxyNodal.assembled M g (P.capSamples Q n p) = P.interfaceTrace Q n p := by
  let Y := ProxyNodal.referenceSecant (Q.mesh n) (P.capSamples Q n) F.k
  have htrace (x : E d) (hx : x ∈ M.referenceFace F.i F.s) :
      P.interfaceTrace Q n (((Q.mesh n).T F.k).forward (F.project x)) = Y (F.project x) :=
    ProxyNodal.assembly_on_ref _ (Q.unchanged n).faceToFace (Q.unchanged n).compatible
      F.k _ (F.into hx)
  have he : EqOn (ProxyNodal.referenceSecant M g F.i) (Y.comp F.project)
      (M.referenceFace F.i F.s) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨a,ha,rfl⟩
    have hv : M.vertices F.i a ∈ M.referenceFace F.i F.s :=
      subset_convexHull ℝ _ (mem_image_of_mem _ ha)
    rw [ProxyNodal.referenceSecant_vertex,AffineMap.comp_apply]
    change g ((M.T F.i).forward (M.vertices F.i a)) = _
    rw [F.factor _ hv,hg _ (F.base _ hv)]
    split
    next hu =>
      obtain ⟨b,hb⟩ := F.old hu a ha
      rw [hb]
      exact (ProxyNodal.referenceSecant_vertex (Q.mesh n) (P.capSamples Q n) F.k b).symm
    next => exact htrace _ hv
  obtain ⟨x,hx,hp⟩ := F.hit
  rw [← hp,← F.factor _ hx,ProxyNodal.assembly_on_ref _ hf hc F.i g
    (referenceFace_subset _ _ _ hx),htrace _ hx]
  exact he hx

end RitzPk.Completion.Public.Annular
