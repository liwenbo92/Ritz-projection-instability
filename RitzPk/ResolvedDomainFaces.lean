import RitzPk.Completion.HighDim.ResolvedCarrierMesh
import RitzPk.Completion.HighDim.ResolvedPolytopeRestrictions
import RitzMain.Realization.BoundaryFittedMeshMetrics

/-! A boundary-fitted complex resolving a finite list of affine comparisons.
The weak signs at a specified point persist on its smallest simplex face. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk
open Set RitzMain.Analysis.Sobolev AffineExpressions Completion.HighDim.SourceRelative
open scoped Classical

/-- The same closed-face comparisons are available on every dimension of the mesh. -/
structure ResolvedDomain {d : ℕ} (D : TopologicalSpace.Opens (E d))
    (tests : Finset (Form (E d) × Form (E d))) where
  mesh : BoundaryFittedMesh D
  uniform : ∀ s ∈ mesh.complex.faces, ∀ q ∈ tests,
    UniformComparison (convexHull ℝ (s : Set (E d))) q

namespace ResolvedDomain
variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}
    {tests : Finset (Form (E d) × Form (E d))}

/-- A single point detects all the weak comparisons on the closed face. -/
theorem representative (R : ResolvedDomain D tests) (s : Finset (E d))
    (hs : s ∈ R.mesh.complex.faces) :
    ∃ x ∈ convexHull ℝ (s : Set (E d)), ∀ y ∈ convexHull ℝ (s : Set (E d)),
      PreservesComparisons tests x y := by
  obtain ⟨x,hx,hrep⟩ := exists_uniform_comparison_representative
    (convexHull_nonempty_iff.mpr (R.mesh.complex.nonempty_of_mem_faces hs))
    (convex_convexHull ℝ _) tests (R.uniform s hs)
  exact ⟨x,hx,fun y hy q hq =>
    ⟨fun h => (hrep q hq).1 h y hy, fun h => (hrep q hq).2 h y hy⟩⟩

/-- At a point of equality, the supporting level is itself a vertex subface. -/
theorem comparison_subface (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    {s : Finset (E d)} (hs : s ∈ K.faces) {a b : Form (E d)}
    (hsign : UniformComparison (convexHull ℝ (s : Set (E d))) (a,b))
    {x : E d} (hx : x ∈ convexHull ℝ (s : Set (E d))) (hle : a.eval x ≤ b.eval x) :
    ∃ t ∈ K.faces, t ⊆ s ∧ x ∈ convexHull ℝ (t : Set (E d)) ∧
      ∀ y ∈ convexHull ℝ (t : Set (E d)), a.eval y ≤ b.eval y := by
  let q := a.plus (Form.scale (-1) b)
  have he (y : E d) : q.eval y = a.eval y - b.eval y := by
    simp only [q, Form.plus_eval, Form.scale_eval, neg_one_mul, sub_eq_add_neg]
  have hq : UniformComparison (convexHull ℝ (s : Set (E d))) (q,zeroForm) := by
    rcases hsign with h | h
    · left
      intro y hy
      rw [zeroForm_eval, he]
      exact sub_nonpos.mpr (h y hy)
    · right
      intro y hy
      rw [zeroForm_eval, he]
      exact sub_nonneg.mpr (h y hy)
  obtain ⟨t,ht,hts,hxt,hyt⟩ := simplex_halfspace_face K hs q hq hx
    (by rw [he]; exact sub_nonpos.mpr hle)
  refine ⟨t,ht,hts,hxt,fun y hy => sub_nonpos.mp ?_⟩
  rw [← he]
  exact hyt y hy

/-- Minimize the number of vertices once. Each weak sign at the point then
holds throughout this face by the supporting-level argument, also for ties. -/
theorem preserving_subface (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hu : ∀ s ∈ K.faces, ∀ q ∈ tests, UniformComparison (convexHull ℝ (s : Set (E d))) q)
    {s : Finset (E d)} (hs : s ∈ K.faces) {x : E d}
    (hxs : x ∈ convexHull ℝ (s : Set (E d))) :
    ∃ t ∈ K.faces, t ⊆ s ∧ x ∈ convexHull ℝ (t : Set (E d)) ∧
      ∀ y ∈ convexHull ℝ (t : Set (E d)), PreservesComparisons tests x y := by
  let A := s.powerset.filter (fun t : Finset (E d) => x ∈ convexHull ℝ (t : Set (E d)))
  have hA : s ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hxs⟩
  obtain ⟨t,ht,hmin⟩ := A.exists_min_image Finset.card ⟨s,hA⟩
  obtain ⟨htp,hxt⟩ := Finset.mem_filter.mp ht
  have hts := Finset.mem_powerset.mp htp
  have htK := K.down_closed hs hts (convexHull_nonempty_iff.mp ⟨x,hxt⟩)
  have hweak (a b : Form (E d)) (huab : UniformComparison (convexHull ℝ (t : Set (E d))) (a,b))
      (hx : a.eval x ≤ b.eval x) : ∀ y ∈ convexHull ℝ (t : Set (E d)), a.eval y ≤ b.eval y := by
    obtain ⟨u,_,hut,hxu,hwell⟩ := comparison_subface K htK huab hxt hx
    have huA : u ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hut.trans hts),hxu⟩
    have heq := Finset.eq_of_subset_of_card_le hut (hmin u huA)
    rwa [heq] at hwell
  refine ⟨t,htK,hts,hxt,?_⟩
  intro y hy q hq
  have h := hu t htK q hq
  exact ⟨fun hx => hweak q.1 q.2 h hx y hy, fun hx => hweak q.2 q.1 (Or.symm h) hx y hy⟩

/-- Any prescribed comparison-stable stratum can be covered inside each face
by actual subfaces of that face in the original complex. -/
theorem subface (R : ResolvedDomain D tests) (s : Finset (E d))
    (hs : s ∈ R.mesh.complex.faces) {S : Set (E d)}
    (hS : ∀ x ∈ S, ∀ y, PreservesComparisons tests x y → y ∈ S)
    {x : E d} (hx : x ∈ S) (hxs : x ∈ convexHull ℝ (s : Set (E d))) :
    ∃ t ∈ R.mesh.complex.faces, t ⊆ s ∧ x ∈ convexHull ℝ (t : Set (E d)) ∧
      convexHull ℝ (t : Set (E d)) ⊆ S := by
  obtain ⟨t,ht,hts,hxt,hrep⟩ := preserving_subface R.mesh.complex R.uniform hs hxs
  exact ⟨t,ht,hts,hxt,fun y hy => hS x hx y (hrep y hy)⟩

end ResolvedDomain
end RitzPk
