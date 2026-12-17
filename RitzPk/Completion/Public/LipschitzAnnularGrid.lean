import RitzPk.Completion.Public.LipschitzAnnularAtlas
import RitzPk.Completion.Public.LipschitzR64Subdivision

/-! The unflattened staircase problem is expressed on the actual ordered
grids. No affine volume pieces, invertibility after interpolation, seam
matching after motion or pointwise boundary-layer estimates are assumed. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Metric Filter
open RitzPk.Completion.Geometry PersistentReference
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {m : ℕ} {C : ℝ}

/-- The true chart before flattening is restricted literally to each
ordered subcell. Level zero is the original finite realization. -/
def net (R : FixedRealization Ω) (O : Order R.mesh) : ℕ → MappedMesh Ω
  | 0 => R.mesh
  | n+1 => Grid.rawMesh R O (2^(n+1)) (pow_pos (by norm_num) _)

/-- Each closed sheet is inspected from both sides. The thick body
occupies level zero. A subcell in the first complete strip at nonzero
level n must lie in the slab with the *same* n. -/
structure Layout (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (C : ℝ) where
  R : FixedRealization Ω
  O : Order R.mesh
  active : ∀ n, Set (Fin (net R O n).n)
  cover : ∀ n, slab P Q m n =
    ⋃ i : active n, ((net R O n).T i.val).cell
  pieces : ∀ n, ∀ i ∈ active n,
    (n = 0 ∧ ∃ j, (net R O n).T i = (Q.mesh m).T j) ∨
    Model (net R O n) i C (heightScale (m+n)) ∨
    AtlasTile P Q (net R O n) i C (heightScale (m+n))
  alignment : ∀ p, (R.mesh.T p).cell ⊆ slab P Q m 0 ∨
    ∃ j : Fin d, (∀ x ∈ orderedUnitSimplex (Equiv.refl (Fin d)), x j = 0 →
      (R.mesh.T p).forward (macroReferenceMap (orderedReferenceBasis R.mesh O p) x) ∈
        frontier (Ω : Set (E d))) ∧
      ∀ n : ℕ, ∀ q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n),
        (q.val.1 j).val = 1 →
        MapsTo (R.mesh.T p).forward
          (affineBasisHull (Grid.bases R.mesh O p (2^n) (pow_pos (by norm_num) n) q))
          (slab P Q m n)

namespace Layout
variable (W : Layout P Q m C)

abbrev M (n : ℕ) := net W.R W.O n

theorem faces (n : ℕ) : (W.M n).FaceToFace := by
  cases n with
  | zero => exact W.R.faceToFace
  | succ n => exact Grid.raw_faceToFace W.R W.O (2^(n+1)) (pow_pos (by norm_num) _)

theorem compatible (n : ℕ) : (W.M n).CompatibleMaps := by
  cases n with
  | zero => exact W.R.compatible
  | succ n => exact Grid.raw_compatibleMaps W.R W.O (2^(n+1)) (pow_pos (by norm_num) _)

theorem alternatives (n : ℕ) (i : W.active n) :
    (n = 0 ∧ ∃ j, (W.M n).T i = (Q.mesh m).T j) ∨ Model (W.M n) i C (heightScale (m+n)) := by
  rcases W.pieces n i i.property with hc|ha|ha
  · exact Or.inl hc
  · exact Or.inr ha
  · exact Or.inr (ha.model (heightScale_pos _))

theorem step (n : ℕ) : Restricts (W.M n) (W.M (n+1)) := by
  cases n with
  | zero =>
    intro i
    exact ⟨Grid.rawParent W.R W.O 2 (by decide) i,
      Grid.raw_referenceInto W.R W.O 2 (by decide) i,fun _ _ => rfl⟩
  | succ n =>
    change Restricts (Grid.rawMesh W.R W.O (2^(n+1)) (pow_pos (by norm_num) _))
      (Grid.rawMesh W.R W.O (2^(n+1+1)) (pow_pos (by norm_num) _))
    simpa only [pow_succ] using
      raw_restricts W.R W.O (2^(n+1)) 2 (pow_pos (by norm_num) _) (by decide)

theorem slab_tiled (n : ℕ) : Tiled (W.M n) (slab P Q m n) := by
  intro x hx
  rw [W.cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  refine ⟨i,hi,?_⟩
  rw [W.cover]
  exact subset_iUnion (fun j : W.active n => ((W.M n).T j.val).cell) i

theorem filled (T : Tail P Q m (budget C)) (n : ℕ) :
    Tiled (W.M n) (closure (domain P Q m n)) := by
  induction n with
  | zero => exact W.slab_tiled 0
  | succ n ih =>
    intro x hx
    by_cases h : x ∈ domain P Q m n
    · obtain ⟨i,hi,hs⟩ := ih.restrict (W.faces n) (W.step n) x (subset_closure h)
      exact ⟨i,hi,hs.trans ((T.nested n).trans subset_closure)⟩
    obtain ⟨i,hi,hs⟩ := W.slab_tiled (n+1) x ⟨hx,h⟩
    exact ⟨i,hi,hs.trans (Tail.outer P Q m (n+1))⟩

/-- Use the old plain interpolant on the entire closed inside. Only
the common sheet is visible to cells of the next closed annulus. -/
def sample : ℕ → E d → E d
  | 0 => id
  | n+1 => fun x => if x ∈ closure (domain P Q m n)
    then ProxyNodal.assembled (W.M n) id x else x

def chart (n : ℕ) := ProxyNodal.assembled (W.M n) (W.sample n)

theorem sample_cap (T : Tail P Q m (budget C)) (n : ℕ)
    {p : E d} (hp : p ∈ frontier (P.proxy : Set (E d))) :
    W.sample n (P.capSamples Q (m+n) p) = P.capSamples Q (m+n) p := by
  have hx : P.capSamples Q (m+n) p ∈ frontier (domain P Q m n) := by
    rw [T.caps]; exact mem_image_of_mem _ hp
  cases n with
  | zero => rfl
  | succ n =>
    have hn : P.capSamples Q (m+(n+1)) p ∉ closure (domain P Q m n) := by
      intro h
      rw [(T.opened _).frontier_eq] at hx
      exact hx.2 (T.nested n h)
    simp only [sample,if_neg hn]

theorem plain_cap (n : ℕ) {p : E d}
    (F : CapFace (P := P) Q (m+n) (W.M n) p true) :
    ProxyNodal.assembled (W.M n) id (P.capSamples Q (m+n) p) =
      P.interfaceTrace Q (m+n) p := by
  exact F.agrees (W.faces n) (W.compatible n) id (fun _ _ => rfl)

/-- The outer child cannot lie in an inside old parent, since its
nonempty interior would then be disjoint from a dense open subset.
Every old parent of this child therefore misses the previous sheet. -/
theorem outer_plain (T : Tail P Q m (budget C)) (n : ℕ) :
    EqOn (W.chart n) (ProxyNodal.assembled (W.M n) id) (slab P Q m (n+1)) := by
  intro x hx
  obtain ⟨j,hj,hs⟩ := W.slab_tiled (n+1) x hx
  obtain ⟨i,hi⟩ := (W.step n).parent j
  have ho : ¬ ((W.M n).T i).cell ⊆ closure (domain P Q m n) := by
    intro h
    obtain ⟨y,hy⟩ := (W.M (n+1)).interiorsNonempty j
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (h (hi (interior_subset hy))) _ isOpen_interior hy
    exact (hs (interior_subset hz)).2 hz'
  have hmiss := (W.filled T n).exclude (W.faces n) (T.opened n) i ho
  refine plain_on_cell (W.faces n) (W.compatible n) i (W.sample n) ?_ (hi hj)
  intro z hz
  cases n with
  | zero => rfl
  | succ n =>
    have hnot : z ∉ closure (domain P Q m n) := fun h => hmiss hz (T.nested n h)
    simp only [sample,if_neg hnot,id_eq]

theorem trace (T : Tail P Q m (budget C)) (n : ℕ) :
    EqOn (W.chart n) (W.chart (n+1)) (frontier (domain P Q m n)) := by
  have ht := (W.filled T n).restrict (W.faces n) (W.step n)
  have he : EqOn (W.sample (n+1)) (ProxyNodal.assembled (W.M n) id)
      (closure (domain P Q m n)) := by
    intro x hx
    simp only [sample,if_pos hx]
  have h := (W.step n).reproduce (W.faces n) (W.compatible n)
    (W.faces (n+1)) (W.compatible (n+1)) ht id (W.sample (n+1)) he
  intro x hx
  rw [(T.opened n).frontier_eq] at hx
  exact (W.outer_plain T n ⟨subset_closure (T.nested n hx.1),hx.2⟩).trans (h hx.1).symm

/-- The lower-node perturbation is estimated by a *plain* interpolation
at the preceding level. Thus its constant is not iterated. -/
theorem sample_near (T : Tail P Q m (budget C)) (hC : 0 < C) (n : ℕ) (x : E d)
    (hs : x ∈ slab P Q m n) :
    dist (W.sample n x) x ≤ (8*C)*heightScale (m+n)^2 := by
  cases n with
  | zero =>
    change dist x x ≤ _
    rw [dist_self]; positivity
  | succ n =>
    simp only [sample]
    split
    next hc =>
      have hx : x ∈ frontier (domain P Q m n) := by
        rw [(T.opened n).frontier_eq]
        exact ⟨hc,hs.2⟩
      have hmem : x ∈ slab P Q m n := by
        have hx' := frontier_subset_closure hx
        cases n with
        | zero => exact hx'
        | succ j =>
          rw [(T.opened _).frontier_eq] at hx
          exact ⟨hx',fun h => hx.2 (T.nested j (subset_closure h))⟩
      rw [W.cover] at hmem
      obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
      have hM : Model (W.M n) i C (heightScale (m+n)) := by
        rcases W.alternatives n i with ⟨_,j,hj⟩|h
        · have hy : x ∈ ((Q.mesh m).T j).cell := by rw [← hj]; exact hi
          have hp : x ∈ closure (P.proxy : Set (E d)) := by
            rw [(Q.mesh m).cover]
            exact mem_iUnion.mpr ⟨j,hy⟩
          rw [(T.opened n).frontier_eq] at hx
          exact (hx.2 (T.inner n hp)).elim
        · exact h
      have hh := (hM.secants hC (heightScale_pos _).le
        (W.faces n) (W.compatible n) id (a := 0) le_rfl (by simp)).1 x hi
      refine hh.trans_eq ?_
      rw [← Nat.add_assoc m n 1,heightScale_succ]
      ring
    next => rw [dist_self]; positivity

theorem local_bounds (T : Tail P Q m (budget C)) (hC : 0 < C)
    (n : ℕ) (i : W.active n) :
    (∀ x ∈ ((W.M n).T i).cell, dist (W.chart n x) x ≤ infDist x (Ω : Set (E d))ᶜ / 4) ∧
    LipschitzOnWith (1/2 : ℝ≥0) (fun x => W.chart n x - x) ((W.M n).T i).cell := by
  rcases W.alternatives n i with ⟨hn,hcopy⟩|hM
  · subst n
    obtain ⟨j,hj⟩ := hcopy
    have hp {x : E d} (hx : x ∈ ((W.M 0).T i).cell) :
        x ∈ ((Q.mesh m).T j).cell := by rw [← hj]; exact hx
    have he {x : E d} (hx : x ∈ ((W.M 0).T i).cell) :
        W.chart 0 x = Prism.assembled (Q.mesh m) x := by
      have hr := PrismProxy.same_secants (W.M 0) (Q.mesh m) hj
        (((Q.mesh m).T j).mapsInverse (hp hx))
      change ProxyNodal.assembled (W.M 0) id x = _
      rw [ProxyNodal.assembled_on_cell _ (W.faces 0) (W.compatible 0) i id hx,
        Prism.assembled_on_cell _ (Q.unchanged m).faceToFace (Q.unchanged m).compatible j (hp hx)]
      change Prism.referenceSecant (W.M 0) i (((W.M 0).T i).inverse x) =
        Prism.referenceSecant (Q.mesh m) j (((Q.mesh m).T j).inverse x)
      rw [hj]
      exact hr
    constructor
    · intro x hx
      rw [he hx]
      apply T.proxy_size
      rw [(Q.mesh m).cover]
      exact mem_iUnion.mpr ⟨j,hp hx⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (W.chart 0 x - x) (W.chart 0 y - y) ≤ _
    rw [he hx,he hy]
    exact (T.proxy_lip j).dist_le_mul x (hp hx) y (hp hy)
  obtain ⟨hv,hl⟩ := hM.secants hC (heightScale_pos _).le
    (W.faces n) (W.compatible n) (W.sample n) (a := 8*C) (by positivity)
    (fun a => W.sample_near T hC n _ (by
      rw [W.cover]
      exact mem_iUnion.mpr ⟨i,CompatibleNodal.physicalVertex_mem (W.M n) i a⟩))
  constructor
  · intro x hx
    have hmem : x ∈ slab P Q m n := by
      rw [W.cover]
      exact mem_iUnion.mpr ⟨i,hx⟩
    apply le_trans _ (T.gap n x (Tail.outer P Q m n hmem))
    exact (hv x hx).trans (mul_le_mul_of_nonneg_right
      (show 8*C + 2*C ≤ budget C by unfold budget; nlinarith [sq_nonneg C]) (sq_nonneg _))
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  refine (hl x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  exact (mul_le_mul_of_nonneg_right
    (show (8*C+C)*C+C ≤ budget C by unfold budget; nlinarith)
    (heightScale_pos _).le).trans (T.small n)

def prescription (T : Tail P Q m (budget C)) (hC : 0 < C) :
    Prescription P Q m (budget C) where
  tail := T
  value := W.chart
  trace := W.trace T
  index n := W.active n
  finite _ := inferInstance
  cell n i := ((W.M n).T i).cell
  closed n i := ((W.M n).T i).compactCell.isClosed
  cover := W.cover
  size n i := (W.local_bounds T hC n i).1
  lip n i := (W.local_bounds T hC n i).2

end Layout
end RitzPk.Completion.Public.Annular
