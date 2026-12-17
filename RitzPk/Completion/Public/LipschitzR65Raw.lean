import RitzPk.Completion.Public.LipschitzR64Frame
import RitzPk.Completion.Public.LipschitzR65RawCore

/-!
# Ordered annular frames on raw reference coordinates

Keep the actual raw simplex and the physical forward representative.
A direct cell model replaces the finite list of normalized bases. The
same depth argument selects the same complete closed strips.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Filter
open RitzPk.Completion.Geometry PersistentReference
open scoped Classical Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m n : ℕ} {A : ℝ}

local notation "Δ" => orderedUnitSimplex (Equiv.refl (Fin d))

structure RawFrame (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (A : ℝ) where
  R : FixedRealization Ω
  O : Order R.mesh
  classify : ∀ p,
    let T := R.mesh.T p
    let b := orderedReferenceBasis R.mesh O p
    (T.cell ⊆ slab P Q m 0 ∧ Model R.mesh p A (heightScale m)) ∨
    ∃ j : Fin d, Depth P Q m b T.forward j ∧
      ∀ (n : ℕ) (q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n)),
        (q.val.1 j).val = 1 → ∀ (M : MappedMesh Ω) (i : Fin M.n),
        (M.T i).refCell = affineBasisHull (Grid.bases R.mesh O p (2^n)
          (pow_pos (by norm_num) n) q) →
        (M.T i).forward = T.forward → Model M i A (heightScale (m+n))

namespace RawFrame
variable (F : RawFrame P Q m A)

abbrev mesh (n : ℕ) := net F.R F.O n

def chosen (n : ℕ) : Set (Fin (F.mesh n).n) :=
  {i | ((F.mesh n).T i).cell ⊆ slab P Q m n ∧ Model (F.mesh n) i A (heightScale (m+n))}

theorem owner (n : ℕ) (i : Fin (F.mesh (n+1)).n) :
    ∃ p, ∃ q : OrderedGridCellLabel d (2^(n+1)) (pow_pos (by norm_num) (n+1)),
      ((F.mesh (n+1)).T i).refCell =
        affineBasisHull (Grid.bases F.R.mesh F.O p (2^(n+1)) (pow_pos (by norm_num) _) q) ∧
      ((F.mesh (n+1)).T i).forward = (F.R.mesh.T p).forward := by
  let N := 2^(n+1)
  have hN : 0 < N := pow_pos (by norm_num) _
  let a := (Grid.enumeration F.R.mesh F.O N hN).symm i
  obtain ⟨q,hq⟩ := Grid.carrier_eq_grid_hull F.R.mesh F.O N hN a
  exact ⟨a.1,q,hq,rfl⟩

theorem aligned (p : Fin F.R.mesh.n) :
    (F.R.mesh.T p).cell ⊆ slab P Q m 0 ∨
    ∃ j : Fin d, (∀ x ∈ Δ, x j = 0 →
      (F.R.mesh.T p).forward (macroReferenceMap (orderedReferenceBasis F.R.mesh F.O p) x) ∈
        frontier (Ω : Set (E d))) ∧
      ∀ n : ℕ, ∀ q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n),
        (q.val.1 j).val = 1 →
        MapsTo (F.R.mesh.T p).forward
          (affineBasisHull (Grid.bases F.R.mesh F.O p (2^n) (pow_pos (by norm_num) n) q))
          (slab P Q m n) := by
  rcases F.classify p with ⟨hs,_⟩ | ⟨j,hj,_⟩
  · exact Or.inl hs
  exact Or.inr ⟨j,hj.top,fun _ _ h => hj.first _ h⟩

theorem fill_zero (x : E d) (hx : x ∈ core P Q m 0)
    (p : Fin F.R.mesh.n) (hp : x ∈ (F.R.mesh.T p).cell) : p ∈ F.chosen 0 := by
  rcases F.classify p with ⟨hs,hp'⟩ | ⟨j,hj,_⟩
  · exact ⟨hs,hp'⟩
  have hi := (F.R.mesh.T p).mapsInverse hp
  rw [← orderedReferenceBasis_hull F.R.mesh F.O p,affineBasisHull,
    ← macroReferenceMap_image_orderedUnitSimplex] at hi
  obtain ⟨y,hy,he⟩ := hi
  have hu := hj.shallow 0 y hy (by simpa only [pow_zero,one_mul] using (hy.1 j).2)
  rw [he,(F.R.mesh.T p).rightInverse hp] at hu
  exact (hu hx).elim

theorem fill_positive (T : Tail P Q m (budget A))
    (n : ℕ) (x : E d) (hx : x ∈ core P Q m (n+1))
    (i : Fin (F.mesh (n+1)).n) (hi : x ∈ ((F.mesh (n+1)).T i).cell) :
    i ∈ F.chosen (n+1) := by
  obtain ⟨p,q,href,hf⟩ := F.owner n i
  let b := orderedReferenceBasis F.R.mesh F.O p
  have hsub : ((F.mesh (n+1)).T i).refCell ⊆ (F.R.mesh.T p).refCell := by
    rw [href,← orderedReferenceBasis_hull F.R.mesh F.O p]
    exact macroGridCellBasis_carrier_subset_macro b _ _ q.val.1 q.val.2 q.property
  have hx' := ((F.mesh (n+1)).T i).mapsInverse hi
  have hy := ((F.mesh (n+1)).T i).rightInverse hi
  rw [hf] at hy
  rcases F.classify p with ⟨hs,_⟩ | ⟨j,hj,hmodel⟩
  · have ho := hs ((F.R.mesh.T p).mapsForward (hsub hx'))
    rw [hy] at ho
    exact (hx.2 (closure_mono (T.monotone (Nat.zero_le n)) ho)).elim
  rw [href] at hx'
  have h1 : (q.val.1 j).val = 1 := hj.only_first q hx' (by rw [hy]; exact hx)
  refine ⟨?_,hmodel (n+1) q h1 (F.mesh (n+1)) i href hf⟩
  rw [← FixedChart.forward_image,hf,href]
  exact (hj.first q h1).image_subset

include F in
theorem layout (T : Tail P Q m (budget A)) : Nonempty (Layout P Q m A) := by
  refine ⟨{
    R := F.R
    O := F.O
    active := F.chosen
    pieces := fun _ _ hi => Or.inr (Or.inl hi.2)
    alignment := F.aligned
    cover := ?_ }⟩
  · intro n
    refine Subset.antisymm ((T.dense n).trans (closure_minimal ?_ ?_)) ?_
    · intro x hx
      have hm := subset_closure (T.core_inside n hx)
      rw [(F.mesh n).cover] at hm
      obtain ⟨i,hi⟩ := mem_iUnion.mp hm
      have hgood : i ∈ F.chosen n := by
        cases n with
        | zero => exact F.fill_zero x hx i hi
        | succ n => exact F.fill_positive T n x hx i hi
      exact mem_iUnion.mpr ⟨⟨i,hgood⟩,hi⟩
    · exact isClosed_iUnion_of_finite (fun i => ((F.mesh n).T i.val).compactCell.isClosed)
    · exact iUnion_subset (fun i => i.property.1)

end RawFrame

def HasRawFrames (Ω : TopologicalSpace.Opens (E d)) : Prop :=
  ∃ P : FixedFlowHeight Ω, ∃ Q : SurfaceP1Hierarchy P.proxy,
    ∃ A : ℝ, 0 < A ∧ ∀ N, ∃ m, N ≤ m ∧ Nonempty (RawFrame P Q m A)

theorem HasRawFrames.layouts (hd : 2 ≤ d) (H : HasRawFrames Ω) : HasLayouts Ω := by
  obtain ⟨P,Q,A,ha,hf⟩ := H
  have hb : 0 < budget A := by unfold budget; positivity
  obtain ⟨n,hn⟩ := eventually_atTop.mp (fine_tail hd P Q (budget A) hb)
  refine ⟨P,Q,A,ha,?_⟩
  intro N
  obtain ⟨m,hm,⟨F⟩⟩ := hf (max n N)
  exact ⟨m,(le_max_right _ _).trans hm,F.layout (hn m ((le_max_left _ _).trans hm))⟩

end RitzPk.Completion.Public.Annular
