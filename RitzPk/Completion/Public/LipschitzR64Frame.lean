import RitzPk.Completion.Public.LipschitzR64Metric
import RitzPk.Completion.Public.LipschitzAnnularImage

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Filter
open RitzPk.Completion.Geometry PersistentReference
open scoped Classical Topology NNReal

variable {d t : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m n : ℕ} {A C : ℝ} {B : Fin t → AffineBasis (Fin (d+1)) ℝ (E d)}

def core (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) :
    ℕ → Set (E d)
  | 0 => domain P Q m 0
  | n+1 => domain P Q m (n+1) \ closure (domain P Q m n)

/-- Regular openness of the preceding inner domain is what makes the
whole lower seam visible from the strict slab. -/
theorem Tail.dense (T : Tail P Q m C) (n : ℕ) :
    slab P Q m n ⊆ closure (core P Q m n) := by
  cases n with
  | zero => exact Subset.rfl
  | succ n =>
    intro x hx
    apply mem_closure_iff.mpr
    intro V hV hv
    by_cases hi : x ∈ closure (domain P Q m n)
    · have hc : x ∈ closure ((closure (domain P Q m n))ᶜ) := by
        rw [closure_compl,T.regular]
        exact hx.2
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hc _ (hV.inter (T.opened (n+1)))
        ⟨hv,T.nested n hi⟩
      exact ⟨y,hy.1,hy.2,hy'⟩
    · have hc : IsClosed (closure (domain P Q m n)) := isClosed_closure
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx.1 _
        (hV.inter hc.isOpen_compl) ⟨hv,hi⟩
      exact ⟨y,hy.1,hy',hy.2⟩

theorem Tail.core_inside (T : Tail P Q m C) (n : ℕ) :
    core P Q m n ⊆ (Ω : Set (E d)) := by
  cases n with
  | zero => exact subset_closure.trans (T.inside 0)
  | succ n => exact fun _ hx => T.inside (n+1) (subset_closure hx.1)

local notation "Δ" => orderedUnitSimplex (Equiv.refl (Fin d))

/-- True depth is zero on the real frontier. At positive dyadic depth,
the two weak inequalities put the point on the correct side of the
actual graph. The formulation includes equality on all lower faces. -/
structure Depth (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (b : AffineBasis (Fin (d+1)) ℝ (E d)) (f : E d → E d)
    (j : Fin d) : Prop where
  top : ∀ x ∈ Δ, x j = 0 → f (macroReferenceMap b x) ∈ frontier (Ω : Set (E d))
  shallow : ∀ n : ℕ, ∀ x ∈ Δ, (2:ℝ)^n * x j ≤ 1 →
    f (macroReferenceMap b x) ∉ domain P Q m n
  deep : ∀ n : ℕ, ∀ x ∈ Δ, 1 ≤ (2:ℝ)^n * x j →
    f (macroReferenceMap b x) ∈ closure (domain P Q m n)

variable {b : AffineBasis (Fin (d+1)) ℝ (E d)} {j : Fin d} {f : E d → E d}

theorem local_depth (q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n))
    (j : Fin d) {z : E d}
    (hz : z ∈ affineBasisHull (macroGridBases b (2^n) (pow_pos (by norm_num) n) q)) :
    ∃ x ∈ Δ, macroReferenceMap b x = z ∧
      ((q.val.1 j).val : ℝ) ≤ (2:ℝ)^n * x j ∧
      (2:ℝ)^n * x j ≤ ((q.val.1 j).val : ℝ) + 1 := by
  change z ∈ convexHull ℝ (range (macroGridCellBasis b (2^n)
    (pow_pos (by norm_num) n) q.val.1 q.val.2)) at hz
  rw [macroGridCellBasis_carrier] at hz
  obtain ⟨x,hx,he⟩ := hz
  have h := ((mem_gridCell_iff_localOrdered _ (pow_pos (by norm_num) n)
    q.val.1 q.val.2 x).mp hx).1 j
  change 0 ≤ (↑((2:ℕ)^n) : ℝ) * x j - ((q.val.1 j).val : ℝ) ∧
    (↑((2:ℕ)^n) : ℝ) * x j - ((q.val.1 j).val : ℝ) ≤ 1 at h
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  refine ⟨x,ordered_gridCell_subset _ _ _ _ q.property hx,he,sub_nonneg.mp h.1,?_⟩
  linarith only [h.2]

theorem Depth.first (D : Depth P Q m b f j)
    (q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n))
    (hq : (q.val.1 j).val = 1) :
    MapsTo f (affineBasisHull (macroGridBases b (2^n) (pow_pos (by norm_num) n) q))
      (slab P Q m n) := by
  cases n with
  | zero =>
    have h := (q.val.1 j).isLt
    change (q.val.1 j).val < 1 at h
    omega
  | succ n =>
    intro z hz
    obtain ⟨x,hx,rfl,hl,hu⟩ := local_depth (b := b) q j hz
    rw [hq,Nat.cast_one] at hl hu
    refine ⟨D.deep _ _ hx hl,D.shallow _ _ hx ?_⟩
    rw [pow_succ] at hu
    linarith only [hu]

theorem Depth.only_first (D : Depth P Q m b f j)
    (q : OrderedGridCellLabel d (2^(n+1)) (pow_pos (by norm_num) (n+1)))
    {z : E d}
    (hz : z ∈ affineBasisHull (macroGridBases b (2^(n+1)) (pow_pos (by norm_num) _) q))
    (hy : f z ∈ core P Q m (n+1)) : (q.val.1 j).val = 1 := by
  obtain ⟨x,hx,rfl,hl,hu⟩ := local_depth (b := b) q j hz
  have h₁ : 1 < (2:ℝ)^(n+1)*x j :=
    lt_of_not_ge (fun h => D.shallow _ _ hx h hy.1)
  have h₂ : (2:ℝ)^n*x j < 1 :=
    lt_of_not_ge (fun h => hy.2 (D.deep n _ hx h))
  have hpos : 0 < ((q.val.1 j).val : ℝ) := by linarith only [h₁,hu]
  have hsmall : ((q.val.1 j).val : ℝ) < 2 := by
    rw [pow_succ (2 : ℝ)] at hl
    linarith only [hl,h₂]
  have ha : 0 < (q.val.1 j).val := by exact_mod_cast hpos
  have hb : (q.val.1 j).val < 2 := by exact_mod_cast hsmall
  omega

/-- The only finite list of reference bases here is that of collar
cells before raw refinement. The body may have arbitrary references. -/
structure Frame (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (A : ℝ) (B : Fin t → AffineBasis (Fin (d+1)) ℝ (E d)) where
  R : FixedRealization Ω
  O : Order R.mesh
  classify : ∀ p,
    let T := R.mesh.T p
    let b := orderedReferenceBasis R.mesh O p
    (T.cell ⊆ slab P Q m 0 ∧
      ((∃ i, T = (Q.mesh m).T i) ∨ Model R.mesh p A (heightScale m))) ∨
    ∃ j : Fin d, Depth P Q m b T.forward j ∧ (∃ a, b = B a) ∧
      Scaled T.forward T.refCell (heightScale m) A ∧
      ∀ n, ∀ q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n),
        (q.val.1 j).val = 1 →
        Sloped P Q T.forward (affineBasisHull (Grid.bases R.mesh O p (2^n)
          (pow_pos (by norm_num) n) q))

namespace Frame
variable (F : Frame P Q m A B)

abbrev mesh (n : ℕ) := net F.R F.O n

def chosen (C : ℝ) (n : ℕ) : Set (Fin (F.mesh n).n) :=
  {i | ((F.mesh n).T i).cell ⊆ slab P Q m n ∧
    ((n = 0 ∧ ∃ j, (F.mesh n).T i = (Q.mesh m).T j) ∨
      Model (F.mesh n) i C (heightScale (m+n)))}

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

theorem fill_zero (hAC : A ≤ C) (x : E d) (hx : x ∈ core P Q m 0)
    (p : Fin F.R.mesh.n) (hp : x ∈ (F.R.mesh.T p).cell) : p ∈ F.chosen C 0 := by
  rcases F.classify p with ⟨hs,hp'⟩ | ⟨j,hj,_⟩
  · refine ⟨hs,?_⟩
    rcases hp' with h | h
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr (h.weaken hAC (heightScale_pos m).le)
  have hi := (F.R.mesh.T p).mapsInverse hp
  rw [← orderedReferenceBasis_hull F.R.mesh F.O p,affineBasisHull,
    ← macroReferenceMap_image_orderedUnitSimplex] at hi
  obtain ⟨y,hy,he⟩ := hi
  have hu := hj.shallow 0 y hy (by simpa only [pow_zero,one_mul] using (hy.1 j).2)
  rw [he,(F.R.mesh.T p).rightInverse hp] at hu
  exact (hu hx).elim

theorem fill_positive (T : Tail P Q m (budget C))
    (hstrip : ∀ (n : ℕ) (M : MappedMesh Ω) (i : Fin M.n),
      (∃ a : Fin t, ∃ q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n),
        (M.T i).refCell = affineBasisHull
          (macroGridBases (B a) (2^n) (pow_pos (by norm_num) n) q)) →
      Scaled (M.T i).forward (M.T i).refCell (heightScale m) A →
      Sloped P Q (M.T i).forward (M.T i).refCell →
      Model M i C (heightScale (m+n)))
    (n : ℕ) (x : E d) (hx : x ∈ core P Q m (n+1))
    (i : Fin (F.mesh (n+1)).n) (hi : x ∈ ((F.mesh (n+1)).T i).cell) :
    i ∈ F.chosen C (n+1) := by
  obtain ⟨p,q,href,hf⟩ := F.owner n i
  let b := orderedReferenceBasis F.R.mesh F.O p
  have hsub : ((F.mesh (n+1)).T i).refCell ⊆ (F.R.mesh.T p).refCell := by
    rw [href,← orderedReferenceBasis_hull F.R.mesh F.O p]
    exact macroGridCellBasis_carrier_subset_macro b _ _ q.val.1 q.val.2 q.property
  have hx' := ((F.mesh (n+1)).T i).mapsInverse hi
  have hy := ((F.mesh (n+1)).T i).rightInverse hi
  rw [hf] at hy
  rcases F.classify p with ⟨hs,_⟩ | ⟨j,hj,⟨a,ha⟩,hscale,hcoord⟩
  · have ho := hs ((F.R.mesh.T p).mapsForward (hsub hx'))
    rw [hy] at ho
    exact (hx.2 (closure_mono (T.monotone (Nat.zero_le n)) ho)).elim
  rw [href] at hx'
  have h1 : (q.val.1 j).val = 1 := hj.only_first q hx' (by rw [hy]; exact hx)
  refine ⟨?_,Or.inr (hstrip (n+1) (F.mesh (n+1)) i ?_ ?_ ?_)⟩
  · rw [← FixedChart.forward_image,hf,href]
    exact (hj.first q h1).image_subset
  · refine ⟨a,q,?_⟩
    rw [← ha]
    exact href
  · rw [hf]
    exact fun y h₁ z h₂ => hscale y (hsub h₁) z (hsub h₂)
  · rw [hf,href]
    exact hcoord _ q h1

include F in
/-- On strict slabs *every* cell through the point is admissible.
On the closed slab one witness suffices. -/
theorem layout (T : Tail P Q m (budget C)) (hAC : A ≤ C)
    (hstrip : ∀ (n : ℕ) (M : MappedMesh Ω) (i : Fin M.n),
      (∃ a : Fin t, ∃ q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n),
        (M.T i).refCell = affineBasisHull
          (macroGridBases (B a) (2^n) (pow_pos (by norm_num) n) q)) →
      Scaled (M.T i).forward (M.T i).refCell (heightScale m) A →
      Sloped P Q (M.T i).forward (M.T i).refCell →
      Model M i C (heightScale (m+n))) :
    Nonempty (Layout P Q m C) := by
  refine ⟨{
    R := F.R
    O := F.O
    active := F.chosen C
    pieces := fun _ _ hi => hi.2.imp_right Or.inl
    alignment := F.aligned
    cover := ?_ }⟩
  · intro n
    refine Subset.antisymm ((T.dense n).trans (closure_minimal ?_ ?_)) ?_
    · intro x hx
      have hm := subset_closure (T.core_inside n hx)
      rw [(F.mesh n).cover] at hm
      obtain ⟨i,hi⟩ := mem_iUnion.mp hm
      have hgood : i ∈ F.chosen C n := by
        cases n with
        | zero => exact F.fill_zero hAC x hx i hi
        | succ n => exact F.fill_positive T hstrip n x hx i hi
      exact mem_iUnion.mpr ⟨⟨i,hgood⟩,hi⟩
    · exact isClosed_iUnion_of_finite (fun i => ((F.mesh n).T i.val).compactCell.isClosed)
    · exact iUnion_subset (fun i => i.property.1)

end Frame

def HasFrames (Ω : TopologicalSpace.Opens (E d)) : Prop :=
  ∃ P : FixedFlowHeight Ω, ∃ Q : SurfaceP1Hierarchy P.proxy,
    ∃ t : ℕ, ∃ B : Fin t → AffineBasis (Fin (d+1)) ℝ (E d),
      ∃ A : ℝ, 0 < A ∧ ∀ N, ∃ m, N ≤ m ∧ Nonempty (Frame P Q m A B)

theorem HasFrames.layouts (hd : 2 ≤ d) (H : HasFrames Ω) : HasLayouts Ω := by
  obtain ⟨P,Q,t,B,A,ha,hf⟩ := H
  obtain ⟨C,hAC,hC⟩ := slope_models P Q (by omega) B ha
  have hc := ha.trans_le hAC
  have hb : 0 < budget C := by unfold budget; positivity
  obtain ⟨n,hn⟩ := eventually_atTop.mp (fine_tail hd P Q (budget C) hb)
  refine ⟨P,Q,C,hc,?_⟩
  intro N
  obtain ⟨m,hm,⟨F⟩⟩ := hf (max n N)
  exact ⟨m,(le_max_right _ _).trans hm,
    F.layout (hn m ((le_max_left _ _).trans hm)) hAC (hC m)⟩

end RitzPk.Completion.Public.Annular
