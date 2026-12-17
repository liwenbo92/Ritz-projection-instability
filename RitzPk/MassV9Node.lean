import RitzPk.TideV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open scoped Classical Topology NNReal ContDiff
variable {n m : ℕ} {D O : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O} {L : Layer D O M m} {A : Batch D L.G}
attribute [local instance] ord
namespace Foot

variable {i : Fin A.n} {U : Steps.Tile M m}

def faceNode {q : ℕ} (c : AffineBasis (Fin (n+1)) ℝ (Fin n → ℝ)) (a : BaryIndex n q) :=
  ∑ j, ((mass a j : ℝ)/(q:ℝ)) • c j

theorem group_mass {q : ℕ} (hq : 0 < q) (b : AffineBasis (Fin (n+2)) ℝ (E (n+1)))
    (c : AffineBasis (Fin (n+1)) ℝ (Fin n → ℝ))
    (A : E (n+1) →ᵃ[ℝ] (Fin n → ℝ)) (σ : Fin (n+2) → Fin (n+1))
    (h : ∀ i, A (b i) = c (σ i)) (a : BaryIndex (n+1) q) :
    ∃ w : BaryIndex n q, A (latticeNode b a) = faceNode c w ∧
      ∀ j, mass w j = ∑ i with σ i = j, mass a i := by
  let counts (j : Fin (n+1)) := ∑ i with σ i = j, mass a i
  have hn : ∑ j, counts j = q :=
    (Finset.sum_fiberwise Finset.univ σ (mass a)).trans (mass_sum a)
  have hle (j) : counts j ≤ q :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (counts i)) (Finset.mem_univ j)).trans_eq hn
  let w : BaryIndex n q := ⟨fun j => ⟨counts j,Nat.lt_succ_of_le (hle j)⟩,hn⟩
  refine ⟨w,?_,fun _ => rfl⟩
  unfold latticeNode faceNode
  rw [← Finset.univ.affineCombination_eq_linear_combination b _ (mass_real_sum a hq),
    Finset.univ.map_affineCombination _ _ (mass_real_sum a hq) A,
    Finset.univ.affineCombination_eq_linear_combination _ _ (mass_real_sum a hq)]
  rw [← Finset.sum_fiberwise Finset.univ σ]
  apply Finset.sum_congr rfl
  intro j _
  change _ = ((↑(∑ i with σ i = j, mass a i) : ℝ)/(q:ℝ)) • c j
  rw [Nat.cast_sum,Finset.sum_div,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.comp_apply,h,(Finset.mem_filter.mp hi).2]

def Nodes (A : Batch D L.G) (i : Fin A.n) (U : Steps.Tile M m) (e : (Fin (n+1)) ↪o U.face)
    (l : ℕ) (b : AffineBasis (Fin (n+2)) ℝ (E (n+1))) : Prop :=
  ∃ (N : ℕ) (hN : 0 < N) (w : OrderedGridCellLabel n N hN)
    (σ : Fin (n+2) → Fin (n+1)), N = 2^l ∧ Function.Surjective σ ∧
    ∀ q : ℕ, 0 < q → ∀ a : BaryIndex (n+1) q, ∃ r : BaryIndex n q,
      projection A i (latticeNode b a) =
        tangent U e (faceNode (gridCellBasis N hN w.val.1 w.val.2) r) ∧
      ∀ j, mass r j = ∑ k with σ k = j, mass a k

theorem nodes (Y : L.Start A) (hi : A.nodes i = U.nodes L.r)
    {e : (Fin (n+1)) ↪o U.face} {p : Fin (n+1)} (he : e p = U.pivot)
    {l : ℕ} {S : RawSubdivision A.fixed} {P : Order S.mesh} {t : Fin S.mesh.n}
    (ht : S.parent t = i) (h : State.Direct Y.order l S P t) :
    Nodes (L := L) A i U e l (orderedReferenceBasis S.mesh P t) := by
  obtain ⟨N,hN,⟨⟨v,π⟩,had⟩,hz,hb,_⟩ := h
  rw [ht] at hb
  let b := orderedReferenceBasis A.fixed.mesh Y.order i
  let c := gridCellBasis N hN (fun j => v (p.succAbove j)) (deletePermutation p π)
  let f := (InitialStair.deletion p).toAffineMap.comp (macroReferenceInverse b)
  let B := orderedReferenceBasis S.mesh P t
  have hv : f ∘ B = deleteCoordinate p ∘ (gridCellBasis N hN v π) := by
    funext j
    unfold B
    rw [hb]
    change deleteCoordinate p (macroReferenceInverse b (macroGridCellBasis b N hN v π j)) = _
    rw [macroGridCellBasis_apply,macroReferenceInverse_map]
    rfl
  have hr : range (f ∘ B) = range c := by
    rw [hv,range_comp,deleteCoordinate_gridCellBasis_range]
  have hall (j) : ∃ k, c k = f (B j) := hr.subset (mem_range_self j)
  choose σ hσ using hall
  have hs : Function.Surjective σ := by
    intro j
    obtain ⟨k,hk⟩ := hr.symm.subset (mem_range_self j)
    exact ⟨k,c.ind.injective ((hσ k).trans hk)⟩
  refine ⟨N,hN,⟨(_, _),orderedCellAdmissible_deleteCoordinate p N hN v π had⟩,σ,hz,hs,?_⟩
  intro q hq a
  obtain ⟨r,hr',hm⟩ := group_mass hq B c f σ (fun j => (hσ j).symm) a
  refine ⟨r,?_,hm⟩
  rw [projection,formula Y hi he]
  exact congrArg (tangent U e) hr'

end Foot
end RitzPk.FitV9.Tube.Fold
end
