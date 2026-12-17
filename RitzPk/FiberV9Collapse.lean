import RitzPk.HeightV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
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
namespace Fiber
open Foot Inter FullMappedNodal PolynomialNodal

variable {i : Fin A.n} {U : Steps.Tile M m}

variable {d q : ℕ}
theorem map_lattice (hq : 0 < q) (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (T : E d →ᵃ[ℝ] E d) (σ : Fin (d+1) → Fin (d+1))
    (h : ∀ i, T (b i) = b (σ i)) (a : BaryIndex d q) :
    ∃ w : BaryIndex d q, T (latticeNode b a) = latticeNode b w := by
  let counts (j : Fin (d+1)) := ∑ i with σ i = j, mass a i
  have hn : ∑ j, counts j = q :=
    (Finset.sum_fiberwise Finset.univ σ (mass a)).trans (mass_sum a)
  have hle (j) : counts j ≤ q :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (counts i)) (Finset.mem_univ j)).trans_eq hn
  let w : BaryIndex d q := ⟨fun j => ⟨counts j,Nat.lt_succ_of_le (hle j)⟩,hn⟩
  refine ⟨w,?_⟩
  unfold latticeNode
  rw [← Finset.univ.affineCombination_eq_linear_combination b _ (mass_real_sum a hq),
    Finset.univ.map_affineCombination _ _ (mass_real_sum a hq) T,
    Finset.univ.affineCombination_eq_linear_combination _ _ (mass_real_sum a hq)]
  rw [← Finset.sum_fiberwise Finset.univ σ]
  apply Finset.sum_congr rfl
  intro j _
  change _ = ((↑(∑ i with σ i = j, mass a i) : ℝ)/(q:ℝ)) • b j
  rw [Nat.cast_sum,Finset.sum_div,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.comp_apply,h,(Finset.mem_filter.mp hi).2]

theorem constant (hq : 0 < q) (b : AffineBasis (Fin (n+2)) ℝ (E (n+1)))
    (c : AffineBasis (Fin (n+1)) ℝ (Fin n → ℝ))
    (F : E (n+1) →ᵃ[ℝ] (Fin n → ℝ)) (h : range (F ∘ b) = range c)
    (p : totalDegreeSpace (n+1) q)
    (hv : ∀ a a' : BaryIndex (n+1) q, F (latticeNode b a) = F (latticeNode b a') →
      p.val (latticeNode b a) = p.val (latticeNode b a')) :
    ∀ x y, F x = F y → p.val x = p.val y := by
  have ht (j) : ∃ k, F (b k) = c j := h.symm.subset (mem_range_self j)
  choose t ht using ht
  have hs (k) : ∃ j, c j = F (b k) := h.subset (mem_range_self k)
  choose s hs using hs
  let G := RitzMain.Geometry.AffineInterpolation.nodal c (b ∘ t)
  let T := G.comp F
  have he (k) : T (b k) = b (t (s k)) := by
    change G (F (b k)) = _
    rw [← hs]
    exact nodal_vertex _ _ _
  have hinv : F.comp G = AffineMap.id ℝ _ := by
    apply AffineMap.ext_on c.tot
    rintro _ ⟨j,rfl⟩
    change F (G (c j)) = c j
    rw [show G (c j) = b (t j) from nodal_vertex _ _ _,ht]
  have eq : p = ⟨p.val ∘ T,totalDegree_comp_affine p.property T⟩ := by
    apply latticeEval_injective b hq
    funext a
    change p.val (latticeNode b a) = p.val (T (latticeNode b a))
    obtain ⟨w,hw⟩ := map_lattice hq b T (t ∘ s) he a
    rw [hw]
    apply hv
    rw [← hw]
    exact (DFunLike.congr_fun hinv (F (latticeNode b a))).symm
  intro x y hxy
  have hp := congrArg Subtype.val eq
  exact (congrFun hp x).trans ((congrArg (p.val ∘ G) hxy).trans (congrFun hp y).symm)

end Fiber
end RitzPk.FitV9.Tube.Fold
end
