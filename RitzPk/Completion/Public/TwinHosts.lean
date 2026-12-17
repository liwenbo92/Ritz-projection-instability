import RitzPk.Completion.Geometry.ChamberSeparated
import RitzPk.Completion.Public.ReturnMetric
import RitzPk.Completion.Public.TwinTransfer

/-!
# One collection of closed hosts for every choice of clocks and degree

Only the initial reservoir enters. Different witnesses for its affine
chart agree on the entire reservoir. We can thus use one reference
frame for separation and local finiteness of the physical sets.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry PersistentReference Chamber.Digits
open SeedGrid Set Metric Filter
open scoped Classical Topology

variable {n i j m : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}

def frame (T : Chart I) : Transition.Point (n+1) → E (n+1) :=
  T.f ∘ macroReferenceMap I.basis

theorem frame_inj (T : Chart I) : Function.Injective (frame T) :=
  T.f.injective.comp (macroReferenceMap_injective I.basis)

theorem frame_image (T : Chart I) : frame T '' Chamber.base (n+1) = I.support := by
  rw [frame,Set.image_comp]
  exact (congrArg (fun S => T.f '' S)
    (macroReferenceMap_image_orderedUnitSimplex I.basis)).trans T.support

theorem frame_agrees (T V : Chart I) :
    EqOn (frame T) (frame V) (Chamber.base (n+1)) := by
  intro x hx
  have h : macroReferenceMap I.basis x ∈ affineBasisHull I.basis :=
    (macroReferenceMap_image_orderedUnitSimplex I.basis).subset (mem_image_of_mem _ hx)
  rw [Grid.InitialReservoir.basis,orderedReferenceBasis_hull] at h
  have hi := I.subdivision.referenceInto I.cell h
  exact (T.parent hi).symm.trans (V.parent hi)

theorem hostAt_cell (T : Chart I) (hm : n+1+5 ≤ m) :
    hostAt T m = frame T '' Transition.cell (address (n+1) 0 hm true)
      (Equiv.refl (Fin (n+1))) := by
  let v := address (n+1) 0 hm true
  let A := macroGridCellBasis I.basis (2^m) (Transition.count_pos m) v
    (Equiv.refl (Fin (n+1)))
  have h (i : Fin (n+1+1)) :
      A i = shiftAt I m true + dyadic m • I.basis i := by
    have he := (Active.start I).position_step hm true i
    rw [Nat.zero_add] at he
    exact he
  rw [hostAt_eq,← translated_hull A I.basis _ m h,frame,Set.image_comp]
  exact congrArg (fun S => T.f '' S)
    (macroGridCellBasis_carrier I.basis (2^m) (Transition.count_pos m) v (Equiv.refl _))

theorem hostBox_inside (hm : n+1+5 ≤ m) :
    hostBox (n+1) m hm ⊆ Chamber.base (n+1) :=
  fun x hx => interior_subset (((deep (n+1) 0 hm true x hx).mono (by norm_num :
    (4:ℝ) ≤ 8)).inside)

theorem hostAt_cover (T V : Chart I) (hm : n+1+5 ≤ m) :
    hostAt T m ⊆ frame V '' hostBox (n+1) m hm := by
  rw [hostAt_cell T hm]
  refine (Set.image_mono (Transition.cell_subset _ _)).trans ?_
  exact ((frame_agrees T V).mono (hostBox_inside hm)).image_eq.subset

theorem hostAt_subset (T : Chart I) (hm : n+1+5 ≤ m) :
    hostAt T m ⊆ I.support :=
  (hostAt_cover T T hm).trans ((Set.image_mono (hostBox_inside hm)).trans (frame_image T).subset)

theorem hostAt_disjoint (T V : Chart I) (hi : n+1+5 ≤ i) (hj : n+1+5 ≤ j) (hne : i ≠ j) :
    Disjoint (hostAt T i) (hostAt V j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,hu,rfl⟩ := hostAt_cover T T hi hx
  obtain ⟨v,hv,e⟩ := hostAt_cover V T hj hy
  exact disjoint_left.mp (hostBox_disjoint (by omega) hi hj hne) hu (frame_inj T e ▸ hv)

def centerLimit (T : Chart I) := frame T (limitPoint (n+1))

theorem limit_inside (T : Chart I) : centerLimit T ∈ (Ω : Set (E (n+1))) :=
  I.support_inside ((frame_image T).subset
    (mem_image_of_mem _ (interior_subset (limitPoint_inside (n+1)))))

theorem limit_misses (T V : Chart I) (hm : n+1+5 ≤ m) : centerLimit T ∉ hostAt V m := by
  intro h
  obtain ⟨x,hx,e⟩ := hostAt_cover V T hm h
  have h' : x = limitPoint (n+1) := frame_inj T e
  exact limitPoint_notMem (by omega : 0 < n+1) hm (h' ▸ hx)

theorem hostAt_finite (T : Chart I) (V : ℕ → Chart I) (level : ℕ → ℕ)
    (hl : ∀ j, n+1+5 ≤ level j) (hinj : Function.Injective level)
    (x : E (n+1)) (hx : x ≠ centerLimit T) :
    ∃ U : Set (E (n+1)), IsOpen U ∧ x ∈ U ∧
      {j : ℕ | ∃ y ∈ U, y ∈ hostAt (V j) (level j)}.Finite := by
  let ε := dist x (centerLimit T) / 3
  have hp : 0 < ε := div_pos (dist_pos.mpr hx) (by norm_num)
  have hc : Continuous (frame T) :=
    T.f.toAffineMap.continuous_of_finiteDimensional.comp
      (macroReferenceMap I.basis).continuous_of_finiteDimensional
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := limitPoint (n+1))) ε hp
  have ht : Tendsto (fun m => 4 * dyadic m) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (4:ℝ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  have hf : {j : ℕ | level j ≤ M}.Finite := (Set.finite_Iic M).preimage hinj.injOn
  refine ⟨ball x ε,isOpen_ball,mem_ball_self hp,hf.subset ?_⟩
  rintro j ⟨y,hy,h⟩
  by_contra hlarge
  obtain ⟨u,hu,rfl⟩ := hostAt_cover (V j) T (hl j) h
  have hδ' : dist u (limitPoint (n+1)) < δ :=
    (hostBox_dist (hl j) hu).trans_lt (hM _ (le_of_not_ge hlarge))
  have h1 : dist (frame T u) (centerLimit T) < ε := hc' hδ'
  have h2 : dist x (frame T u) < ε := by simpa only [mem_ball,dist_comm] using hy
  dsimp only [ε] at h1 h2
  linarith [dist_triangle x (frame T u) (centerLimit T),dist_pos.mpr hx]

end RitzPk.Completion.Public.PolynomialHistory.Twin
