import RitzPk.Completion.Planar.FullTrialEnergy
import RitzPk.Geometry.CanonicalDualSobolev

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open RitzMain.Geometry.OrderedRefinement
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem PhysicalModel.frameTriangles_aeDisjoint (R : PhysicalModel alpha p) :
    Pairwise (fun i j : Fin 18 => AEDisjoint volume
      (frameTriangle alpha p i) (frameTriangle alpha p j)) := by
  intro i j hij
  rw [← R.frameCells_eq i,← R.frameCells_eq j]
  exact boundaryFittedTopCells_aeDisjoint R.geometry.frameMesh
    (fun h => hij (R.frameIndex.injective h))

/-- AE-disjoint pieces inside one containing cell are counted exactly
once. Both closed boundaries are kept; their null intersection is proved
by the original physical mesh, not assumed to be literally empty. -/
theorem collar_pair_integral_le (s t T : Set (E 2))
    (hs : IsCompact s) (ht : IsCompact t) (hdis : AEDisjoint volume s t)
    (hsT : s ⊆ T) (htT : t ⊆ T) (f : E 2 → ℝ)
    (hf : IntegrableOn f T) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ x in s, f x)+(∫ x in t, f x) ≤ ∫ x in T, f x := by
  let cells : Fin 2 → Set (E 2) := ![s,t]
  have hc (i : Fin 2) : IsCompact (cells i) := by
    fin_cases i
    · exact hs
    · exact ht
  have hd : Pairwise (fun i j : Fin 2 => AEDisjoint volume (cells i) (cells j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  have hsub : (⋃ i : Fin 2, cells i) ⊆ T := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    fin_cases i
    · exact hsT hi
    · exact htT hi
  calc
    _ = ∫ x in ⋃ i : Fin 2, cells i, f x := by
      rw [integral_iUnion_ae
        (fun i => (hc i).isClosed.measurableSet.nullMeasurableSet) hd
        (hf.mono_set hsub),tsum_fintype,Fin.sum_univ_two] <;> rfl
    _ ≤ _ := setIntegral_mono_set hf
      (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall (fun x hx => hsub hx))

theorem retainedCollar_pair_energy_le (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha)
    (i j : Fin 10) (hij : i ≠ j)
    (hedge : retainedCollarEdgeIndex i=retainedCollarEdgeIndex j)
    (hcell : retainedCollarCellIndex i=retainedCollarCellIndex j) :
    (∫ y in frameTriangle alpha p (retainedFrameIndex i),
      ‖gradient (retainedCollarPolynomial hk strip R.positive x i).val y‖^2)+
    (∫ y in frameTriangle alpha p (retainedFrameIndex j),
      ‖gradient (retainedCollarPolynomial hk strip R.positive x j).val y‖^2) ≤
      literalCollarCellEnergy hk strip R.positive x
        (retainedCollarEdgeIndex i) (retainedCollarCellIndex i) := by
  have hneq : retainedFrameIndex i ≠ retainedFrameIndex j := by
    intro h
    apply hij
    apply Fin.ext
    exact congrArg (@Fin.val 18) h
  have hc (a : Fin 10) : IsCompact (frameTriangle alpha p (retainedFrameIndex a)) := by
    rw [← R.frameCells_eq]
    exact R.compactCells _
  have hpoly : retainedCollarPolynomial hk strip R.positive x i=
      retainedCollarPolynomial hk strip R.positive x j := by
    unfold retainedCollarPolynomial
    rw [hedge,hcell]
  have hsubj : frameTriangle alpha p (retainedFrameIndex j) ⊆
      physicalCollarCell (literalCollarStart p (retainedCollarEdgeIndex i))
        (literalCollarEdge p (retainedCollarEdgeIndex i))
        (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)) p.epsilon
        (retainedCollarCellIndex i) := by
    rw [hedge,hcell]
    exact retainedFrameCell_subset R.positive he j
  rw [← hpoly]
  exact collar_pair_integral_le _ _ _ (hc i) (hc j)
    (R.frameTriangles_aeDisjoint hneq)
    (retainedFrameCell_subset R.positive he i) hsubj _
    (polynomialGradNormSq_integrableOn
      (retainedCollarPolynomial hk strip R.positive x i).property
      (physicalCollarCell_isCompact _ _ _ _ _)) (fun y => sq_nonneg _)

private theorem sum_retained_pair_bound (f : Fin 10 → ℝ) (g : Fin 4 → Fin 2 → ℝ)
    (hsingle : ∀ i, f i ≤ g (retainedCollarEdgeIndex i) (retainedCollarCellIndex i))
    (hF : f 3+f 4 ≤ g 0 1) (hB : f 5+f 6 ≤ g 3 0) :
    (∑ i : Fin 10, f i) ≤ ∑ e : Fin 4, ∑ i : Fin 2, g e i := by
  have h0 : f 0 ≤ g 1 0 := hsingle 0
  have h1 : f 1 ≤ g 1 1 := hsingle 1
  have h2 : f 2 ≤ g 0 0 := hsingle 2
  have h7 : f 7 ≤ g 3 1 := hsingle 7
  have h8 : f 8 ≤ g 2 0 := hsingle 8
  have h9 : f 9 ≤ g 2 1 := hsingle 9
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+(f 8+f 9)))))))) ≤
    (g 0 0+g 0 1)+((g 1 0+g 1 1)+((g 2 0+g 2 1)+(g 3 0+g 3 1)))
  linarith only [h0,h1,h2,h7,h8,h9,hF,hB]

/-- Each original uncut collar energy is counted once. No assertion that
an arbitrary field on the cut pieces extends to one polynomial is used. -/
theorem retainedCollarEnergy_le_uncut (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha) :
    retainedCollarEnergy hk strip R.positive x ≤
      ∑ e : Fin 4, matchedEnergy (literalPhysicalCollarTrial hk strip R.positive x e)
        (literalPhysicalCollarTrial hk strip R.positive x e) := by
  let f (i : Fin 10) := ∫ y in frameTriangle alpha p (retainedFrameIndex i),
    ‖gradient (retainedCollarPolynomial hk strip R.positive x i).val y‖^2
  let g := literalCollarCellEnergy hk strip R.positive x
  have hsingle (i : Fin 10) : f i ≤ g (retainedCollarEdgeIndex i) (retainedCollarCellIndex i) :=
    retainedCollar_cell_energy_le hk strip R.positive he x i
  have hF : f 3+f 4 ≤ g 0 1 := retainedCollar_pair_energy_le R hk strip he x
    3 4 (by decide) (by decide) (by decide)
  have hB : f 5+f 6 ≤ g 3 0 := retainedCollar_pair_energy_le R hk strip he x
    5 6 (by decide) (by decide) (by decide)
  simp_rw [← literalCollarCellEnergy_sum hk strip R.positive x]
  change (∑ i : Fin 10, f i) ≤ ∑ e : Fin 4, ∑ i : Fin 2, g e i
  exact sum_retained_pair_bound f g hsingle hF hB

theorem retainedCollarEnergy_sharp_bound (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha) :
    retainedCollarEnergy hk strip R.positive x ≤
      p.epsilon*(physicalTrialLeadingCollarCost hk p x+
        p.epsilon*literalCollarError hk strip alpha p x) :=
  (retainedCollarEnergy_le_uncut R hk strip he x).trans
    (literalPhysicalCollars_energy_bound hk strip R.positive (by linarith) x)

/-- The sharp collar coefficient feeds the existing complete physical
trial, with its actual receiver energy and exactly one central child load. -/
theorem fullTrial_response_sharp_upper (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (R.geometry.Trace R.traceGeometry k))
    (hAs : actionSymmetric A) (hA : actionPSD A) (x : PlanarState k alpha) :
    (R.response k hk).response A hA
        ((physicalCoordinates R hk).equiv.symm x) ((physicalCoordinates R hk).equiv.symm x) ≤
      p.epsilon*(physicalTrialLeadingCollarCost hk p x+
        p.epsilon*literalCollarError hk strip alpha p x)+
      receiverInteriorEnergy hk strip R.positive hsg x+
      A ((physicalCoordinates R hk).equiv.symm (physicalTrialCentralState hk p.eta p.epsilon x))
        ((physicalCoordinates R hk).equiv.symm (physicalTrialCentralState hk p.eta p.epsilon x)) := by
  have ht := fullTrial_response_upper R hk strip he hsg A hAs hA x
  have hc := retainedCollarEnergy_sharp_bound R hk strip he x
  linarith

end RitzPk.Completion.Planar
