import RitzPk.Completion.Planar.SourceMidpointEnergy
import RitzPk.Completion.Core.FacetPathsTopology

/-!
# Exact energy partition of the actual source-cut collars

The six uncut retained triangles are split into their two fixed midpoint
pieces. The common closed edge is shown Haar-null from its two literal
endpoints. A single affine change of variables on each uncut triangle
then transfers that exact partition. The four genuinely source-cut
pieces already have exact whole-cell image identities.

Consequently the sixteen mapped midpoint energies equal the original
ten-cell retained energy for every complete physical gauge field. This
is an equality of actual integrals; it neither counts a cell twice nor
identifies the independent polynomials on a genuine source cut.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def midpointPart : Fin 2 → Fin 2 → Fin 4 := ![![0,1],![2,3]]

theorem midpointPart_parent (i l : Fin 2) : midpointParentCell (midpointPart i l)=i := by
  fin_cases i <;> fin_cases l <;> rfl

private theorem midpointPart_lower (i l : Fin 2) (t : ℝ) :
    RitzPk.Strip.level (midpointPart i l).castSucc t=
      ![![0,(1-t)/2],![1-t,1-t/2]] i l := by
  fin_cases i <;> fin_cases l
  · change 0+0*t=0
    ring
  · change 1/2+(-1/2)*t=(1-t)/2
    ring
  · change 1+(-1)*t=1-t
    ring
  · change 1+(-1/2)*t=1-t/2
    ring

private theorem midpointPart_upper (i l : Fin 2) (t : ℝ) :
    RitzPk.Strip.level (midpointPart i l).succ t=
      ![![(1-t)/2,1-t],![1-t/2,1]] i l := by
  fin_cases i <;> fin_cases l
  · change 1/2+(-1/2)*t=(1-t)/2
    ring
  · change 1+(-1)*t=1-t
    ring
  · change 1+(-1/2)*t=1-t/2
    ring
  · change 1+0*t=1
    ring

theorem midpointPart_union (i : Fin 2) :
    (⋃ l : Fin 2, RitzPk.Strip.shortCell (midpointPart i l))=stripCell i := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    simpa only [midpointPart_parent] using midpointCell_subset (midpointPart i l) hl
  · intro x hx
    fin_cases i
    · change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 at hx
      by_cases hm : x 1 ≤ (1-x 0)/2
      · refine mem_iUnion.mpr ⟨0,?_⟩
        apply (RitzPk.Strip.shortCell_mem _ _).mpr
        refine ⟨⟨hx.1,by linarith [hx.2.1,hx.2.2]⟩,?_,?_⟩
        all_goals norm_num [midpointPart_lower,midpointPart_upper] <;> linarith [hx.2.1]
      · refine mem_iUnion.mpr ⟨1,?_⟩
        apply (RitzPk.Strip.shortCell_mem _ _).mpr
        refine ⟨⟨hx.1,by linarith [hx.2.1,hx.2.2]⟩,?_,?_⟩
        all_goals norm_num [midpointPart_lower,midpointPart_upper] <;> linarith [hx.2.2]
    · change x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1 at hx
      by_cases hm : x 1 ≤ 1-x 0/2
      · refine mem_iUnion.mpr ⟨0,?_⟩
        apply (RitzPk.Strip.shortCell_mem _ _).mpr
        refine ⟨⟨by linarith [hx.2.1,hx.2.2],hx.1⟩,?_,?_⟩
        all_goals norm_num [midpointPart_lower,midpointPart_upper] <;> linarith [hx.2.2]
      · refine mem_iUnion.mpr ⟨1,?_⟩
        apply (RitzPk.Strip.shortCell_mem _ _).mpr
        refine ⟨⟨by linarith [hx.2.1,hx.2.2],hx.1⟩,?_,?_⟩
        all_goals norm_num [midpointPart_lower,midpointPart_upper] <;> linarith [hx.2.1]

def midpointBisectorStart : Fin 2 → E 2 := ![stripPoint 0 (1/2),stripPoint 0 1]
def midpointBisectorEnd : Fin 2 → E 2 := ![stripPoint 1 0,stripPoint 1 (1/2)]

theorem midpointPart_inter_subset (i : Fin 2) :
    RitzPk.Strip.shortCell (midpointPart i 0) ∩
      RitzPk.Strip.shortCell (midpointPart i 1) ⊆
        convexHull ℝ ({midpointBisectorStart i,midpointBisectorEnd i} : Set (E 2)) := by
  intro x hx
  have hl := (RitzPk.Strip.shortCell_mem _ _).mp hx.1
  have hr := (RitzPk.Strip.shortCell_mem _ _).mp hx.2
  have hmid : x=(1-x 0) • midpointBisectorStart i+x 0 • midpointBisectorEnd i := by
    have hleft := hl.2.2
    have hright := hr.2.1
    ext a
    fin_cases i <;> fin_cases a <;>
      norm_num [midpointPart_lower,midpointPart_upper,midpointBisectorStart,
        midpointBisectorEnd,stripPoint,PiLp.add_apply,PiLp.smul_apply] at hleft hright ⊢ <;> linarith
  rw [hmid]
  exact (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (sub_nonneg.mpr hl.1.2) hl.1.1 (by ring : 1-x 0+x 0=1)

/-- Closed midpoint pieces are almost everywhere disjoint. The proof
uses their literal common segment, not an assumed refinement partition. -/
theorem midpointPart_aeDisjoint (i : Fin 2) :
    AEDisjoint volume (RitzPk.Strip.shortCell (midpointPart i 0))
      (RitzPk.Strip.shortCell (midpointPart i 1)) := by
  let F : Finset (E 2) := {midpointBisectorStart i,midpointBisectorEnd i}
  have hends : midpointBisectorStart i ≠ midpointBisectorEnd i := by
    intro h
    have h0 := congrArg (fun x : E 2 => x 0) h
    fin_cases i <;> norm_num [midpointBisectorStart,midpointBisectorEnd,stripPoint] at h0
  have hcard : F.card ≤ 2 := by
    simp [F,hends]
  have hnull : volume (affineSpan ℝ (F : Set (E 2)) : Set (E 2))=0 :=
    volume.addHaar_affineSubspace _
      (RitzPk.Completion.finite_affineSpan_ne_top_of_card_le F hcard)
  apply measure_mono_null _ hnull
  intro x hx
  apply convexHull_subset_affineSpan
  simpa only [F,Finset.coe_insert,Finset.coe_singleton] using midpointPart_inter_subset i hx

theorem midpointPart_integral (i : Fin 2) (f : E 2 → ℝ) (hf : IntegrableOn f (stripCell i)) :
    (∫ x in RitzPk.Strip.shortCell (midpointPart i 0), f x)+
      (∫ x in RitzPk.Strip.shortCell (midpointPart i 1), f x)=∫ x in stripCell i, f x := by
  have hd : Pairwise (fun a b : Fin 2 => AEDisjoint volume
      (RitzPk.Strip.shortCell (midpointPart i a)) (RitzPk.Strip.shortCell (midpointPart i b))) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact midpointPart_aeDisjoint i
    · exact (midpointPart_aeDisjoint i).symm
    · exact (hab rfl).elim
  have hi : IntegrableOn f (⋃ l : Fin 2, RitzPk.Strip.shortCell (midpointPart i l)) := by
    rwa [midpointPart_union]
  rw [← midpointPart_union i,integral_iUnion_ae
    (fun l => (RitzPk.Strip.shortCell_compact (midpointPart i l)).isClosed.measurableSet.nullMeasurableSet)
    hd hi,tsum_fintype,Fin.sum_univ_two]

theorem sourceMidpoint_regular_pair_owner (e : Fin 4) (i : Fin 2)
    (h : ¬sourceMidpointIsCut e (midpointPart i 0)) :
    sourceMidpointOwner e (midpointPart i 1)=sourceMidpointOwner e (midpointPart i 0) ∧
      ¬sourceMidpointIsCut e (midpointPart i 1) := by
  have hall : ∀ (e : Fin 4) (i : Fin 2), ¬sourceMidpointIsCut e (midpointPart i 0) →
      sourceMidpointOwner e (midpointPart i 1)=sourceMidpointOwner e (midpointPart i 0) ∧
        ¬sourceMidpointIsCut e (midpointPart i 1) := by unfold sourceMidpointIsCut; decide
  exact hall e i h

theorem sourceMidpoint_regular_pair_energy (hp : Positive alpha p) (he : p.epsilon ≤ 1/6)
    (e : Fin 4) (i : Fin 2) (h : ¬sourceMidpointIsCut e (midpointPart i 0))
    (q : totalDegreeSpace 2 k) :
    (∫ y in sourceMidpointMap alpha p e (midpointPart i 0) ''
        RitzPk.Strip.shortCell (midpointPart i 0), ‖gradient q.val y‖^2)+
      (∫ y in sourceMidpointMap alpha p e (midpointPart i 1) ''
        RitzPk.Strip.shortCell (midpointPart i 1), ‖gradient q.val y‖^2)=
      ∫ y in frameTriangle alpha p (retainedFrameIndex
        (sourceMidpointOwner e (midpointPart i 0))), ‖gradient q.val y‖^2 := by
  obtain ⟨howner,hreg⟩ := sourceMidpoint_regular_pair_owner e i h
  have hmap : sourceMidpointMap alpha p e (midpointPart i 1)=
      sourceMidpointMap alpha p e (midpointPart i 0) := by
    rw [sourceMidpoint_regular_map alpha p e _ hreg,
      sourceMidpoint_regular_map alpha p e _ h,howner]
  have hfull : sourceMidpointMap alpha p e (midpointPart i 0) '' stripCell i=
      frameTriangle alpha p (retainedFrameIndex (sourceMidpointOwner e (midpointPart i 0))) := by
    rw [sourceMidpoint_regular_map alpha p e _ h]
    have hcell := retainedUncutMaterialCell (alpha := alpha) (p := p) (sourceMidpointOwner e (midpointPart i 0))
      (sourceMidpoint_regular_uncut e _ h)
    rw [sourceMidpointOwner_cell,midpointPart_parent] at hcell
    rw [← hcell]
    exact retainedMaterialCell_image hp _
  have hc : Continuous (sourceMidpointMap alpha p e (midpointPart i 0) : E 2 → E 2) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (sourceMidpointMap_hasFDerivAt alpha p e (midpointPart i 0) x).continuousAt)
  have hi : IntegrableOn
      (fun x => ‖gradient q.val (sourceMidpointMap alpha p e (midpointPart i 0) x)‖^2)
      (stripCell i) volume :=
    (((polynomialGradient_continuous q.property).norm.pow 2).comp hc).continuousOn.integrableOn_compact
      (stripCell_isCompact i)
  rw [hmap,← hfull,
    sourceMidpointMap_integral_image hp he e _
      (RitzPk.Strip.shortCell_compact (midpointPart i 0)).measurableSet,
    sourceMidpointMap_integral_image hp he e _
      (RitzPk.Strip.shortCell_compact (midpointPart i 1)).measurableSet,
    sourceMidpointMap_integral_image hp he e _ (stripCell_isCompact i).measurableSet,
    ← mul_add,midpointPart_integral i _ hi]

private theorem sum_source_midpoint (f : Fin 4 → Fin 4 → ℝ) (g : Fin 10 → ℝ)
    (hregular : ∀ e i, ¬sourceMidpointIsCut e (midpointPart i 0) →
      f e (midpointPart i 0)+f e (midpointPart i 1)=g (sourceMidpointOwner e (midpointPart i 0)))
    (hcut : ∀ e j, sourceMidpointIsCut e j → f e j=g (sourceMidpointOwner e j)) :
    (∑ i, g i)=∑ e, ∑ j, f e j := by
  have hF0 : f 0 0+f 0 1=g 2 :=
    hregular 0 0 (by unfold sourceMidpointIsCut; decide)
  have hU0 : f 1 0+f 1 1=g 0 :=
    hregular 1 0 (by unfold sourceMidpointIsCut; decide)
  have hU1 : f 1 2+f 1 3=g 1 :=
    hregular 1 1 (by unfold sourceMidpointIsCut; decide)
  have hV0 : f 2 0+f 2 1=g 8 :=
    hregular 2 0 (by unfold sourceMidpointIsCut; decide)
  have hV1 : f 2 2+f 2 3=g 9 :=
    hregular 2 1 (by unfold sourceMidpointIsCut; decide)
  have hB1 : f 3 2+f 3 3=g 7 :=
    hregular 3 1 (by unfold sourceMidpointIsCut; decide)
  have hF2 : f 0 2=g 4 := hcut 0 2 (by unfold sourceMidpointIsCut; decide)
  have hF3 : f 0 3=g 3 := hcut 0 3 (by unfold sourceMidpointIsCut; decide)
  have hB0 : f 3 0=g 5 := hcut 3 0 (by unfold sourceMidpointIsCut; decide)
  have hB1' : f 3 1=g 6 := hcut 3 1 (by unfold sourceMidpointIsCut; decide)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change g 0+(g 1+(g 2+(g 3+(g 4+(g 5+(g 6+(g 7+(g 8+g 9))))))))=
    (f 0 0+(f 0 1+(f 0 2+f 0 3)))+((f 1 0+(f 1 1+(f 1 2+f 1 3)))+
      ((f 2 0+(f 2 1+(f 2 2+f 2 3)))+(f 3 0+(f 3 1+(f 3 2+f 3 3)))))
  linarith only [hF0,hU0,hU1,hV0,hV1,hB1,hF2,hF3,hB0,hB1']

namespace PhysicalModel
variable (R : PhysicalModel alpha p)

/-- All sixteen actual midpoint images count the original ten retained
cells exactly once, with their own complete original polynomials. -/
theorem sourceMidpoint_energy_partition (he : p.epsilon ≤ 1/6)
    (U : R.geometry.Gauge R.traceGeometry k) :
    R.receiverRetainedEnergy U=
      ∑ e : Fin 4, ∑ j : Fin 4,
        ∫ y in sourceMidpointMap alpha p e j '' RitzPk.Strip.shortCell j,
          ‖gradient (U.val.val (R.frameIndex
            (retainedFrameIndex (sourceMidpointOwner e j)))).val y‖^2 := by
  let f (e j : Fin 4) := ∫ y in sourceMidpointMap alpha p e j '' RitzPk.Strip.shortCell j,
    ‖gradient (U.val.val (R.frameIndex (retainedFrameIndex (sourceMidpointOwner e j)))).val y‖^2
  let g (i : Fin 10) := ∫ y in frameTriangle alpha p (retainedFrameIndex i),
    ‖gradient (U.val.val (R.frameIndex (retainedFrameIndex i))).val y‖^2
  apply sum_source_midpoint f g
  · intro e i h
    dsimp only [f,g]
    rw [(sourceMidpoint_regular_pair_owner e i h).1]
    exact sourceMidpoint_regular_pair_energy R.positive he e i h _
  · intro e j h
    dsimp only [f,g]
    rw [sourceMidpoint_cut_image R.positive e j h]

end PhysicalModel
end RitzPk.Completion.Planar
