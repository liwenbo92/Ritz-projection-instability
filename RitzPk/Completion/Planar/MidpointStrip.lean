import RitzPk.Completion.Planar.CollarAsymptotics
import RitzPk.Seeds.RefinedStrip

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ}

abbrev MidpointStripField (k : ℕ) :=
  matchedLocalPk (fun _ : Fin 4 => k) RitzPk.Strip.shortCell

def midpointParentCell (j : Fin 4) : Fin 2 := if j.val < 2 then 0 else 1

theorem midpointCell_subset (j : Fin 4) :
    RitzPk.Strip.shortCell j ⊆ stripCell (midpointParentCell j) := by
  intro x hx
  have h := (RitzPk.Strip.shortCell_mem j x).mp hx
  fin_cases j <;>
    simp only [midpointParentCell,Fin.val_zero,Fin.val_one,
      show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,
      show (0:ℕ)<2 by decide,show (1:ℕ)<2 by decide,
      show ¬(2:ℕ)<2 by decide,show ¬(3:ℕ)<2 by decide,if_pos,if_neg] <;>
    dsimp [RitzPk.Strip.level,RitzPk.Strip.levelBase,RitzPk.Strip.levelSlope] at h
  · change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1
    exact ⟨h.1.1,by linarith [h.2.1],by linarith [h.1.2,h.2.2]⟩
  · change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1
    exact ⟨h.1.1,by linarith [h.1.2,h.2.1],by linarith [h.2.2]⟩
  · change x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1
    exact ⟨h.1.2,by linarith [h.1.1,h.2.2],by linarith [h.2.1]⟩
  · change x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1
    exact ⟨h.1.2,by linarith [h.2.2],by linarith [h.1.1,h.2.1]⟩

def midpointRefinement (k : ℕ) : StripField k →ₗ[ℝ] MidpointStripField k where
  toFun U := ⟨fun j => U.val (midpointParentCell j),by
    intro i j x hi hj
    exact U.property _ _ x (midpointCell_subset i hi) (midpointCell_subset j hj)⟩
  map_add' U V := rfl
  map_smul' c U := rfl

def midpointBottomZero (U : MidpointStripField k) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, (U.val 0).val (stripPoint t 0)=0

def midpointTop (U : MidpointStripField k) (q : totalDegreeSpace 1 k) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, (U.val 3).val (stripPoint t 1)=lineValue q t

def midpointNormalPair (U V : MidpointStripField k) : ℝ :=
  ∑ i : Fin 4, ∫ x in RitzPk.Strip.shortCell i,
    stripDerivativeR (U.val i).val x*stripDerivativeR (V.val i).val x

theorem midpointRefinement_bottom (U : StripField k) (hU : stripBottomZero U) :
    midpointBottomZero (midpointRefinement k U) := hU

theorem midpointRefinement_top (U : StripField k) (q : totalDegreeSpace 1 k)
    (hU : stripTop U q) : midpointTop (midpointRefinement k U) q := hU

def midpointToRecovered (U : MidpointStripField k) (hU : midpointBottomZero U) :
    RitzPk.Strip.RefinedField k where
  cell := U.val
  bottom := hU
  joint := by
    intro j t ht
    apply U.property j.castSucc j.succ
    · apply (RitzPk.Strip.shortCell_mem _ _).mpr
      exact ⟨ht,(RitzPk.Strip.level_order t ht j.castSucc).2.1,le_rfl⟩
    · apply (RitzPk.Strip.shortCell_mem _ _).mpr
      exact ⟨ht,le_rfl,(RitzPk.Strip.level_order t ht j.succ).2.1⟩

theorem midpointToRecovered_top (U : MidpointStripField k) (hU : midpointBottomZero U)
    (q : totalDegreeSpace 1 k) (htop : midpointTop U q) :
    (midpointToRecovered U hU).top=linePolynomialOf q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono
  intro t ht
  rw [Set.mem_setOf_eq, RitzPk.Strip.RefinedField.top_eval,linePolynomialOf_eval]
  exact htop t ⟨ht.1.le,ht.2.le⟩

theorem midpointNormalPair_recovered (U V : MidpointStripField k)
    (hU : midpointBottomZero U) (hV : midpointBottomZero V) :
    midpointNormalPair U V=
      RitzPk.Strip.refinedPair (midpointToRecovered U hU) (midpointToRecovered V hV) := rfl

/-- The exact minimum ranges over all four full polynomial pieces. -/
theorem midpointNormalPair_minimum (hk : 0 < k) (q : totalDegreeSpace 1 k)
    (U : MidpointStripField k) (hU : midpointBottomZero U) (htop : midpointTop U q) :
    stripPair k q q ≤ midpointNormalPair U U := by
  rw [stripPair_eq_exactPair,midpointNormalPair_recovered U U hU hU]
  exact RitzPk.Strip.calibrated_refined_minimum hk (linePolynomialOf q)
    (linePolynomialOf_degree q) (midpointToRecovered U hU)
    (midpointToRecovered_top U hU q htop)

theorem midpointNormalPair_calibrated (hk : 0 < k) (q : totalDegreeSpace 1 k) :
    midpointNormalPair (midpointRefinement k (recoveredStripLift hk q))
      (midpointRefinement k (recoveredStripLift hk q))=stripPair k q q := by
  rw [stripPair_eq_exactPair]
  have he : midpointNormalPair (midpointRefinement k (recoveredStripLift hk q))
      (midpointRefinement k (recoveredStripLift hk q))=
    RitzPk.Strip.refinedPair
      (RitzPk.Strip.calibratedField k hk (linePolynomialOf q) (linePolynomialOf_degree q)).shortRefine
      (RitzPk.Strip.calibratedField k hk (linePolynomialOf q) (linePolynomialOf_degree q)).shortRefine := by
    unfold midpointNormalPair RitzPk.Strip.refinedPair
    apply Finset.sum_congr rfl
    intro j hj
    fin_cases j <;> rfl
  rw [he]
  rw [RitzPk.Strip.calibrated_refinedPair,RitzPk.Strip.Field.shortRefine_top,
    RitzPk.Strip.calibrated_top]

/-- Zero full normal energy kills every independent refinement mode. -/
theorem midpointNormalPair_zero (U : MidpointStripField k)
    (hU : midpointBottomZero U) (he : midpointNormalPair U U=0) : U=0 := by
  rw [midpointNormalPair_recovered U U hU hU] at he
  have hz := RitzPk.Strip.refinedPair_zero_fields (midpointToRecovered U hU) he
  apply Subtype.ext
  funext j
  exact Subtype.ext (hz j)

/-- Uniqueness is equality of every full cell polynomial, including the
new midpoint modes, rather than equality of just the condensed energy. -/
theorem midpointNormalPair_unique (hk : 0 < k) (q : totalDegreeSpace 1 k)
    (U : MidpointStripField k) (hU : midpointBottomZero U) (htop : midpointTop U q)
    (he : midpointNormalPair U U=stripPair k q q) :
    U=midpointRefinement k (recoveredStripLift hk q) := by
  rw [midpointNormalPair_recovered U U hU hU,stripPair_eq_exactPair] at he
  have hu := RitzPk.Strip.calibrated_refined_unique hk (linePolynomialOf q)
    (linePolynomialOf_degree q) (midpointToRecovered U hU)
    (midpointToRecovered_top U hU q htop) he
  apply Subtype.ext
  funext j
  fin_cases j <;> exact hu _

end RitzPk.Completion.Planar
