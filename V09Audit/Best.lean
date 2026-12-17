import RitzPk.LogCounterexample

noncomputable section
set_option autoImplicit false
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical Topology ENNReal Distributions
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ) (M : BoundaryFittedMesh Ω)

local notation "N" => physicalEssentialSup Ω
local notation "R" => meshRitz hd Ω hb k M

def bestError (w : H01 Ω) := ⨅ v : simplicialFullPk Ω k M.complex, N (w - v.val)

theorem best_zero (w : H01 Ω) : bestError k M w ≤ N w := by
  simpa [bestError] using (iInf_le (fun v : simplicialFullPk Ω k M.complex => N (w-v.val)) 0)

theorem triangle (u v : H01 Ω) : N (u-v) ≤ N u + N v := by
  unfold physicalEssentialSup
  rw [map_sub]
  refine le_trans (le_of_eq (eLpNorm_congr_ae
    ((Lp.coeFn_sub (H01_value Ω u) (H01_value Ω v)).filter_mono
      (ae_mono Measure.restrict_le_self)))) ?_
  exact eLpNorm_sub_le (Lp.aestronglyMeasurable _).restrict
    (Lp.aestronglyMeasurable _).restrict le_top

def Stable (C : ℝ≥0∞) : Prop := ∀ w : H01 Ω, N w ≠ ⊤ → N (R w) ≤ C * N w
def Best (C : ℝ≥0∞) : Prop := ∀ w : H01 Ω, N w ≠ ⊤ → N (w - R w) ≤ C * bestError k M w

theorem equivalence (C : ℝ≥0∞) (hc : C ≠ ⊤) :
    (Stable hd hb k M C → Best hd hb k M (1+C)) ∧
    (Best hd hb k M C → Stable hd hb k M (1+C)) := by
  letI := (simplicialTopCells_finite _ M.finite_faces).fintype
  letI : FiniteDimensional ℝ (simplicialFullPk Ω k M.complex) :=
    simplicialFullPk_finiteDimensional Ω k _ M.finite_faces M.carrier_eq
  have hf : ∀ v : simplicialFullPk Ω k M.complex, N v.val ≠ ⊤ :=
    fullAffineP_essentialSup_ne_top Ω (fun _ => k) (simplicialTopCellHull M.complex)
      (simplicialTopCellHull_measurableSet _) (simplicialTopCellHull_isBounded _)
      (simplicialTopCellHull_ae_cover Ω _ M.finite_faces M.carrier_eq)
  constructor
  · intro h w hw
    rw [bestError,ENNReal.mul_iInf (fun e => (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hc⟩ e).elim)]
    apply le_iInf
    intro v
    have hv : R v.val = v.val := finiteTrialRitz_eq_self Ω (simplicialFullPk Ω k M.complex)
      hd hb _ v.property
    have he : w - R w = w - v.val - R (w-v.val) := by rw [map_sub,hv]; abel
    have ht := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hw,hf v⟩) (triangle w v.val)
    rw [he,add_mul,one_mul]
    exact (triangle _ _).trans (add_le_add le_rfl (h _ ht))
  · intro h w hw
    have ht := triangle w (w - R w)
    rw [sub_sub_cancel] at ht
    rw [add_mul,one_mul]
    exact ht.trans (add_le_add le_rfl ((h _ hw).trans (mul_le_mul_right (best_zero k M w) C)))

def optimal (P : ℝ≥0∞ → Prop) : ℝ≥0∞ := sInf {c | P c}

theorem optimal_le {P Q : ℝ≥0∞ → Prop} (h : ∀ C, C ≠ ⊤ → P C → Q (1+C)) :
    optimal Q ≤ 1 + optimal P := by
  unfold optimal
  rw [ENNReal.add_sInf]
  refine le_iInf₂ fun c hc => ?_
  by_cases ht : c = ⊤
  · simp [ht]
  exact sInf_le (show Q (1+c) from h c ht hc)

theorem optimal_constants :
    optimal (Best hd hb k M) ≤ 1 + optimal (Stable hd hb k M) ∧
    optimal (Stable hd hb k M) ≤ 1 + optimal (Best hd hb k M) :=
  ⟨optimal_le (fun C hc => (equivalence hd hb k M C hc).1),
   optimal_le (fun C hc => (equivalence hd hb k M C hc).2)⟩

end RitzPk.V09Audit
end
