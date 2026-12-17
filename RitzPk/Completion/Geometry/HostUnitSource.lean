import RitzPk.Completion.Geometry.HostSmoothing
import RitzPk.Completion.Geometry.SupportedPositiveLift
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev MeasureTheory Set Metric Filter
open scoped ENNReal Distributions Topology

variable {d : ℕ}

/-- The actual unit bump on a reserved physical ball. -/
def reservedBallBump (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0 < r)
    (hinside : closedBall c r ⊆ (Ω : Set (E d))) : TestFunction Ω ℝ ⊤ := by
  let b : ContDiffBump c := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  exact ⟨b,b.contDiff,b.hasCompactSupport,by simpa only [b.tsupport_eq] using hinside⟩

theorem reservedBallBump_support (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0 < r)
    (hinside : closedBall c r ⊆ (Ω : Set (E d))) :
    tsupport (reservedBallBump Ω c r hr hinside : E d → ℝ) = closedBall c r := by
  exact (show ContDiffBump c from ⟨r/2,r,half_pos hr,half_lt_self hr⟩).tsupport_eq

theorem reservedBallBump_range (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0 < r)
    (hinside : closedBall c r ⊆ (Ω : Set (E d))) (x : E d) :
    0 ≤ reservedBallBump Ω c r hr hinside x ∧
      reservedBallBump Ω c r hr hinside x ≤ 1 := by
  let b : ContDiffBump c := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  exact ⟨b.nonneg,b.le_one⟩

theorem reservedBallBump_peak (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0 < r)
    (hinside : closedBall c r ⊆ (Ω : Set (E d))) :
    reservedBallBump Ω c r hr hinside c = 1 := by
  let b : ContDiffBump c := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  exact b.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)

def favorableSign (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem favorableSign_unit (a : ℝ) : |favorableSign a|=1 := by
  by_cases ha : 0 ≤ a <;> simp [favorableSign,ha]

theorem favorableSign_pairing (a : ℝ) : 0 ≤ favorableSign a*a := by
  by_cases ha : 0 ≤ a
  · simpa only [favorableSign,if_pos ha,one_mul] using ha
  · simp only [favorableSign,if_neg ha,neg_one_mul]
    exact neg_nonneg.mpr (le_of_not_ge ha)

def appendReservedUnit (Ω : TopologicalSpace.Opens (E d))
    (w b : TestFunction Ω ℝ ⊤) (z : H01 Ω) : TestFunction Ω ℝ ⊤ :=
  w + favorableSign (H01_dirichlet Ω (H01_test Ω b) z) • b

theorem appendReservedUnit_apply (Ω : TopologicalSpace.Opens (E d))
    (w b : TestFunction Ω ℝ ⊤) (z : H01 Ω) (x : E d) :
    appendReservedUnit Ω w b z x = w x +
      favorableSign (H01_dirichlet Ω (H01_test Ω b) z)*b x := by
  change w x + favorableSign (H01_dirichlet Ω (H01_test Ω b) z) • b x = _
  rw [smul_eq_mul]

theorem appendReservedUnit_support (Ω : TopologicalSpace.Opens (E d))
    (w b : TestFunction Ω ℝ ⊤) (z : H01 Ω) :
    tsupport (appendReservedUnit Ω w b z : E d → ℝ) ⊆
      tsupport (w : E d → ℝ) ∪ tsupport (b : E d → ℝ) := by
  apply closure_minimal _ (isClosed_closure.union isClosed_closure)
  intro x hx
  by_contra hn
  have hw : w x=0 := image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inl h))
  have hb : b x=0 := image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inr h))
  exact hx (by rw [appendReservedUnit_apply,hw,hb,mul_zero,add_zero])

theorem appendReservedUnit_bound (Ω : TopologicalSpace.Opens (E d))
    (w b : TestFunction Ω ℝ ⊤) (z : H01 Ω)
    (hw : ∀ x, |w x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (hdisj : Disjoint (tsupport (w : E d → ℝ)) (tsupport (b : E d → ℝ))) :
    ∀ x, |appendReservedUnit Ω w b z x| ≤ 1 := by
  intro x
  rw [appendReservedUnit_apply]
  by_cases hwx : w x=0
  · rw [hwx,zero_add,abs_mul,favorableSign_unit,one_mul]
    exact hb x
  · have hbx : b x=0 := by
      by_contra hbx
      exact Set.disjoint_left.mp hdisj (subset_tsupport _ hwx) (subset_tsupport _ hbx)
    simpa only [hbx,mul_zero,add_zero] using hw x

/-- The same chosen sign attains the literal signed peak. -/
theorem appendReservedUnit_peak (Ω : TopologicalSpace.Opens (E d))
    (w b : TestFunction Ω ℝ ⊤) (z : H01 Ω)
    (hdisj : Disjoint (tsupport (w : E d → ℝ)) (tsupport (b : E d → ℝ)))
    (hb : ∃ x, b x=1) :
    ∃ x, favorableSign (H01_dirichlet Ω (H01_test Ω b) z)*
      appendReservedUnit Ω w b z x = 1 := by
  obtain ⟨x,hbx⟩ := hb
  have hwx : w x=0 := by
    by_contra hwx
    exact Set.disjoint_left.mp hdisj (subset_tsupport _ hwx)
      (subset_tsupport _ (by change b x ≠ 0; rw [hbx]; exact one_ne_zero))
  refine ⟨x,?_⟩
  rw [appendReservedUnit_apply,hwx,hbx,mul_one,zero_add]
  have hσ := favorableSign_unit (H01_dirichlet Ω (H01_test Ω b) z)
  nlinarith [sq_abs (favorableSign (H01_dirichlet Ω (H01_test Ω b) z))]

theorem appendReservedUnit_essential_unit (Ω : TopologicalSpace.Opens (E d))
    (w b : TestFunction Ω ℝ ⊤) (z : H01 Ω)
    (hw : ∀ x, |w x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (hdisj : Disjoint (tsupport (w : E d → ℝ)) (tsupport (b : E d → ℝ)))
    (hpeak : ∃ x, b x=1) :
    eLpNorm (appendReservedUnit Ω w b z : E d → ℝ) ∞
      (volume.restrict (Ω : Set (E d)))=1 := by
  apply smooth_unit_essential Ω _ (appendReservedUnit_bound Ω w b z hw hb hdisj)
  obtain ⟨x,hx⟩ := appendReservedUnit_peak Ω w b z hdisj hpeak
  refine ⟨x,?_⟩
  have ha := congrArg abs hx
  simpa only [abs_mul,favorableSign_unit,one_mul,abs_one] using ha

/-- The sign is chosen from the actual pairing. No assertion that a
remote bump has zero reaction is needed for the signed normalization. -/
theorem appendReservedUnit_signal (Ω : TopologicalSpace.Opens (E d))
    (w b : TestFunction Ω ℝ ⊤) (z : H01 Ω) :
    H01_dirichlet Ω (H01_test Ω w) z ≤
      H01_dirichlet Ω (H01_test Ω (appendReservedUnit Ω w b z)) z := by
  change testDirichletLinear Ω z w ≤ testDirichletLinear Ω z _
  rw [appendReservedUnit,map_add,map_smul]
  exact le_add_of_nonneg_right (favorableSign_pairing _)

theorem appendReservedUnit_gradient_norm (Ω : TopologicalSpace.Opens (E d))
    (w b : TestFunction Ω ℝ ⊤) (z : H01 Ω) :
    ‖H01_gradient Ω (H01_test Ω (appendReservedUnit Ω w b z))‖ ≤
      ‖H01_gradient Ω (H01_test Ω w)‖+‖H01_gradient Ω (H01_test Ω b)‖ := by
  change ‖H01_gradient Ω (testInH01Linear Ω
    (w+favorableSign (H01_dirichlet Ω (H01_test Ω b) z) • b))‖ ≤ _
  rw [map_add,map_smul,map_add,map_smul]
  simpa only [norm_smul,Real.norm_eq_abs,favorableSign_unit,one_mul] using!
    norm_add_le (H01_gradient Ω (H01_test Ω w))
      (favorableSign (H01_dirichlet Ω (H01_test Ω b) z) •
        H01_gradient Ω (H01_test Ω b))

/-- Both value and actual weak gradient vanish outside the complete
support of the compact Lipschitz representative. This does not follow
from zero boundary trace alone. -/
theorem compactSourceH01_supported {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f)
    (Ω : TopologicalSpace.Opens (E d)) (hin : tsupport f ⊆ (Ω : Set (E d))) :
    SupportedDual Ω (compactSourceH01 hf hs Ω hin) (tsupport f) := by
  constructor
  · have hv := MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hs)
    filter_upwards [hv] with x hx hxnot
    change (hf.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hs).toLp f x=0
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport hxnot
  · have hg := MemLp.coeFn_toLp (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2)
    filter_upwards [hg] with x hx hxnot
    change (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2).toLp (gradient f) x=0
    rw [hx]
    simp only [gradient,fderiv_of_notMem_tsupport ℝ hxnot,map_zero]

end RitzPk.Completion.Geometry.Host
