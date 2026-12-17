import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Local pairwise Hölder estimates for actual first derivatives

The neighborhood controls every pair of points, including pairs that
do not contain the center. Composing a Hölder derivative with a C¹ map
costs a local Lipschitz constant to the same exponent. The other factor
in the chain rule costs only a local operator norm bound.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open Set Metric Filter
open scoped Topology NNReal

variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def HolderGerm (α : ℝ) (f : X → Y) (x : X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
    ‖f y - f z‖ ≤ C * dist y z ^ α

def HolderJet (α : ℝ) (f : X → Y) (x : X) : Prop :=
  ContDiffAt ℝ 1 f x ∧ HolderGerm α (fderiv ℝ f) x

variable {α : ℝ} {x : X} {f : X → Y}

namespace HolderGerm

theorem congr {g : X → Y} (hf : HolderGerm α f x) (h : g =ᶠ[𝓝 x] f) :
    HolderGerm α g x := by
  obtain ⟨C,hC,U,hU,hu⟩ := hf
  refine ⟨C,hC,U ∩ {y | g y = f y},inter_mem hU h,?_⟩
  intro y hy z hz
  rw [show g y = f y from hy.2, show g z = f z from hz.2]
  exact hu y hy.1 z hz.1

theorem bounded (hf : HolderGerm α f x) (hα : 0 < α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M := by
  obtain ⟨C,hC,U,hU,hu⟩ := hf
  refine ⟨C + ‖f x‖,add_nonneg hC (norm_nonneg _),?_⟩
  filter_upwards [hU,ball_mem_nhds x zero_lt_one] with y hy hy'
  have hpow : dist y x ^ α ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow dist_nonneg (mem_ball.mp hy').le hα.le
  calc
    ‖f y‖ ≤ ‖f y - f x‖ + ‖f x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f y - f x) (f x)
    _ ≤ C * dist y x ^ α + ‖f x‖ := add_le_add (hu y hy x (interior_subset (mem_interior_iff_mem_nhds.mpr hU))) le_rfl
    _ ≤ C + ‖f x‖ := add_le_add (mul_le_of_le_one_right hC hpow) le_rfl

theorem comp_C1 {g : Y → Z} (hg : HolderGerm α g (f x)) (hf : ContDiffAt ℝ 1 f x)
    (hα : 0 < α) : HolderGerm α (g ∘ f) x := by
  obtain ⟨C,hC,U,hU,hu⟩ := hg
  obtain ⟨L,V,hV,hL⟩ := hf.exists_lipschitzOnWith
  refine ⟨C * (L : ℝ) ^ α,mul_nonneg hC (Real.rpow_nonneg L.coe_nonneg _),
    V ∩ f ⁻¹' U,inter_mem hV (hf.continuousAt hU),?_⟩
  intro y hy z hz
  calc
    ‖g (f y) - g (f z)‖ ≤ C * dist (f y) (f z) ^ α := hu _ hy.2 _ hz.2
    _ ≤ C * ((L : ℝ) * dist y z) ^ α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (hL.dist_le_mul y hy.1 z hz.1) hα.le) hC
    _ = _ := by rw [Real.mul_rpow L.coe_nonneg dist_nonneg, mul_assoc]

/-- A common neighborhood for two estimates and an operation on them.
The operation need only be Lipschitz on the values encountered there. -/
theorem combine {g : X → Z} {u : X → W} (hf : HolderGerm α f x)
    (hg : HolderGerm α g x) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {U : Set X} (hU : U ∈ 𝓝 x)
    (h : ∀ y ∈ U, ∀ z ∈ U,
      ‖u y - u z‖ ≤ A * ‖f y - f z‖ + B * ‖g y - g z‖) :
    HolderGerm α u x := by
  obtain ⟨C,hC,V,hV,hv⟩ := hf
  obtain ⟨D,hD,S,hS,hs⟩ := hg
  refine ⟨A*C+B*D,by positivity,U ∩ (V ∩ S),inter_mem hU (inter_mem hV hS),?_⟩
  intro y hy z hz
  apply (h y hy.1 z hz.1).trans
  rw [add_mul,mul_assoc,mul_assoc B]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv y hy.2.1 z hz.2.1) hA)
    (mul_le_mul_of_nonneg_left (hs y hy.2.2 z hz.2.2) hB)

theorem clm_comp {a : X → Z →L[ℝ] W} {b : X → Y →L[ℝ] Z}
    (ha : HolderGerm α a x) (hb : HolderGerm α b x) (hα : 0 < α) :
    HolderGerm α (fun y => (a y).comp (b y)) x := by
  obtain ⟨A,hA,hma⟩ := ha.bounded hα
  obtain ⟨B,hB,hmb⟩ := hb.bounded hα
  let U := {y | ‖a y‖ ≤ A ∧ ‖b y‖ ≤ B}
  have hU : U ∈ 𝓝 x := hma.and hmb
  refine ha.combine hb hB hA hU ?_
  intro y hy z hz
  have he : (a y).comp (b y) - (a z).comp (b z) =
      (a y - a z).comp (b y) + (a z).comp (b y - b z) := by
    ext v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  refine add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  · rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left hy.2 (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right hz.1 (norm_nonneg _)

end HolderGerm

namespace HolderJet

theorem congr {g : X → Y} (hf : HolderJet α f x) (h : g =ᶠ[𝓝 x] f) :
    HolderJet α g x :=
  ⟨hf.1.congr_of_eventuallyEq h,hf.2.congr h.fderiv⟩

theorem eventually_diff (hf : HolderJet α f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [hf.1.eventually (fun heq => ENat.one_ne_top (WithTop.coe_injective heq))] with y hy
  exact hy.differentiableAt one_ne_zero

theorem of_C2 (hf : ContDiffAt ℝ 2 f x) (hα : 0 < α) (hα1 : α ≤ 1) :
    HolderJet α f x := by
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp
    (hf.eventually (fun heq => ENat.ofNat_ne_top 2 (WithTop.coe_injective heq)))
  have hc : ContDiffOn ℝ 2 f U := by
    intro y hy
    exact (show ContDiffAt ℝ 2 f y from hu hy).contDiffWithinAt
  have hd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hc.fderiv_of_isOpen ho (by norm_num)
  obtain ⟨L,V,hV,hL⟩ := (hd.contDiffAt (ho.mem_nhds hx)).exists_lipschitzOnWith
  have hr : (0 : ℝ) < 1/2 := by norm_num
  refine ⟨hf.of_le (by norm_num),L,L.coe_nonneg,V ∩ ball x (1/2),
    inter_mem hV (ball_mem_nhds x hr),?_⟩
  intro y hy z hz
  have hd1 : dist y z ≤ 1 := by
    have ht := dist_triangle y x z
    rw [dist_comm x z] at ht
    linarith [mem_ball.mp hy.2,mem_ball.mp hz.2]
  have hpow : dist y z ≤ dist y z ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd1 hα.le hα1
  rw [← dist_eq_norm]
  exact (hL.dist_le_mul y hy.1 z hz.1).trans (mul_le_mul_of_nonneg_left hpow L.coe_nonneg)

theorem comp {g : Y → Z} (hg : HolderJet α g (f x)) (hf : HolderJet α f x)
    (hα : 0 < α) : HolderJet α (g ∘ f) x := by
  refine ⟨hg.1.comp x hf.1,?_⟩
  apply ((hg.2.comp_C1 hf.1 hα).clm_comp hf.2 hα).congr
  filter_upwards [hf.eventually_diff,hf.1.continuousAt.eventually hg.eventually_diff]
    with y hy hy'
  exact (hy'.hasFDerivAt.comp y hy.hasFDerivAt).fderiv

theorem prodMk {g : X → Z} (hf : HolderJet α f x) (hg : HolderJet α g x) :
    HolderJet α (fun y => (f y,g y)) x := by
  refine ⟨hf.1.prodMk hg.1,?_⟩
  let U := {y | DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y}
  have hU : U ∈ 𝓝 x := hf.eventually_diff.and hg.eventually_diff
  have he (y : X) (hy : y ∈ U) :
      fderiv ℝ (fun w => (f w,g w)) y = (fderiv ℝ f y).prod (fderiv ℝ g y) :=
    (hy.1.hasFDerivAt.prodMk hy.2.hasFDerivAt).fderiv
  refine hf.2.combine hg.2 zero_le_one zero_le_one hU ?_
  intro y hy z hz
  rw [he y hy,he z hz,one_mul,one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [Prod.norm_def,add_mul]
  change max ‖(fderiv ℝ f y - fderiv ℝ f z) v‖ ‖(fderiv ℝ g y - fderiv ℝ g z) v‖ ≤ _
  exact max_le
    (((fderiv ℝ f y - fderiv ℝ f z).le_opNorm v).trans
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
    (((fderiv ℝ g y - fderiv ℝ g z).le_opNorm v).trans
      (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

theorem add {g : X → Y} (hf : HolderJet α f x) (hg : HolderJet α g x) :
    HolderJet α (fun y => f y + g y) x := by
  refine ⟨hf.1.add hg.1,?_⟩
  let U := {y | DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y}
  have hU : U ∈ 𝓝 x := hf.eventually_diff.and hg.eventually_diff
  have he (y : X) (hy : y ∈ U) :
      fderiv ℝ (fun w => f w + g w) y = fderiv ℝ f y + fderiv ℝ g y :=
    (hy.1.hasFDerivAt.add hy.2.hasFDerivAt).fderiv
  refine hf.2.combine hg.2 zero_le_one zero_le_one hU ?_
  intro y hy z hz
  rw [he y hy,he z hz,one_mul,one_mul,
    show fderiv ℝ f y + fderiv ℝ g y - (fderiv ℝ f z + fderiv ℝ g z) =
      (fderiv ℝ f y - fderiv ℝ f z) + (fderiv ℝ g y - fderiv ℝ g z) by abel]
  exact norm_add_le _ _

theorem sub {g : X → Y} (hf : HolderJet α f x) (hg : HolderJet α g x) :
    HolderJet α (fun y => f y - g y) x := by
  refine ⟨hf.1.sub hg.1,?_⟩
  let U := {y | DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y}
  have hU : U ∈ 𝓝 x := hf.eventually_diff.and hg.eventually_diff
  have he (y : X) (hy : y ∈ U) :
      fderiv ℝ (fun w => f w - g w) y = fderiv ℝ f y - fderiv ℝ g y :=
    (hy.1.hasFDerivAt.sub hy.2.hasFDerivAt).fderiv
  refine hf.2.combine hg.2 zero_le_one zero_le_one hU ?_
  intro y hy z hz
  rw [he y hy,he z hz,one_mul,one_mul,
    show fderiv ℝ f y - fderiv ℝ g y - (fderiv ℝ f z - fderiv ℝ g z) =
      (fderiv ℝ f y - fderiv ℝ f z) - (fderiv ℝ g y - fderiv ℝ g z) by abel]
  exact norm_sub_le _ _

end HolderJet
end RitzPk.Completion.Geometry
