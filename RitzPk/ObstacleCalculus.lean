import RitzPk.ObstacleNecessity
import RitzPk.Completion.Geometry.IntrinsicPresentation

/-! Local estimates at every frequency with a common constant.
Adapted from the local Hölder calculus in Completion.Geometry.HolderJet. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open Metric Filter Completion.Geometry

structure Family where
  P : Profile
  lam : ℕ → ℝ
  a : ℕ → ℝ
  lam_one : ∀ m, 1 ≤ lam m
  a_pos : ∀ m, 0 < a m
  diff : ∀ m x y, |P.s x - P.s y| ≤ lam m * |x-y| + 4*a (m+1)

def sample : Family :=
  ⟨profile,lam,a,fun _ => Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _),a_pos,diff_upper⟩

namespace Family
variable (W : Family)

def rho (n : ℕ) (r : ℝ) := W.lam n*r + W.a (n+1)
theorem lam_pos (n : ℕ) : 0 < W.lam n := zero_lt_one.trans_le (W.lam_one n)
theorem rho_dom (n : ℕ) {r : ℝ} (h : 0 ≤ r) : r ≤ W.rho n r :=
  (le_mul_of_one_le_left h (W.lam_one n)).trans (le_add_of_nonneg_right (W.a_pos _).le)
theorem rho_nonneg (n : ℕ) {r : ℝ} (h : 0 ≤ r) : 0 ≤ W.rho n r := h.trans (W.rho_dom n h)

end Family

abbrev rho (n : ℕ) (r : ℝ) := lam n*r + a (n+1)

variable {X Y Z Z₁ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]

def Germ (W : Family) (f : X → Y) (x : X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ∀ n : ℕ,
    ‖f y - f z‖ ≤ C * W.rho n (dist y z)

def Jet (W : Family) (f : X → Y) (x : X) : Prop :=
  ContDiffAt ℝ 1 f x ∧ Germ W (fderiv ℝ f) x

variable {x : X} {f : X → Y}

variable {W : Family}
namespace Germ

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem congr {g : X → Y} (hf : Germ W f x) (h : g =ᶠ[𝓝 x] f) :
    Germ W g x := by
  obtain ⟨C,hC,U,hU,hu⟩ := hf
  refine ⟨C,hC,U ∩ {y | g y = f y},inter_mem hU h,?_⟩
  intro y hy z hz
  rw [show g y = f y from hy.2, show g z = f z from hz.2]
  exact hu y hy.1 z hz.1

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem bounded (hf : Germ W f x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M := by
  obtain ⟨C,hC,U,hU,hu⟩ := hf
  refine ⟨C * W.rho 0 1 + ‖f x‖,add_nonneg (mul_nonneg hC (W.rho_nonneg _ zero_le_one)) (norm_nonneg _),?_⟩
  filter_upwards [hU,ball_mem_nhds x zero_lt_one] with y hy hy'
  have hpow : W.rho 0 (dist y x) ≤ W.rho 0 1 := add_le_add_left
    (mul_le_mul_of_nonneg_left (mem_ball.mp hy').le (W.lam_pos 0).le) _
  calc
    ‖f y‖ ≤ ‖f y - f x‖ + ‖f x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f y - f x) (f x)
    _ ≤ C * W.rho 0 (dist y x) + ‖f x‖ := add_le_add
      (hu y hy x (interior_subset (mem_interior_iff_mem_nhds.mpr hU)) 0) le_rfl
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hpow hC) le_rfl

omit [NormedSpace ℝ Z] in
theorem comp_C1 {g : Y → Z} (hg : Germ W g (f x)) (hf : ContDiffAt ℝ 1 f x)
    : Germ W (g ∘ f) x := by
  obtain ⟨C,hC,U,hU,hu⟩ := hg
  obtain ⟨L,V,hV,hL⟩ := hf.exists_lipschitzOnWith
  refine ⟨C*((L : ℝ)+1),by positivity,V ∩ f ⁻¹' U,inter_mem hV (hf.continuousAt hU),?_⟩
  intro y hy z hz n
  apply (hu _ hy.2 _ hz.2 n).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  unfold Family.rho
  have hl := mul_le_mul_of_nonneg_left (hL.dist_le_mul y hy.1 z hz.1) (W.lam_pos n).le
  linarith [mul_nonneg (W.lam_pos n).le (dist_nonneg (x:=y) (y:=z)),
    mul_nonneg L.coe_nonneg (W.a_pos (n+1)).le]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] [NormedSpace ℝ Z₁] in
/-- A common neighborhood for two estimates and an operation on them.
The operation need only be Lipschitz on the values encountered there. -/
theorem combine {g : X → Z} {u : X → Z₁} (hf : Germ W f x)
    (hg : Germ W g x) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {U : Set X} (hU : U ∈ 𝓝 x)
    (h : ∀ y ∈ U, ∀ z ∈ U,
      ‖u y - u z‖ ≤ A * ‖f y - f z‖ + B * ‖g y - g z‖) :
    Germ W u x := by
  obtain ⟨C,hC,V,hV,hv⟩ := hf
  obtain ⟨D,hD,S,hS,hs⟩ := hg
  refine ⟨A*C+B*D,by positivity,U ∩ (V ∩ S),inter_mem hU (inter_mem hV hS),?_⟩
  intro y hy z hz n
  apply (h y hy.1 z hz.1).trans
  rw [add_mul,mul_assoc,mul_assoc B]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv y hy.2.1 z hz.2.1 n) hA)
    (mul_le_mul_of_nonneg_left (hs y hy.2.2 z hz.2.2 n) hB)

omit [NormedSpace ℝ X] in
theorem clm_comp {a : X → Z →L[ℝ] Z₁} {b : X → Y →L[ℝ] Z}
    (ha : Germ W a x) (hb : Germ W b x) :
    Germ W (fun y => (a y).comp (b y)) x := by
  obtain ⟨A,hA,hma⟩ := ha.bounded
  obtain ⟨B,hB,hmb⟩ := hb.bounded
  let U := {y | ‖a y‖ ≤ A ∧ ‖b y‖ ≤ B}
  have hU : U ∈ 𝓝 x := hma.and hmb
  refine ha.combine hb hB hA hU ?_
  intro y hy z hz
  have he : (a y).comp (b y) - (a z).comp (b z) =
      (a y - a z).comp (b y) + (a z).comp (b y - b z) := by
    ext v
    simp only [sub_apply,add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  refine add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  · rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left hy.2 (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right hz.1 (norm_nonneg _)

end Germ

namespace Jet

theorem congr {g : X → Y} (hf : Jet W f x) (h : g =ᶠ[𝓝 x] f) :
    Jet W g x :=
  ⟨hf.1.congr_of_eventuallyEq h,hf.2.congr h.fderiv⟩

theorem eventually_diff (hf : Jet W f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [hf.1.eventually (fun heq => ENat.one_ne_top (WithTop.coe_injective heq))] with y hy
  exact hy.differentiableAt one_ne_zero

theorem of_C2 (hf : ContDiffAt ℝ 2 f x) :
    Jet W f x := by
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp
    (hf.eventually (fun heq => ENat.ofNat_ne_top 2 (WithTop.coe_injective heq)))
  have hc : ContDiffOn ℝ 2 f U := by
    intro y hy
    exact (show ContDiffAt ℝ 2 f y from hu hy).contDiffWithinAt
  have hd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hc.fderiv_of_isOpen ho (by norm_num)
  obtain ⟨L,V,hV,hL⟩ := (hd.contDiffAt (ho.mem_nhds hx)).exists_lipschitzOnWith
  refine ⟨hf.of_le (by norm_num),L,L.coe_nonneg,V,hV,?_⟩
  intro y hy z hz n
  rw [←dist_eq_norm]
  exact (hL.dist_le_mul y hy z hz).trans
    (mul_le_mul_of_nonneg_left (W.rho_dom n dist_nonneg) L.coe_nonneg)

theorem comp {g : Y → Z} (hg : Jet W g (f x)) (hf : Jet W f x)
    : Jet W (g ∘ f) x := by
  refine ⟨hg.1.comp x hf.1,?_⟩
  apply ((hg.2.comp_C1 hf.1).clm_comp hf.2).congr
  filter_upwards [hf.eventually_diff,hf.1.continuousAt.eventually hg.eventually_diff]
    with y hy hy'
  exact (hy'.hasFDerivAt.comp y hy.hasFDerivAt).fderiv

theorem prodMk {g : X → Z} (hf : Jet W f x) (hg : Jet W g x) :
    Jet W (fun y => (f y,g y)) x := by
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

theorem add {g : X → Y} (hf : Jet W f x) (hg : Jet W g x) :
    Jet W (fun y => f y + g y) x := by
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

theorem sub {g : X → Y} (hf : Jet W f x) (hg : Jet W g x) :
    Jet W (fun y => f y - g y) x := by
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

end Jet
end RitzPk.Obstacle.Sparse
