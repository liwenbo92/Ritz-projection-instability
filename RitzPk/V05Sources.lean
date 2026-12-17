import RitzPk.V05Cube
import RitzPk.V05Convergence
import RitzPk.V05Hessian
import RitzPk.FixedV5Regular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def source (f : TestFunction (box d) ℝ ⊤) {s : ℝ} (hs : 0 < s) (hl : s ≤ 1) :=
  scaledTest f hs (box_scale hs hl)

theorem source_estimates (f : TestFunction (box d) ℝ ⊤)
    (hn : ∀ x, 0 ≤ f x) (hp : ∃ x, 0 < f x) (hu : UnitHessian f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (hs : 0 < s) (hl : s ≤ 1),
      (∀ x, 0 ≤ source f hs hl x) ∧ (∃ x, 0 < source f hs hl x) ∧
      UnitHessian (source f hs hl) ∧
      ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k (source f hs hl) x‖ ≤ C := by
  obtain ⟨C,hc,hb⟩ := two_bound f
  obtain ⟨y,hy⟩ := hp
  refine ⟨C,hc,fun s hs hl => ⟨fun x => mul_nonneg (sq_nonneg _) (hn _),⟨s • y,?_⟩,
    scaled_hessian f hu hs,fun k hk x => ?_⟩⟩
  · change 0 < s^2 * f (s⁻¹ • s • y)
    rw [inv_smul_smul₀ hs.ne']
    exact mul_pos (pow_pos hs _) hy
  change ‖iteratedFDeriv ℝ k (dilate s f) x‖ ≤ C
  rw [dilate_norm f.contDiff hs k hk]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hl)).trans (hb k hk _)

def FixedOn (hd : 2 ≤ d) (M : ℕ → BoundaryFittedMesh (box d))
    (v : ℕ → BaireInput (box d)) : Prop :=
  ∃ (n : ℕ → ℕ) (a : ℕ → ℝ) (u : BaireInput (box d)), StrictMono n ∧
    (∀ i, a i = weight i ∨ a i = 2 * weight i) ∧
    HasSum (fun i => a i • v (n i)) u ∧
    ContDiff ℝ 2 (u.representative : E d → ℝ) ∧
    (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ (u.representative : E d → ℝ) x) ∧
    (∀ x, 0 ≤ u.representative x) ∧
    tsupport (u.representative : E d → ℝ) ∩ frontier (box d : Set (E d)) = {0} ∧
    ∀ p : ℝ, Tendsto (fun j => error hd (box_bounded d) (M (n j)) u /
      ((M (n j)).maxDiameter^2 * (1+|Real.log (M (n j)).minDiameter|)^p)) atTop atTop

theorem fixed_on_box (hd : 2 ≤ d) (M : ℕ → BoundaryFittedMesh (box d))
    (f : TestFunction (box d) ℝ ⊤) (hn : ∀ x, 0 ≤ f x) (hp : ∃ x, 0 < f x)
    (hu : UnitHessian f) {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (hl : ∀ i, s i ≤ 1)
    (ht : Tendsto s atTop (𝓝 0))
    (hh : ∀ i, 0 < (M i).maxDiameter) {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hlog : ∀ i : ℕ, 1 ≤ i → logH (M i) ≤ D*(1+(i:ℝ)))
    (he : ∀ i : ℕ, 1 ≤ i → c*(M i).maxDiameter^2*(3/2:ℝ)^i ≤
      error hd (box_bounded d) (M i) (BaireInput.ofTest (source f (hs i) (hl i)))) :
    FixedOn hd M (fun i => BaireInput.ofTest (source f (hs i) (hl i))) := by
  let v := fun i => BaireInput.ofTest (source f (hs i) (hl i))
  have hv : Tendsto v atTop (𝓝 0) :=
    graph_limit hd (box_bounded d) f hs hl (fun i => box_scale (hs i) (hl i)) ht
  have h := fixed_graph hd (box_bounded d) M v hv hh hc hD hlog he
  obtain ⟨C,_,hb⟩ := source_estimates f hn hp hu
  have hreg (i : ℕ) : ContDiff ℝ ∞ ((v i).representative : E d → ℝ) := (source f (hs i) (hl i)).contDiff
  have hsh : Shrinks (fun i x => (v i).representative x) := shrinks hs ht f
  unfold FixedOn
  exact fixed_regular (C:=C) (v:=v) (Ω:=box d) h (zero_boundary (by omega))
    hreg
    (fun i => (hb _ (hs i) (hl i)).1)
    (fun i => (hb _ (hs i) (hl i)).2.1)
    (fun i => (source f (hs i) (hl i)).tsupport_subset)
    hsh (fun i => (hb _ (hs i) (hl i)).2.2.2)

end RitzPk.CornerV5
