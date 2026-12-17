import RitzPk.PolyV5Dense
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

variable {F : V → V}

def Tangent (F : V → V) := ∀ x ∈ K, ∀ i, P.gap i x = 0 → inner ℝ (P.n i) (F x) = 0

theorem convex (P : Polygon Ω ι) : Convex ℝ K := by
  rw [P.hull]
  exact convex_convexHull _ _

theorem small_inj {L : NNReal} (hl : (L:ℝ) < 1) (hf : LipschitzOnWith L F K) :
    InjOn (fun x => x + F x) (Ω : Set V) := by
  intro x hx y hy he
  by_contra hne
  have hd := hf.dist_le_mul x (subset_closure hx) y (subset_closure hy)
  have hu : F x - F y = y-x := by
    change x + F x = y + F y at he
    linear_combination (norm:=abel) he
  rw [dist_eq_norm,hu,← dist_eq_norm,dist_comm] at hd
  exact hd.not_gt (by simpa using mul_lt_mul_of_pos_right hl (dist_pos.mpr hne))

variable [Fintype ι]
theorem inward (ht : P.Tangent F) (hx : x ∈ K) {y : V} (hy : y ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x + r • (y - (x+F x)) ∈ Ω := by
  let v := y - (x+F x)
  have hi : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, 0 < P.gap i (x + r • v) := by
    rw [eventually_all]
    intro i
    rcases (P.gap_nn i hx).eq_or_lt with he|he
    · have hd : inner ℝ (P.n i) v = P.gap i y := by
        have hz := ht x hx i he.symm
        simp only [gap,lin,inner_sub_right] at he
        simp only [v,gap,lin,inner_sub_right,inner_add_right,hz]
        linarith
      filter_upwards [self_mem_nhdsWithin] with r hr
      have eq : P.gap i (x+r • v) = P.gap i x + r * inner ℝ (P.n i) v := by
        simp [gap,lin,inner_sub_right,inner_add_right,real_inner_smul_right]; ring
      rw [eq,← he,zero_add,hd]
      exact mul_pos hr ((P.inside y).mp hy i)
    · have hc : Continuous (fun r : ℝ => P.gap i (x + r • v)) :=
        (lin_smooth _ _).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
        (lt_mem_nhds (by simpa using he : 0 < P.gap i (x + (0:ℝ) • v)))
  obtain ⟨r,hr,hr1,hr2⟩ := (hi.and ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from
    self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)))).exists
  exact ⟨r,hr1,hr2,(P.inside _).mpr hr⟩

theorem covers (ht : P.Tangent F) (hc : Continuous F) {L : NNReal} (hl : (L:ℝ) < 1)
    (hf : LipschitzOnWith L F K) : (Ω : Set V) ⊆ (fun x => x + F x) '' (Ω : Set V) := by
  intro y hy
  let T := fun x => x + F x
  have hT : Continuous T := continuous_id.add hc
  obtain ⟨x,hx,hm⟩ := P.compact.exists_isMinOn ⟨y,subset_closure hy⟩
    (hT.sub (continuous_const (y:=y))).norm.continuousOn
  have he : T x = y := by
    by_contra hne
    obtain ⟨r,hr,hr1,ho⟩ := P.inward ht hx hy
    let z := x + r • (y - T x)
    have hz : z ∈ K := subset_closure ho
    have hid : T z - y = (1-r) • (T x-y) + (F z-F x) := by
      unfold z T
      module
    have hd := hf.dist_le_mul z hz x hx
    rw [dist_eq_norm,dist_eq_norm,show z-x = r • (y-T x) by unfold z; abel,
      norm_smul,Real.norm_of_nonneg hr.le,norm_sub_rev y] at hd
    have hmin : ‖T x-y‖ ≤ ‖T z-y‖ := hm hz
    rw [hid] at hmin
    have hn := hmin.trans (norm_add_le _ _)
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hr1.le)] at hn
    have hp := mul_pos (mul_pos (sub_pos.mpr hl) hr) (norm_sub_pos_iff.mpr hne)
    linarith
  refine ⟨x,?_,he⟩
  by_contra hn
  obtain ⟨i,hi⟩ := P.active hx hn
  have hz := ht x hx i hi
  have hpos : 0 < P.gap i (x+F x) := by change 0 < P.gap i (T x); rw [he]; exact (P.inside y).mp hy i
  simp only [gap,lin,inner_sub_right,inner_add_right,hz] at hi hpos
  linarith

end Polygon

end RitzPk.PlanarV5.Regular
