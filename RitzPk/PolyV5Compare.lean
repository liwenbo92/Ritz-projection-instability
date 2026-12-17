import RitzPk.PolyV5Barrier
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
import RitzPk.PolyV5Maximum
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

def Good (h : ℝ) (x : V) := ∀ i j, P.gap i x ≤ h → P.gap j x ≤ h → i = j

variable [Fintype ι]
def barrier (h : ℝ) := ∑ a : ι × ι, P.term h a

theorem barrier_smooth (hh : 0 < h) : ContDiff ℝ ∞ (P.barrier h) := by
  rw [show P.barrier h = fun x => ∑ a, P.term h a x by ext; simp [barrier]]
  exact ContDiff.sum fun a _ => P.term_smooth hh a

theorem barrier_limit (hx : x ∈ Ω) :
    Tendsto (fun h => P.barrier h x) (𝓝 (0:ℝ)) (𝓝 (P.barrier 0 x)) := by
  simp only [barrier,Finset.sum_apply]
  exact tendsto_finsetSum _ fun a _ => P.term_limit a hx

theorem barrier_large (hh : 0 < h) (hx : x ∈ K) (hb : ¬ P.Good h x) :
    1 ≤ h * P.barrier h x := by
  unfold Good at hb
  push Not at hb
  obtain ⟨i,j,hi,hj,hn⟩ := hb
  rw [barrier,Finset.sum_apply]
  exact (P.term_large hh hx i j hn hi hj).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun a _ => (P.term_pos hh hx a).le) (Finset.mem_univ (i,j))) hh.le)

variable [Nonempty ι]
theorem barrier_neg (hh : 0 < h) (hx : x ∈ K) : lap (P.barrier h) x < 0 := by
  rw [barrier,lap_sum _ (P.term_smooth hh),Finset.sum_apply]
  exact Finset.sum_neg (fun a _ => P.term_neg hh hx a) Finset.univ_nonempty

theorem compare (hh : 0 < h) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ y ∈ K, P.Good h y → (y ∉ Ω → f y = 0) ∧ lap f y = 0)
    {ε : ℝ} (he : 0 < ε) (hu : ∀ y ∈ K, h * f y ≤ ε) :
    ∀ y ∈ K, f y ≤ ε * P.barrier h y := by
  have hs := P.barrier_smooth hh
  have ht : ContDiff ℝ ∞ (ε • P.barrier h) := contDiff_const.smul hs
  suffices ∀ y ∈ K, (f - ε • P.barrier h) y ≤ 0 from
    fun y hy => sub_nonpos.mp (this y hy)
  apply maximum P.compact (hf.sub ht)
  intro y hy hpos
  change 0 < f y - ε * P.barrier h y at hpos
  have hg : P.Good h y := by
    by_contra hb
    have h1 := P.barrier_large hh hy hb
    nlinarith [hu y hy,mul_pos hh hpos,mul_le_mul_of_nonneg_left h1 he.le]
  obtain ⟨hb,hl⟩ := hz y hy hg
  constructor
  · have hnn : 0 ≤ P.barrier h y := by
      rw [barrier,Finset.sum_apply]
      exact Finset.sum_nonneg fun a _ => (P.term_pos hh hy a).le
    have ho : y ∈ Ω := by
      by_contra ho
      rw [hb ho] at hpos
      exact (not_lt_of_ge (sub_nonpos.mpr (mul_nonneg he.le hnn))) hpos
    exact interior_maximal subset_closure Ω.isOpen ho
  · change 0 < lap (f - ε • P.barrier h) y
    rw [lap_sub hf ht,lap_scale hs,Pi.sub_apply,hl,Pi.smul_apply,smul_eq_mul]
    exact sub_pos.mpr (mul_neg_of_pos_of_neg he (P.barrier_neg hh hy))

theorem limit_nonpos {u : ℝ → V → ℝ}
    (hs : ∀ h, 0 < h → ContDiff ℝ ∞ (u h))
    (hz : ∀ h, 0 < h → ∀ y ∈ K, P.Good h y → (y ∉ Ω → u h y = 0) ∧ lap (u h) y = 0)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ K, h * u h y ≤ ε)
    (hx : x ∈ Ω) {b : ℝ} (hb : Tendsto (fun h => u h x) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    b ≤ 0 := by
  have hlim := P.barrier_limit hx
  have heps : ∀ ε : ℝ, 0 < ε → b ≤ ε * P.barrier 0 x := by
    intro ε he
    apply le_of_tendsto_of_tendsto hb
      (tendsto_const_nhds.mul (hlim.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin,hu ε he] with h hh ha
    exact P.compare hh (hs h hh) (hz h hh) he ha x (subset_closure hx)
  have ht : Tendsto (fun t : ℝ => t * P.barrier 0 x) (𝓝[>] 0) (𝓝 (0 * P.barrier 0 x)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  simpa using ge_of_tendsto ht (show ∀ᶠ t in 𝓝[>] (0:ℝ), b ≤ t * P.barrier 0 x from
      eventually_mem_nhdsWithin.mono fun t ht => heps t ht)

end Polygon

end RitzPk.PlanarV5.Regular
