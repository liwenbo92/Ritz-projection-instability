import RitzPk.FixedV5Support
import RitzPk.V05Dilation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def box (d : ℕ) : TopologicalSpace.Opens (E d) :=
  ⟨{x | ∀ i, 0 < x i ∧ x i < 1}, by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)⟩

theorem box_scale {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (x : E d) (hx : x ∈ box d) :
    s • x ∈ box d := by
  intro i
  exact ⟨mul_pos hs (hx i).1,(mul_le_of_le_one_left (hx i).1.le hs').trans_lt (hx i).2⟩

theorem box_norm {x : E d} (hx : x ∈ box d) : ‖x‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin d, (1:ℝ) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Real.norm_of_nonneg (hx i).1.le]
      exact pow_le_one₀ (hx i).1.le (hx i).2.le
    _ = _ := by simp

theorem box_bounded (d : ℕ) : Bornology.IsBounded (box d : Set (E d)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨Real.sqrt d,fun x hx => by rw [Metric.mem_closedBall,dist_zero_right]; exact box_norm hx⟩

def center (d : ℕ) : E d := WithLp.toLp 2 (fun _ => (1:ℝ)/2)

theorem center_inside (d : ℕ) : center d ∈ box d := by
  intro i
  change 0 < (1:ℝ)/2 ∧ (1:ℝ)/2 < 1
  norm_num

theorem zero_out (hd : 0 < d) : (0 : E d) ∉ box d :=
  fun h => (lt_irrefl (0:ℝ)) (h ⟨0,hd⟩).1

theorem zero_boundary (hd : 0 < d) : (0 : E d) ∈ frontier (box d : Set (E d)) := by
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun i => dyadic i • center d,fun i =>
    box_scale (dyadic_pos i) (dyadic_le_of_le (Nat.zero_le i) |>.trans (by simp [dyadic]))
      _ (center_inside d),?_⟩,fun h => zero_out hd (interior_subset h)⟩
  simpa using dyadic_tendsto_zero.smul_const (center d)

theorem shrinks {s : ℕ → ℝ} (hs : ∀ i, 0 < s i)
    (ht : Tendsto s atTop (𝓝 0)) (f : TestFunction (box d) ℝ ⊤) :
    Shrinks (fun i => dilate (s i) f) := by
  intro ε hε
  have h : Tendsto (fun i => s i * Real.sqrt d) atTop (𝓝 0) := by
    simpa using ht.mul_const (Real.sqrt d)
  filter_upwards [h.eventually (gt_mem_nhds hε)] with i hi x hx
  change (s i)^2 * f ((s i)⁻¹ • x) ≠ 0 at hx
  have hh := box_norm (f.tsupport_subset (subset_tsupport f (right_ne_zero_of_mul hx)))
  have hl := (mul_le_mul_of_nonneg_left hh (hs i).le).trans_lt hi
  rw [← Real.norm_of_nonneg (hs i).le, ← norm_smul,Real.norm_of_nonneg (hs i).le,smul_inv_smul₀ (hs i).ne'] at hl
  exact hl

end RitzPk.CornerV5
