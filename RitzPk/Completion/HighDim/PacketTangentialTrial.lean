import RitzPk.Completion.HighDim.PacketTrialExpressions
import RitzPk.Completion.HighDim.PacketSlabBoundary
import RitzPk.Completion.HighDim.PacketEntrances

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions
open RitzPk.Completion.HighDim
open scoped BigOperators Classical

variable {p M : ℕ}

def rootTrialExpr (p : ℕ) : Expr (Ambient p) := (zCoord p 0).packetRidge

def childTrialValue (hp : 0 < p) (M : ℕ) (stage : Bool) (z : Z p) : ℝ :=
  (1/2 : ℝ)*PacketParameters.ridge (-(scale M)⁻¹*z (routingSecond hp)) +
    if stage then 1/2 else 0

def childTrialExpr (hp : 0 < p) (M : ℕ) (stage : Bool) : Expr (Ambient p) :=
  .add (.scale (1/2) ((Expr.scale (-(scale M)⁻¹) (zCoord p (routingSecond hp))).packetRidge))
    (.const (if stage then 1/2 else 0))

@[simp] theorem rootTrialExpr_eval (p : ℕ) (x : Ambient p) :
    (rootTrialExpr p).eval x=PacketParameters.ridge (x.1 0) := by
  simp only [rootTrialExpr,Expr.packetRidge_eval,zCoord_eval]

@[simp] theorem childTrialExpr_eval (hp : 0 < p) (M : ℕ) (stage : Bool)
    (x : Ambient p) : (childTrialExpr hp M stage).eval x=childTrialValue hp M stage x.1 := by
  simp only [childTrialExpr,Expr.eval,Expr.packetRidge_eval,zCoord_eval,
    Expr.const_eval,childTrialValue]

theorem childTrialValue_mem_unit (hp : 0 < p) (M : ℕ) (stage : Bool) (z : Z p) :
    childTrialValue hp M stage z ∈ Icc (0 : ℝ) 1 := by
  have h := packet_ridge_mem_unit (-(scale M)⁻¹*z (routingSecond hp))
  cases stage <;> simp only [childTrialValue,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith [h.1,h.2]

/-- Four times the original bump creates a genuine flat collar around
the complete child entrance while retaining the same disjoint support. -/
def trialBump (p M : ℕ) (i : Fin (childCount p M)) (z : Z p) : ℝ :=
  min 1 (4*bump p M i z)

def trialBumpExpr (p M : ℕ) (i : Fin (childCount p M)) : Expr (Ambient p) :=
  .minimum (.const 1) (.scale 4 (bumpExpr p M i))

@[simp] theorem trialBumpExpr_eval (p M : ℕ) (i : Fin (childCount p M))
    (x : Ambient p) : (trialBumpExpr p M i).eval x=trialBump p M i x.1 := by
  simp only [trialBumpExpr,Expr.eval,Expr.const_eval,bumpExpr_eval,trialBump]

theorem trialBump_nonneg (p M : ℕ) (i : Fin (childCount p M)) (z : Z p) :
    0 ≤ trialBump p M i z :=
  le_min (by norm_num) (mul_nonneg (by norm_num) (bump_nonneg p M i z))

theorem trialBump_le_one (p M : ℕ) (i : Fin (childCount p M)) (z : Z p) :
    trialBump p M i z ≤ 1 := min_le_left _ _

theorem trialBump_zero_of_bump_zero {i : Fin (childCount p M)} {z : Z p}
    (h : bump p M i z=0) : trialBump p M i z=0 := by
  simp [trialBump,h]

theorem trialBump_pos_mem (hM : 0 < M) {i : Fin (childCount p M)} {z : Z p}
    (h : 0 < trialBump p M i z) : z ∈ projectedBox p M i (2*scale M) := by
  have hb : 0 < bump p M i z := by
    have hc := h.trans_le (min_le_right 1 (4*bump p M i z))
    linarith
  exact bump_pos_mem hM i z hb

theorem trialBump_disjoint (hM : 0 < M) {i j : Fin (childCount p M)}
    (hij : i ≠ j) {z : Z p} (hi : 0 < trialBump p M i z) :
    trialBump p M j z=0 := by
  apply le_antisymm _ (trialBump_nonneg p M j z)
  by_contra! hj
  exact Set.disjoint_left.mp (expanded_disjoint hM hij)
    (trialBump_pos_mem hM hi) (trialBump_pos_mem hM hj)

theorem trialBump_one_on_flat_box (hM : 0 < M) (i : Fin (childCount p M))
    {z : Z p} (hz : z ∈ projectedBox p M i ((3/2)*scale M)) :
    trialBump p M i z=1 := by
  have ht : 0 < scale M := by unfold scale; positivity
  have he := (boxExcess_le_iff i z ((3/2)*scale M) (by positivity)).mpr hz
  have hdiv : boxExcess p M i z/(2*scale M) ≤ 3/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*scale M)).mpr
    nlinarith
  have hb : 1/4 ≤ bump p M i z := by
    exact (show 1/4 ≤ 1-boxExcess p M i z/(2*scale M) by linarith).trans
      (le_max_right _ _)
  exact min_eq_left (by linarith)

def slabTrialValue (hp : 0 < p) (M : ℕ)
    (σ : Fin (childCount p M) → Bool) (z : Z p) : ℝ :=
  PacketParameters.ridge (z 0) + ∑ i,
    (intervalClip (PacketParameters.ridge (z 0)) (childTrialValue hp M (σ i) z)
      (1-trialBump p M i z)-PacketParameters.ridge (z 0))

def slabTrialExpr (hp : 0 < p) (M : ℕ)
    (σ : Fin (childCount p M) → Bool) : Expr (Ambient p) :=
  .add (rootTrialExpr p) (Expr.sum Finset.univ (fun i =>
    ((rootTrialExpr p).intervalClip (childTrialExpr hp M (σ i))
      ((Expr.const 1).sub (trialBumpExpr p M i))).sub (rootTrialExpr p)))

@[simp] theorem slabTrialExpr_eval (hp : 0 < p) (M : ℕ)
    (σ : Fin (childCount p M) → Bool) (x : Ambient p) :
    (slabTrialExpr hp M σ).eval x=slabTrialValue hp M σ x.1 := by
  simp [slabTrialExpr,Expr.eval,Expr.sum_eval,Expr.sub_eval,
    Expr.intervalClip_eval,rootTrialExpr_eval,childTrialExpr_eval,Expr.const_eval,
    trialBumpExpr_eval,slabTrialValue]

theorem slabTrialValue_eq_root_of_zero (hp : 0 < p)
    (σ : Fin (childCount p M) → Bool) {z : Z p}
    (hz : ∀ i, trialBump p M i z=0) :
    slabTrialValue hp M σ z=PacketParameters.ridge (z 0) := by
  unfold slabTrialValue
  have hterm (i : Fin (childCount p M)) :
      intervalClip (PacketParameters.ridge (z 0)) (childTrialValue hp M (σ i) z)
        (1-trialBump p M i z)-PacketParameters.ridge (z 0)=0 := by
    rw [hz i,sub_zero,intervalClip_wide (packet_ridge_mem_unit _)
      (childTrialValue_mem_unit hp M (σ i) z) le_rfl,sub_self]
  simp only [hterm,Finset.sum_const_zero,add_zero]

theorem slabTrialValue_eq_clip (hp : 0 < p) (hM : 0 < M)
    (σ : Fin (childCount p M) → Bool) {z : Z p}
    {i : Fin (childCount p M)} (hi : 0 < trialBump p M i z) :
    slabTrialValue hp M σ z=
      intervalClip (PacketParameters.ridge (z 0)) (childTrialValue hp M (σ i) z)
        (1-trialBump p M i z) := by
  unfold slabTrialValue
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _hj hji
    rw [trialBump_disjoint hM hji.symm hi,sub_zero,
      intervalClip_wide (packet_ridge_mem_unit _)
        (childTrialValue_mem_unit hp M (σ j) z) le_rfl,sub_self]
  · simp

theorem slabTrialValue_mem_unit (hp : 0 < p) (hM : 0 < M)
    (σ : Fin (childCount p M) → Bool) (z : Z p) :
    slabTrialValue hp M σ z ∈ Icc (0 : ℝ) 1 := by
  by_cases he : ∃ i, 0 < trialBump p M i z
  · obtain ⟨i,hi⟩ := he
    rw [slabTrialValue_eq_clip hp hM σ hi]
    exact intervalClip_mem_unit (packet_ridge_mem_unit _)
      (childTrialValue_mem_unit hp M (σ i) z)
      (sub_nonneg.mpr (trialBump_le_one p M i z))
  · have hz (i : Fin (childCount p M)) : trialBump p M i z=0 :=
      le_antisymm (le_of_not_gt (fun hi => he ⟨i,hi⟩)) (trialBump_nonneg p M i z)
    rw [slabTrialValue_eq_root_of_zero hp σ hz]
    exact packet_ridge_mem_unit _

/-- Complete enlarged child boxes, not only child ports. -/
theorem slabTrialValue_on_child_flat_box (hp : 0 < p) (hM : 0 < M)
    (σ : Fin (childCount p M) → Bool) (i : Fin (childCount p M))
    {z : Z p} (hz : z ∈ projectedBox p M i ((3/2)*scale M)) :
    slabTrialValue hp M σ z=childTrialValue hp M (σ i) z := by
  have hb := trialBump_one_on_flat_box hM i hz
  rw [slabTrialValue_eq_clip hp hM σ (i := i) (by rw [hb]; norm_num),
    hb,sub_self,intervalClip_zero]

theorem slabTrialValue_on_root_projection (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) {z : Z p} (hz : z ∈ rootSlabProjection p M) :
    slabTrialValue hp M σ z=PacketParameters.ridge (z 0) := by
  apply slabTrialValue_eq_root_of_zero hp σ
  intro i
  apply le_antisymm _ (trialBump_nonneg p M i z)
  by_contra! hi
  exact Set.disjoint_left.mp (expanded_disjoint_rootSlabProjection hp hlarge i)
    (trialBump_pos_mem (by omega) hi) hz

/-- The complete first-coordinate identity of the actual signed child
map, including the common stage-two additive half. -/
theorem childTrialValue_childProduct (hp : 0 < p) (hlarge : 100*100^p < M)
    (stage : Bool) (i : Fin (childCount p M)) (x : Ambient p) :
    childTrialValue hp M stage (childProduct hp hlarge i x).1=
      (1/2 : ℝ)*PacketParameters.ridge (x.1 0)+(if stage then 1/2 else 0) := by
  unfold childTrialValue
  rw [childProduct_second]
  have ht : scale M ≠ 0 := ne_of_gt (scale_small_of_large hp hlarge).1
  have he : -(scale M)⁻¹*(-scale M*x.1 0)=x.1 0 := by field_simp [ht] <;> ring
  rw [he]

end RitzPk.PacketPacking
