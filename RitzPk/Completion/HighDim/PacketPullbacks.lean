import RitzPk.Completion.HighDim.KernelPropagation
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Literal child packets and the physical invariant box

The actual child indices are reindexed bijectively by complete binary
packets. The translation, common signed rotation and child weight remain
the ones in `MaterialGeometry`. In particular, equality of the two stage
operators is proved for every complete tangential polynomial, including
the highest total-degree coefficients.

Box invariance is obtained from actual closed-child containment. A point
of the closed tangential box has a representative with normal coordinate
minus one in the closure of the literal notched parent; no convexity of
that nonconvex parent is asserted.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {d k : ℕ} {p : PacketParameters d k}

/-- The physical negative-normal slice avoids the closed root notch. -/
theorem closedBox_lift_mem_parent_closure (Q : MaterialGeometry d k p)
    (z : E (d-1)) (hz : z ∈ p.closedBox) :
    p.tangentialLift z-Q.normalAxis ∈ closure (Q.G.parent : Set (E d)) := by
  let f : ℝ → E d := fun t => t • p.tangentialLift z-Q.normalAxis
  have hf : Continuous f := (continuous_id.smul continuous_const).sub continuous_const
  have hm : MapsTo f (Ioo (0 : ℝ) 1) (Q.G.parent : Set (E d)) := by
    intro t ht
    rw [Q.parent_eq]
    have hn : p.normalCoordinate (f t) = -1 := by
      simp [f, PacketParameters.normalCoordinate, PacketParameters.tangentialLift,
        PacketParameters.normalIndex, MaterialGeometry.normalAxis,
        PiLp.sub_apply, PiLp.smul_apply]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      have hjn : PacketParameters.tangentialIndex j ≠ p.normalIndex := by
        intro he
        have hval := congrArg Fin.val he
        simp only [PacketParameters.tangentialIndex, PacketParameters.normalIndex] at hval
        have hlt := j.isLt
        omega
      unfold PacketParameters.tangentialIndex at hjn
      have he : f t (PacketParameters.tangentialIndex j) = t*z j := by
        simp [f, PacketParameters.tangentialLift, PacketParameters.tangentialIndex,
          MaterialGeometry.normalAxis, hjn, j.isLt, PiLp.sub_apply, PiLp.smul_apply]
      rw [he, abs_mul, abs_of_pos ht.1]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hz j) ht.1.le)
        (by nlinarith [p.halfWidth_pos j,ht.2])
    · rw [hn]
      norm_num
    · intro hnotch
      have hnonneg := hnotch.1
      rw [hn] at hnonneg
      norm_num at hnonneg
  have hone : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  simpa [f] using hm.closure hf hone

/-- The actual physical pullback preserves the whole closed box. Its
translation is not dropped, and the nonconvex notch is not filled. -/
theorem physicalTangentialPullback_invariant (Q : MaterialGeometry d k p)
    (i : Fin Q.G.count) (z : E (d-1)) (hz : z ∈ p.closedBox) :
    physicalTangentialPullback Q i z ∈ p.closedBox := by
  let x := p.tangentialLift z-Q.normalAxis
  have hx := closedBox_lift_mem_parent_closure Q z hz
  have hchild : (Q.G.child i).apply x ∈ (Q.G.parent : Set (E d)) :=
    Q.G.childInterior i ⟨x, hx, rfl⟩
  have hproj : p.tangentialProjection x = z := by
    ext j
    have hjn : PacketParameters.tangentialIndex j ≠ p.normalIndex := by
      intro he
      have hv := congrArg Fin.val he
      simp only [PacketParameters.tangentialIndex, PacketParameters.normalIndex] at hv
      have hlt := j.isLt
      omega
    unfold PacketParameters.tangentialIndex at hjn
    simp [x, PacketParameters.tangentialProjection, PacketParameters.tangentialLift,
      PacketParameters.tangentialIndex, MaterialGeometry.normalAxis, hjn, j.isLt,
      PiLp.sub_apply]
  rw [Q.parent_eq] at hchild
  rw [← hproj, ← physicalTangentialPullback_represents]
  intro j
  exact (hchild.1.1 j).le

namespace PacketParameters

theorem packetSize_dvd_childCount (p : PacketParameters d k) :
    2^(k+1) ∣ p.childCount := by
  have hd : d-2 = (d-3)+1 := by have := p.dimension; omega
  rw [childCount, hd, pow_succ]
  exact Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_left_of_dvd p.divisible (p.M^(d-3))) 3

def packetCount (p : PacketParameters d k) : ℕ := p.childCount / 2^(k+1)

theorem packetCount_mul_size (p : PacketParameters d k) :
    p.packetCount * 2^(k+1) = p.childCount :=
  Nat.div_mul_cancel p.packetSize_dvd_childCount

end PacketParameters

/-- This enumerates every original child once. Complete packet blocks,
not an assumed equality of stage cardinalities, drive cancellation. -/
def packetChildEquiv (Q : MaterialGeometry d k p) :
    (Fin p.packetCount × PacketWord (k+1)) ≃ Fin Q.G.count :=
  ((Equiv.prodCongr (Equiv.refl (Fin p.packetCount)) (packetNodeEquiv (k+1))).trans
    finProdFinEquiv).trans (finCongr (p.packetCount_mul_size.trans Q.count_eq.symm))

theorem packetChildEquiv_val (Q : MaterialGeometry d k p)
    (b : Fin p.packetCount) (w : PacketWord (k+1)) :
    (packetChildEquiv Q (b,w)).val = packetNode (k+1) w+2^(k+1)*b.val := by
  simp [packetChildEquiv, finProdFinEquiv_apply_val, packetNodeEquiv]

def materialStage (Q : MaterialGeometry d k p) (i : Fin Q.G.count) : Bool :=
  p.stage ⟨i.val, by rw [← Q.count_eq]; exact i.isLt⟩

theorem materialStage_packet (Q : MaterialGeometry d k p)
    (b : Fin p.packetCount) (w : PacketWord (k+1)) :
    materialStage Q (packetChildEquiv Q (b,w)) = packetParity (k+1) w := by
  have hmod : (packetChildEquiv Q (b,w)).val % 2^(k+1) = packetNode (k+1) w := by
    rw [packetChildEquiv_val]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (packetNode_lt (k+1) w)]
  have hdecode : packetDecode (k+1)
      ⟨(packetChildEquiv Q (b,w)).val % 2^(k+1), Nat.mod_lt _ (by positivity)⟩ = w := by
    apply packetNode_injective (k+1)
    rw [packetNode_decode]
    exact hmod
  simpa only [materialStage, PacketParameters.stage, hdecode]

def packetStep (p : PacketParameters d k) : E (d-1) :=
  WithLp.toLp 2 (fun j => if j.val = 0 then 40*p.ratio else 0)

def packetBase (p : PacketParameters d k) (b : Fin p.packetCount) : E (d-1) :=
  WithLp.toLp 2 (fun j => if j.val = 0 then
    40*p.ratio*(((2^(k+1)*b.val : ℕ) : ℝ)-((p.childCount : ℝ)-1)/2) else 0)

/-- The common linear part is read from an actual child rotation. -/
def packetLinearPullback (Q : MaterialGeometry d k p) :
    E (d-1) →ᵃ[ℝ] E (d-1) :=
  (p.tangentialProjectionLinear.comp
    ((p.ratio • (Q.G.child ⟨0, Q.G.countPos⟩).rotation.toLinearEquiv.toLinearMap).comp
      p.tangentialLiftLinear)).toAffineMap

theorem physicalTangentialPullback_packet (Q : MaterialGeometry d k p)
    (b : Fin p.packetCount) (w : PacketWord (k+1)) (z : E (d-1)) :
    physicalTangentialPullback Q (packetChildEquiv Q (b,w)) z =
      tangentialPacketMap (packetBase p b) (packetStep p) (packetLinearPullback Q)
        (k+1) w z := by
  ext j
  change ((Q.G.child (packetChildEquiv Q (b,w))).translation+
      (Q.G.child (packetChildEquiv Q (b,w))).ratio •
        (Q.G.child (packetChildEquiv Q (b,w))).rotation (p.tangentialLift z))
      (PacketParameters.tangentialIndex j) =
      (packetBase p b+p.tangentialProjection (p.ratio •
        (Q.G.child ⟨0,Q.G.countPos⟩).rotation (p.tangentialLift z))+
        (packetNode (k+1) w : ℝ) • packetStep p) j
  rw [Q.childTranslation, Q.childRatio, Q.childRotation, Q.childRotation]
  simp only [packetBase,packetStep,PacketParameters.tangentialProjection,PiLp.add_apply,
    PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
    PacketParameters.childCenter,PacketParameters.tangentialIndex,
    packetChildEquiv_val,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  split_ifs <;> ring

def physicalPolynomialPullback (Q : MaterialGeometry d k p) (i : Fin Q.G.count) :
    Module.End ℝ (totalDegreeSpace (d-1) k) where
  toFun q := ⟨fun z => q.val (physicalTangentialPullback Q i z),
    totalDegree_comp_affine q.property _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def physicalStagePullback (Q : MaterialGeometry d k p) (b : Bool) :
    Module.End ℝ (totalDegreeSpace (d-1) k) :=
  ∑ i, if materialStage Q i = b then Q.weight i • physicalPolynomialPullback Q i else 0

def physicalFullPullback (Q : MaterialGeometry d k p) :
    Module.End ℝ (totalDegreeSpace (d-1) k) :=
  ∑ i, Q.weight i • physicalPolynomialPullback Q i

theorem physicalStagePullback_apply (Q : MaterialGeometry d k p) (b : Bool)
    (q : totalDegreeSpace (d-1) k) (z : E (d-1)) :
    (physicalStagePullback Q b q).val z =
      ∑ i, if materialStage Q i = b then
        Q.weight i*q.val (physicalTangentialPullback Q i z) else 0 := by
  simp only [physicalStagePullback,LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

theorem physicalStagePullback_eq_packet (Q : MaterialGeometry d k p) (b : Bool) :
    physicalStagePullback Q b = p.ratio^(d-2) •
      tangentialNetworkStage k (packetBase p) (packetStep p) (packetLinearPullback Q) b := by
  ext q z
  rw [physicalStagePullback_apply]
  rw [← (packetChildEquiv Q).sum_comp (fun i => if materialStage Q i = b then
    Q.weight i*q.val (physicalTangentialPullback Q i z) else 0)]
  rw [Fintype.sum_prod_type]
  simp only [materialStage_packet, MaterialGeometry.weight, Q.childRatio,
    physicalTangentialPullback_packet, tangentialNetworkStage,
    tangentialStagePullback, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, tangentialPacketPullback, apply_ite, LinearMap.zero_apply,
    Submodule.coe_zero, Pi.zero_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  split_ifs <;> simp

/-- Exact equality of the two physical weighted stage operators. -/
theorem physicalStagePullback_eq (Q : MaterialGeometry d k p) :
    physicalStagePullback Q false = physicalStagePullback Q true := by
  rw [physicalStagePullback_eq_packet, physicalStagePullback_eq_packet,
    tangentialNetworkStage_eq]

theorem physicalFullPullback_eq_stages (Q : MaterialGeometry d k p) :
    physicalFullPullback Q = physicalStagePullback Q false+physicalStagePullback Q true := by
  unfold physicalFullPullback physicalStagePullback
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : materialStage Q i <;> simp [h]

/-- The middle polynomial cancels, but is never identified with either
outside polynomial. The factor one half is forced by complete packets. -/
theorem physical_three_network_difference (Q : MaterialGeometry d k p)
    (q : Fin 3 → totalDegreeSpace (d-1) k) :
    physicalStagePullback Q false (q 1-q 0)+
      physicalStagePullback Q true (q 2-q 1) =
        (1/2 : ℝ) • physicalFullPullback Q (q 2-q 0) := by
  rw [← physicalStagePullback_eq, physicalFullPullback_eq_stages,
    ← physicalStagePullback_eq, LinearMap.add_apply, ← map_add]
  have hq : q 1-q 0+(q 2-q 1) = q 2-q 0 := by abel
  rw [hq, smul_add, ← add_smul]
  norm_num

end RitzPk.Completion.HighDim
