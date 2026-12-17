import RitzPk.Completion.HighDim.PacketFullTrial

/-!
# Whole entrance compatibility of the provisional full trial

Both entrance pyramids retain their complete closed bases.  The exact
first-coordinate intervals lie in the flat parts of the ridge.  The child
pyramids lie in a strictly smaller projected enlargement than the flat
plateau of the trial.  Thus the compatibility is on whole hulls, not only
at tips, ports or finitely many nodes.  The connecting tracks and their
constant neighborhoods remain a separate construction.

-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open RitzPk.Completion.HighDim.PacketParameters (portCenter)
open Set RitzPk.AffineExpressions RitzPk.Completion.HighDim
open scoped Classical

variable {p M : ℕ}

theorem ridge_on_port_interval (a : Fin 2) {s : ℝ}
    (hs : portCenter a-1/8 ≤ s ∧ s ≤ portCenter a+1/8) :
    PacketParameters.ridge s=(a.val : ℝ) := by
  fin_cases a
  · have hlo : ¬s ≤ -1/2 := by norm_num [portCenter] at hs; linarith
    have hhi : ¬s ≤ 1/2 := by norm_num [portCenter] at hs; linarith
    rw [PacketParameters.ridge, if_neg hlo, if_neg hhi]
    simp
  · have hlo : s ≤ -1/2 := by norm_num [portCenter] at hs; linarith
    simp [PacketParameters.ridge,hlo]

/-- The stricter radius leaves half a child scale before the flat
plateau ends.  No root envelope is substituted for the actual child. -/
theorem childEntrance_projected_one_scale (hp : 0 < p) (hlarge : 100*100^p < M)
    (i : Fin (childCount p M)) (a : Fin 2) {x : Ambient p}
    (hx : x ∈ childEntrance hp hlarge i a) :
    x.1 ∈ projectedBox p M i (scale M) := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [childProduct_apply]
  have hb := childEntranceLocal_bounds hp a hy
  have ht := scale_small_of_large hp hlarge
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  intro j
  refine Fin.cases ?_ (fun l => ?_) j
  · change |center p M i+scale M*y.1 (Fin.last p)-center p M i| ≤
      4*scale M+scale M
    rw [add_sub_cancel_left,abs_mul,abs_of_pos ht.1]
    nlinarith [mul_le_mul_of_nonneg_left hb.1 ht.1.le]
  · have hj : l.succ ≠ (0 : Fin (p+1)) := Fin.succ_ne_zero l
    have hs : |coordSign p l.succ.castSucc|=1 := by
      unfold coordSign; split_ifs <;> norm_num
    change |scale M*(coordSign p l.succ.castSucc*y.1 l.castSucc)-0| ≤
      projectedWidth p M l.succ+scale M
    rw [sub_zero,abs_mul,abs_of_pos ht.1,abs_mul,hs,one_mul,
      projectedWidth,if_neg hj,← halfWidth_succ p (M : ℝ) hMR l]
    have hw := halfWidth_ge_four p (M : ℝ) ht.2.2 l.castSucc
    have hyw : |y.1 l.castSucc| ≤ halfWidth p M l.castSucc := by linarith [hb.2 l]
    exact (mul_le_mul_of_nonneg_left hyw ht.1.le).trans (le_add_of_nonneg_right ht.1.le)

theorem slabTrialValue_on_root_entrance (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) (a : Fin 2) {x : Ambient p}
    (hx : x ∈ rootEntrance p M a) : slabTrialValue hp M σ x.1=(a.val : ℝ) := by
  have hz (i : Fin (childCount p M)) : trialBump p M i x.1=0 := by
    apply le_antisymm _ (trialBump_nonneg p M i x.1)
    by_contra! hi
    have he := expanded_avoids_notch hp hlarge i (trialBump_pos_mem (by omega) hi)
    linarith [(rootEntrance_last hp a hx).1]
  rw [slabTrialValue_eq_root_of_zero hp σ hz]
  exact ridge_on_port_interval a (portPyramid_first a (3/2) (-routingDepth M) hx)

theorem slabTrialValue_on_child_entrance (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) (i : Fin (childCount p M))
    (a : Fin 2) {x : Ambient p} (hx : x ∈ childEntrance hp hlarge i a) :
    slabTrialValue hp M σ x.1=(1/2 : ℝ)*(a.val : ℝ)+(if σ i then 1/2 else 0) := by
  have hb := childEntrance_projected_one_scale hp hlarge i a hx
  have ht := (scale_small_of_large hp hlarge).1
  have hflat : x.1 ∈ projectedBox p M i ((3/2)*scale M) := by
    intro j
    exact (hb j).trans (by linarith)
  rw [slabTrialValue_on_child_flat_box hp (by omega) σ i hflat]
  obtain ⟨y,hy,rfl⟩ := hx
  rw [childTrialValue_childProduct hp hlarge]
  rw [ridge_on_port_interval a
    (portPyramid_first a 5 (routingDepth M/scale M) hy)]

theorem fullTrial_on_root_entrance (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) (a : Fin 2) {x : Ambient p}
    (hx : x ∈ rootEntrance p M a) : fullTrial hp M σ x=(a.val : ℝ) := by
  have hs := rootEntrance_normal hp hlarge a hx
  have hd := (routingDepth_bounds hp hlarge).2.2
  have ht := (scale_small_of_large hp hlarge).1
  have hslab : |x.2| ≤ 2*scale M := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [fullTrial_on_slab hp hlarge σ hslab]
  exact slabTrialValue_on_root_entrance hp hlarge σ a hx

theorem fullTrial_on_child_entrance (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) (i : Fin (childCount p M))
    (a : Fin 2) {x : Ambient p} (hx : x ∈ childEntrance hp hlarge i a) :
    fullTrial hp M σ x=(1/2 : ℝ)*(a.val : ℝ)+(if σ i then 1/2 else 0) := by
  have hs := childEntrance_normal hp hlarge i a hx
  have hd := (routingDepth_bounds hp hlarge).2.2
  have ht := (scale_small_of_large hp hlarge).1
  have hslab : |x.2| ≤ 2*scale M := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [fullTrial_on_slab hp hlarge σ hslab]
  exact slabTrialValue_on_child_entrance hp hlarge σ i a hx

/-- The three constants are the original owners: zero, half, one. -/
theorem root_trial_owner_value (a : Fin 2) :
    (a.val : ℝ)=((rootNetwork a).val : ℝ)/2 := by
  fin_cases a <;> norm_num [rootNetwork]

theorem child_trial_owner_value (stage : Bool) (a : Fin 2) :
    (1/2 : ℝ)*(a.val : ℝ)+(if stage then 1/2 else 0)=
      ((childNetwork stage a).val : ℝ)/2 := by
  cases stage <;> fin_cases a <;> norm_num [childNetwork]

end RitzPk.PacketPacking
