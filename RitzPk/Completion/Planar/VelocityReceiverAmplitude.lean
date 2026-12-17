import RitzPk.Completion.Planar.VelocityReceiverData

/-!
# Receiver amplitude for independent complete root and velocity data

The physical receiver boundary stays O(epsilon) in tangential material
distance from the common parent vertex. Its complete trial polynomial
is a root polynomial plus epsilon times the complete material correction.
The positive input action includes the raw common child constant.

The resulting constant is chosen after u,eta and before zeta,epsilon,
all states and all sample points. No u-uniform estimate is asserted.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem velocityReceiverBoundary_material (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) (t : ℝ) :
    (velocityRetainedPolynomial hk strip hp x v c (receiverBoundaryOwner e)).val
        (receiverSourceEdgePoint alpha p e t)=
      lineValue (literalCollarTrace hk x (retainedCollarEdgeIndex (receiverBoundaryOwner e)))
        ((receiverBoundaryMaterialPoint alpha p e t) 0)+
      p.epsilon*((velocityTrialDeviationLinear hk strip alpha p
        (retainedCollarEdgeIndex (receiverBoundaryOwner e)) (x,v,c)).val
          (retainedCollarCellIndex (receiverBoundaryOwner e))).val
            (receiverBoundaryMaterialPoint alpha p e t) := by
  rw [← receiverBoundaryMaterialPoint_map hp e t]
  unfold velocityRetainedPolynomial velocityPhysicalCollar finitePhysicalCollarTrial
  rw [physicalCollarTransport_at_map,velocityTrialDeviationLinear_apply]
  rfl

theorem velocityReceiverBoundary_amplitude_bound (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ hp : Positive alpha p, p.epsilon ≤ 1/4 →
      ∀ x v : PlanarState k alpha, ∀ c : ℝ, ∀ e : Fin 4, ∀ t ∈ Icc (0:ℝ) 1,
        |(velocityRetainedPolynomial hk strip hp x v c (receiverBoundaryOwner e)).val
            (receiverSourceEdgePoint alpha p e t)-receiverTrialCommonValue x| ≤
          C*p.epsilon*Real.sqrt (velocityInputSq (x,v,c)) := by
  have htraceExists (e : Fin 4) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ x : PlanarState k alpha, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        |lineValue (literalCollarTrace hk x e) t-lineValue (literalCollarTrace hk x e) s| ≤
          C*Real.sqrt (stateSq x)*|t-s| :=
    stateLine_unit_lipschitz (literalCollarTraceLinear hk alpha e)
  choose C hC htrace using htraceExists
  let B : ℝ := ∑ e : Fin 4, C e
  have hB (e : Fin 4) : C e ≤ B :=
    Finset.single_le_sum (fun a _ => (show (0:ℝ) ≤ 1 by norm_num).trans (hC a))
      (Finset.mem_univ e)
  have hBpos : 1 ≤ B := (hC 0).trans (hB 0)
  obtain ⟨D,hD,hdev⟩ := velocityTrialDeviation_uniform_bound hk strip alpha u eta
  refine ⟨2*B+D,by linarith,?_⟩
  intro p hpu hpeta hp he x v c e t ht
  let z := receiverBoundaryMaterialPoint alpha p e t
  let a := retainedCollarEdgeIndex (receiverBoundaryOwner e)
  let i := retainedCollarCellIndex (receiverBoundaryOwner e)
  let w : VelocityTrialInput k alpha := (x,v,c)
  have hz : z ∈ stripCell i := receiverBoundaryMaterialPoint_mem hp he e t ht
  have hbase := htrace a x (receiverBoundaryBase e) (receiverBoundaryBase_mem e)
    (z 0) (stripCell_horizontal_unit i z hz)
  rw [receiverBoundaryBase_value] at hbase
  have hdist : |z 0-receiverBoundaryBase e| ≤ 2*p.epsilon :=
    receiverBoundaryMaterialPoint_near hp he e t ht
  have hC0 : 0 ≤ C a := (show (0:ℝ) ≤ 1 by norm_num).trans (hC a)
  have hsqrt : Real.sqrt (stateSq x) ≤ Real.sqrt (velocityInputSq w) :=
    Real.sqrt_le_sqrt (velocityInputSq_root_le w)
  have hb : |lineValue (literalCollarTrace hk x a) (z 0)-receiverTrialCommonValue x| ≤
      (2*B)*p.epsilon*Real.sqrt (velocityInputSq w) := by
    calc
      _ ≤ C a*Real.sqrt (stateSq x)*(2*p.epsilon) :=
        hbase.trans (mul_le_mul_of_nonneg_left hdist (mul_nonneg hC0 (Real.sqrt_nonneg _)))
      _ ≤ C a*Real.sqrt (velocityInputSq w)*(2*p.epsilon) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hC0)
          (by linarith [hp.epsilon_pos])
      _ ≤ B*Real.sqrt (velocityInputSq w)*(2*p.epsilon) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hB a) (Real.sqrt_nonneg _))
          (by linarith [hp.epsilon_pos])
      _ = _ := by ring
  have hd := hdev p hpu hpeta w a i z hz
  rw [velocityReceiverBoundary_material]
  change |lineValue (literalCollarTrace hk x a) (z 0)+
    p.epsilon*((velocityTrialDeviationLinear hk strip alpha p a w).val i).val z-
      receiverTrialCommonValue x| ≤ _
  rw [show lineValue (literalCollarTrace hk x a) (z 0)+
    p.epsilon*((velocityTrialDeviationLinear hk strip alpha p a w).val i).val z-
      receiverTrialCommonValue x=
    (lineValue (literalCollarTrace hk x a) (z 0)-receiverTrialCommonValue x)+
      p.epsilon*((velocityTrialDeviationLinear hk strip alpha p a w).val i).val z by ring]
  calc
    _ ≤ |lineValue (literalCollarTrace hk x a) (z 0)-receiverTrialCommonValue x|+
      |p.epsilon*((velocityTrialDeviationLinear hk strip alpha p a w).val i).val z| := abs_add_le _ _
    _ ≤ (2*B)*p.epsilon*Real.sqrt (velocityInputSq w)+
        p.epsilon*(D*Real.sqrt (velocityInputSq w)) := by
      rw [abs_mul,abs_of_pos hp.epsilon_pos]
      exact add_le_add hb (mul_le_mul_of_nonneg_left hd hp.epsilon_pos.le)
    _ = _ := by ring

/-- The auxiliary datum is constant off the four boundary edges, so
the amplitude estimate is genuinely global and can be sampled on a
fixed reference complex after physical homothety. -/
theorem velocityReceiverData_amplitude_bound (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ hp : Positive alpha p, p.epsilon ≤ 1/4 →
      ∀ x v : PlanarState k alpha, ∀ c : ℝ, ∀ z : E 2,
        |velocityReceiverData hk strip hp x v c z-receiverTrialCommonValue x| ≤
          C*p.epsilon*Real.sqrt (velocityInputSq (x,v,c)) := by
  obtain ⟨C,hC,hbound⟩ := velocityReceiverBoundary_amplitude_bound hk strip alpha u eta
  refine ⟨C,hC,?_⟩
  intro p hpu hpeta hp he x v c z
  unfold velocityReceiverData
  split_ifs with h
  · obtain ⟨t,ht,hz⟩ := receiverBoundaryFace_parameter alpha p h.choose z h.choose_spec
    simpa only [hz] using hbound p hpu hpeta hp he x v c h.choose t ht
  · simp only [sub_self,abs_zero]
    exact mul_nonneg
      (mul_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hC) hp.epsilon_pos.le)
      (Real.sqrt_nonneg _)

theorem velocityReceiverData_sample_squares_bound (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ hp : Positive alpha p, p.epsilon ≤ 1/4 →
      ∀ x v : PlanarState k alpha, ∀ c : ℝ,
      ∀ (I : Type*) [Fintype I] (z : I → E 2),
        (∑ a : I, (velocityReceiverData hk strip hp x v c (z a)-receiverTrialCommonValue x)^2) ≤
          (Fintype.card I:ℝ)*C^2*p.epsilon^2*velocityInputSq (x,v,c) := by
  obtain ⟨C,hC,hbound⟩ := velocityReceiverData_amplitude_bound hk strip alpha u eta
  refine ⟨C,hC,?_⟩
  intro p hpu hpeta hp he x v c I inst z
  have hsample (a : I) :
      (velocityReceiverData hk strip hp x v c (z a)-receiverTrialCommonValue x)^2 ≤
        C^2*p.epsilon^2*velocityInputSq (x,v,c) := by
    have h := hbound p hpu hpeta hp he x v c (z a)
    have hnon : 0 ≤ C*p.epsilon*Real.sqrt (velocityInputSq (x,v,c)) :=
      (abs_nonneg _).trans h
    have hs := mul_le_mul h h (abs_nonneg _) hnon
    calc
      _ ≤ (C*p.epsilon*Real.sqrt (velocityInputSq (x,v,c)))^2 := by
        simpa only [← sq,sq_abs] using hs
      _ = _ := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (velocityInputSq_nonnegative (x,v,c))]
  calc
    _ ≤ ∑ _a : I, C^2*p.epsilon^2*velocityInputSq (x,v,c) :=
      Finset.sum_le_sum (fun a _ => hsample a)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] <;> ring

end RitzPk.Completion.Planar
