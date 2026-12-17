import RitzPk.Completion.Planar.PolynomialStateBounds
import RitzPk.Completion.Planar.FullTrialEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverBoundaryMaterialVertex (alpha : ℝ) (p : Parameters) (e : Fin 4) (a : Fin 2) : E 2 :=
  retainedMaterialVertex alpha p (receiverBoundaryOwner e) (receiverBoundaryOwnerCorner e a)

def receiverBoundaryMaterialPoint (alpha : ℝ) (p : Parameters) (e : Fin 4) (t : ℝ) : E 2 :=
  (1-t) • receiverBoundaryMaterialVertex alpha p e 0+
    t • receiverBoundaryMaterialVertex alpha p e 1

def receiverBoundaryBase : Fin 4 → ℝ := ![1,1,0,0]

theorem collarCellMap_affine_combination (A edge D z w : E 2) (epsilon : ℝ)
    (i : Fin 2) (t : ℝ) :
    collarCellMap A edge D epsilon i ((1-t) • z+t • w)=
      (1-t) • collarCellMap A edge D epsilon i z+
        t • collarCellMap A edge D epsilon i w := by
  simp [collarCellMap,map_add,map_smul,smul_add,smul_smul] <;> module

theorem receiverBoundaryMaterialVertex_map (hp : Positive alpha p) (e : Fin 4) (a : Fin 2) :
    collarCellMap (literalCollarStart p (retainedCollarEdgeIndex (receiverBoundaryOwner e)))
      (literalCollarEdge p (retainedCollarEdgeIndex (receiverBoundaryOwner e)))
      (literalCollarDisplacement alpha p (retainedCollarEdgeIndex (receiverBoundaryOwner e)))
      p.epsilon (retainedCollarCellIndex (receiverBoundaryOwner e))
      (receiverBoundaryMaterialVertex alpha p e a)=
        receiverSourceVertex alpha p (if a=0 then e else e+1) :=
  (retainedMaterialVertex_map hp (receiverBoundaryOwner e) (receiverBoundaryOwnerCorner e a)).trans
    (receiverBoundaryOwner_vertex alpha p e a)

theorem receiverBoundaryMaterialPoint_map (hp : Positive alpha p) (e : Fin 4) (t : ℝ) :
    collarCellMap (literalCollarStart p (retainedCollarEdgeIndex (receiverBoundaryOwner e)))
      (literalCollarEdge p (retainedCollarEdgeIndex (receiverBoundaryOwner e)))
      (literalCollarDisplacement alpha p (retainedCollarEdgeIndex (receiverBoundaryOwner e)))
      p.epsilon (retainedCollarCellIndex (receiverBoundaryOwner e))
      (receiverBoundaryMaterialPoint alpha p e t)=receiverSourceEdgePoint alpha p e t := by
  rw [receiverBoundaryMaterialPoint,collarCellMap_affine_combination,
    receiverBoundaryMaterialVertex_map hp,receiverBoundaryMaterialVertex_map hp]
  simp only [ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false]
  rfl

theorem receiverBoundaryMaterialPoint_mem (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    receiverBoundaryMaterialPoint alpha p e t ∈
      stripCell (retainedCollarCellIndex (receiverBoundaryOwner e)) :=
  (stripCell_convex _)
    (retainedMaterialVertex_mem hp he (receiverBoundaryOwner e) (receiverBoundaryOwnerCorner e 0))
    (retainedMaterialVertex_mem hp he (receiverBoundaryOwner e) (receiverBoundaryOwnerCorner e 1))
    (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem stripCell_horizontal_unit (i : Fin 2) (z : E 2) (hz : z ∈ stripCell i) :
    z 0 ∈ Icc (0:ℝ) 1 := by
  fin_cases i
  · change 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0+z 1 ≤ 1 at hz
    exact ⟨hz.1,by linarith [hz.2.1,hz.2.2]⟩
  · change z 0 ≤ 1 ∧ z 1 ≤ 1 ∧ 1 ≤ z 0+z 1 at hz
    exact ⟨by linarith [hz.2.1,hz.2.2],hz.1⟩

theorem receiverBoundaryBase_mem (e : Fin 4) : receiverBoundaryBase e ∈ Icc (0:ℝ) 1 := by
  fin_cases e <;> norm_num [receiverBoundaryBase]

theorem receiverCut_tangential_bounds (hp : Positive alpha p) (he : p.epsilon ≤ 1/4) :
    0 ≤ p.epsilon*cutWeight alpha p.eta ∧
    p.epsilon*cutWeight alpha p.eta ≤ 2*p.epsilon ∧
    0 ≤ p.epsilon*cutWeight alpha p.eta/(1-p.epsilon) ∧
    p.epsilon*cutWeight alpha p.eta/(1-p.epsilon) ≤ 2*p.epsilon := by
  have hw := sourceCutWeight_mem hp
  have hd : 0 < 1-p.epsilon := by linarith [hp.epsilon_lt]
  have hn := mul_nonneg hp.epsilon_pos.le hw.1.le
  have hb : p.epsilon*cutWeight alpha p.eta ≤ p.epsilon := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw.2.le hp.epsilon_pos.le
  refine ⟨hn,by linarith [hp.epsilon_pos],div_nonneg hn hd.le,?_⟩
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_nonneg hp.epsilon_pos.le (show 0 ≤ 1-2*p.epsilon by linarith)]

theorem receiverBoundaryMaterialVertex_near (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (e : Fin 4) (a : Fin 2) :
    |(receiverBoundaryMaterialVertex alpha p e a) 0-receiverBoundaryBase e| ≤ 2*p.epsilon := by
  obtain ⟨hR,hRbound,hQ,hQbound⟩ := receiverCut_tangential_bounds hp he
  have hzero : |(0:ℝ)| ≤ 2*p.epsilon := by rw [abs_zero]; linarith [hp.epsilon_pos]
  have hF : |(1-p.epsilon*cutWeight alpha p.eta/(1-p.epsilon))-1| ≤ 2*p.epsilon := by
    rw [show (1-p.epsilon*cutWeight alpha p.eta/(1-p.epsilon))-1=
      -(p.epsilon*cutWeight alpha p.eta/(1-p.epsilon)) by ring,abs_neg,abs_of_nonneg hQ]
    exact hQbound
  have hB : |p.epsilon*cutWeight alpha p.eta| ≤ 2*p.epsilon := by
    rwa [abs_of_nonneg hR]
  fin_cases e <;> fin_cases a
  all_goals dsimp [receiverBoundaryMaterialVertex,receiverBoundaryOwner,
    receiverBoundaryOwnerCorner,retainedMaterialVertex,receiverBoundaryBase,
    sourceCutMinusMaterial,sourceCutPlusMaterial,stripReferenceVertices,stripPoint]
  all_goals first
    | simpa using hzero
    | exact hF
    | simpa using hB

theorem receiverBoundaryMaterialPoint_near (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |(receiverBoundaryMaterialPoint alpha p e t) 0-receiverBoundaryBase e| ≤ 2*p.epsilon := by
  have h0 := receiverBoundaryMaterialVertex_near hp he e 0
  have h1 := receiverBoundaryMaterialVertex_near hp he e 1
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  change |(1-t)*(receiverBoundaryMaterialVertex alpha p e 0) 0+
    t*(receiverBoundaryMaterialVertex alpha p e 1) 0-receiverBoundaryBase e| ≤ _
  rw [show (1-t)*(receiverBoundaryMaterialVertex alpha p e 0) 0+
    t*(receiverBoundaryMaterialVertex alpha p e 1) 0-receiverBoundaryBase e=
    (1-t)*((receiverBoundaryMaterialVertex alpha p e 0) 0-receiverBoundaryBase e)+
      t*((receiverBoundaryMaterialVertex alpha p e 1) 0-receiverBoundaryBase e) by ring]
  calc
    _ ≤ |(1-t)*((receiverBoundaryMaterialVertex alpha p e 0) 0-receiverBoundaryBase e)|+
      |t*((receiverBoundaryMaterialVertex alpha p e 1) 0-receiverBoundaryBase e)| := abs_add_le _ _
    _ = (1-t) * |(receiverBoundaryMaterialVertex alpha p e 0) 0-receiverBoundaryBase e|+
        t * |(receiverBoundaryMaterialVertex alpha p e 1) 0-receiverBoundaryBase e| := by
      rw [abs_mul,abs_mul,abs_of_nonneg ht',abs_of_nonneg ht.1]
    _ ≤ (1-t)*(2*p.epsilon)+t*(2*p.epsilon) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 ht') (mul_le_mul_of_nonneg_left h1 ht.1)
    _ = _ := by ring

theorem receiverBoundaryBase_value (hk : 0 < k) (x : PlanarState k alpha) (e : Fin 4) :
    lineValue (literalCollarTrace hk x (retainedCollarEdgeIndex (receiverBoundaryOwner e)))
      (receiverBoundaryBase e)=receiverTrialCommonValue x := by
  fin_cases e
  · rfl
  · rfl
  · exact (planarTraceOfState hk x).v_match
  · exact (planarTraceOfState hk x).v_match

/-- Exact physical boundary value as the full base polynomial plus
epsilon times the full material correction, at its actual material point. -/
theorem receiverBoundaryPolynomial_material (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) (t : ℝ) :
    lineValue (receiverBoundaryPolynomial hk strip hp x e) t=
      lineValue (literalCollarTrace hk x (retainedCollarEdgeIndex (receiverBoundaryOwner e)))
        ((receiverBoundaryMaterialPoint alpha p e t) 0)+
      p.epsilon*((literalCollarDeviationLinear hk strip alpha p
        (retainedCollarEdgeIndex (receiverBoundaryOwner e)) x).val
          (retainedCollarCellIndex (receiverBoundaryOwner e))).val
            (receiverBoundaryMaterialPoint alpha p e t) := by
  rw [receiverBoundaryPolynomial_value,← receiverBoundaryMaterialPoint_map hp e t]
  unfold receiverBoundaryAmbient retainedCollarPolynomial literalPhysicalCollarTrial finitePhysicalCollarTrial
  rw [physicalCollarTransport_at_map,literalCollarDeviationLinear_apply]
  rfl

/-- All four COMPLETE boundary polynomials have O(epsilon) deviation
from F(1), with one constant selected after u,eta and before zeta,epsilon. -/
theorem receiverBoundary_amplitude_bound (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ hp : Positive alpha p, p.epsilon ≤ 1/4 → ∀ x : PlanarState k alpha,
      ∀ e : Fin 4, ∀ t ∈ Icc (0:ℝ) 1,
        |lineValue (receiverBoundaryPolynomial hk strip hp x e) t-receiverTrialCommonValue x| ≤
          C*p.epsilon*Real.sqrt (stateSq x) := by
  have htraceExists (e : Fin 4) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ x : PlanarState k alpha, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        |lineValue (literalCollarTrace hk x e) t-lineValue (literalCollarTrace hk x e) s| ≤
          C*Real.sqrt (stateSq x) * |t-s| :=
    stateLine_unit_lipschitz (literalCollarTraceLinear hk alpha e)
  choose C hC htrace using htraceExists
  let B : ℝ := ∑ e : Fin 4, C e
  have hB (e : Fin 4) : C e ≤ B :=
    Finset.single_le_sum (fun a _ => (show (0:ℝ) ≤ 1 by norm_num).trans (hC a)) (Finset.mem_univ e)
  have hBpos : 1 ≤ B := (hC 0).trans (hB 0)
  obtain ⟨D,hD,hdev⟩ := literalCollarDeviation_uniform_bound hk strip alpha u eta
  refine ⟨2*B+D,by linarith,?_⟩
  intro p hpu hpeta hp he x e t ht
  let z := receiverBoundaryMaterialPoint alpha p e t
  let a := retainedCollarEdgeIndex (receiverBoundaryOwner e)
  let i := retainedCollarCellIndex (receiverBoundaryOwner e)
  have hz : z ∈ stripCell i := receiverBoundaryMaterialPoint_mem hp he e t ht
  have hbase := htrace a x (receiverBoundaryBase e) (receiverBoundaryBase_mem e)
    (z 0) (stripCell_horizontal_unit i z hz)
  rw [receiverBoundaryBase_value] at hbase
  have hdist : |z 0-receiverBoundaryBase e| ≤ 2*p.epsilon :=
    receiverBoundaryMaterialPoint_near hp he e t ht
  have hcoef : 0 ≤ C a*Real.sqrt (stateSq x) :=
    mul_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans (hC a)) (Real.sqrt_nonneg _)
  have hb : |lineValue (literalCollarTrace hk x a) (z 0)-receiverTrialCommonValue x| ≤
      (2*B)*p.epsilon*Real.sqrt (stateSq x) := by
    calc
      _ ≤ C a*Real.sqrt (stateSq x)*(2*p.epsilon) :=
        hbase.trans (mul_le_mul_of_nonneg_left hdist hcoef)
      _ ≤ B*Real.sqrt (stateSq x)*(2*p.epsilon) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hB a) (Real.sqrt_nonneg _))
          (by linarith [hp.epsilon_pos])
      _ = _ := by ring
  have hd := hdev p hpu hpeta x a i z hz
  rw [receiverBoundaryPolynomial_material]
  change |lineValue (literalCollarTrace hk x a) (z 0)+
    p.epsilon*((literalCollarDeviationLinear hk strip alpha p a x).val i).val z-
      receiverTrialCommonValue x| ≤ _
  rw [show lineValue (literalCollarTrace hk x a) (z 0)+
    p.epsilon*((literalCollarDeviationLinear hk strip alpha p a x).val i).val z-
      receiverTrialCommonValue x=
    (lineValue (literalCollarTrace hk x a) (z 0)-receiverTrialCommonValue x)+
      p.epsilon*((literalCollarDeviationLinear hk strip alpha p a x).val i).val z by ring]
  calc
    _ ≤ |lineValue (literalCollarTrace hk x a) (z 0)-receiverTrialCommonValue x|+
      |p.epsilon*((literalCollarDeviationLinear hk strip alpha p a x).val i).val z| := abs_add_le _ _
    _ ≤ (2*B)*p.epsilon*Real.sqrt (stateSq x)+p.epsilon*(D*Real.sqrt (stateSq x)) := by
      rw [abs_mul,abs_of_pos hp.epsilon_pos]
      exact add_le_add hb (mul_le_mul_of_nonneg_left hd hp.epsilon_pos.le)
    _ = _ := by ring

theorem receiverBoundaryFace_parameter (alpha : ℝ) (p : Parameters) (e : Fin 4)
    (z : E 2)
    (hz : z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))) :
    ∃ t : ℝ, t ∈ Icc (0:ℝ) 1 ∧ receiverSourceEdgePoint alpha p e t=z := by
  rw [receiverBoundaryFace_endpoints,convexHull_pair,segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,he⟩ := hz
  refine ⟨t,ht,?_⟩
  simpa only [receiverSourceEdgePoint,AffineMap.lineMap_apply_module] using he

/-- The actual datum is constant OFF the receiver exterior, so the
same uniform amplitude bound holds at every physical point. This is
strong enough for any fixed reference nodal library after pullback. -/
theorem receiverNodalData_amplitude_bound (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ hp : Positive alpha p, p.epsilon ≤ 1/4 → ∀ x : PlanarState k alpha,
      ∀ z : E 2,
        |receiverNodalData hk strip hp x z-receiverTrialCommonValue x| ≤
          C*p.epsilon*Real.sqrt (stateSq x) := by
  obtain ⟨C,hC,hbound⟩ := receiverBoundary_amplitude_bound hk strip alpha u eta
  refine ⟨C,hC,?_⟩
  intro p hpu hpeta hp he x z
  unfold receiverNodalData
  split_ifs with h
  · obtain ⟨t,ht,hz⟩ := receiverBoundaryFace_parameter alpha p h.choose z h.choose_spec
    simpa only [receiverBoundaryPolynomial_value,hz] using
      hbound p hpu hpeta hp he x h.choose t ht
  · simp only [sub_self,abs_zero]
    exact mul_nonneg
      (mul_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hC) hp.epsilon_pos.le)
      (Real.sqrt_nonneg _)

/-- A finite collection of arbitrary actual nodal samples has the
corresponding squared O(epsilon) bound. The index set and sample map may
be chosen on a fixed reference complex; no epsilon-dependent energy
constant is introduced here. -/
theorem receiverNodalData_sample_squares_bound (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ hp : Positive alpha p, p.epsilon ≤ 1/4 → ∀ x : PlanarState k alpha,
      ∀ (I : Type*) [Fintype I] (z : I → E 2),
        (∑ a : I, (receiverNodalData hk strip hp x (z a)-receiverTrialCommonValue x)^2) ≤
          (Fintype.card I:ℝ)*C^2*p.epsilon^2*stateSq x := by
  obtain ⟨C,hC,hbound⟩ := receiverNodalData_amplitude_bound hk strip alpha u eta
  refine ⟨C,hC,?_⟩
  intro p hpu hpeta hp he x I inst z
  have hsample (a : I) :
      (receiverNodalData hk strip hp x (z a)-receiverTrialCommonValue x)^2 ≤
        C^2*p.epsilon^2*stateSq x := by
    have h := hbound p hpu hpeta hp he x (z a)
    have hnon : 0 ≤ C*p.epsilon*Real.sqrt (stateSq x) :=
      (abs_nonneg _).trans h
    have hs := mul_le_mul h h (abs_nonneg _) hnon
    calc
      _ ≤ (C*p.epsilon*Real.sqrt (stateSq x))^2 := by
        simpa only [← sq,sq_abs] using hs
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt (stateSq_nonneg x)]
  calc
    _ ≤ ∑ _a : I, C^2*p.epsilon^2*stateSq x :=
      Finset.sum_le_sum (fun a _ => hsample a)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] <;> ring

end RitzPk.Completion.Planar
