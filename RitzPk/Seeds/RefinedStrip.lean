import RitzPk.Seeds.PlanarStorage

/-! P31 §6.1: permitted midpoint refinement of the short sides of the
physical strip. No new breakpoints on its original diagonal. The four
subcells are actual Euclidean triangles (fibre intervals); missing
short-side cuts are handled by repeating the corresponding polynomial.
The argument uses every full matched polynomial probe. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial
open scoped BigOperators ContDiff

/-- Five actual affine levels. The original diagonal is level 2. -/
def levelBase : Fin 5 → ℝ := ![0,1/2,1,1,1]
def levelSlope : Fin 5 → ℝ := ![0,-1/2,-1,-1/2,0]
def level (j : Fin 5) (t : ℝ) : ℝ := levelBase j+levelSlope j*t

theorem level_continuous (j : Fin 5) : Continuous (level j) := by
  unfold level; fun_prop

private theorem layer0 (t : ℝ) : level 0 t = 0 := by
  change 0 + 0 * t = 0
  ring
private theorem layer1 (t : ℝ) : level 1 t = (1 - t) / 2 := by
  change 1/2 + (-1/2) * t = _
  ring
private theorem layer2 (t : ℝ) : level 2 t = 1 - t := by
  change 1 + (-1) * t = _
  ring
private theorem layer3 (t : ℝ) : level 3 t = 1 - t / 2 := by
  change 1 + (-1/2) * t = _
  ring
private theorem layer4 (t : ℝ) : level 4 t = 1 := by
  change 1 + 0 * t = _
  ring

private theorem layer2mk (t : ℝ) : level ⟨2, by decide⟩ t = 1-t := layer2 t
private theorem layer3mk (t : ℝ) : level ⟨3, by decide⟩ t = 1-t/2 := layer3 t
private theorem layer4mk (t : ℝ) : level ⟨4, by decide⟩ t = 1 := layer4 t

theorem level_order (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (j : Fin 4) :
    0≤level j.castSucc t ∧ level j.castSucc t≤level j.succ t ∧ level j.succ t≤1 := by
  fin_cases j <;> norm_num [layer0,layer1,layer2,layer3,layer4,layer2mk,layer3mk,layer4mk] <;> repeat' first | constructor | linarith [ht.1,ht.2]

/-- The four closed physical subcells. -/
def shortCell (j : Fin 4) : Set Plane :=
  physicalRegion (level j.castSucc) (level j.succ)

theorem shortCell_compact (j : Fin 4) : IsCompact (shortCell j) :=
  physicalRegion_compact (level_continuous _) (level_continuous _)
    (fun t ht=>(level_order t ht j).1) (fun t ht=>(level_order t ht j).2.2)

theorem shortCell_mem (j : Fin 4) (x : Plane) : x∈shortCell j ↔
    x 0∈Icc (0:ℝ) 1 ∧ x 1∈Icc (level j.castSucc (x 0)) (level j.succ (x 0)) := by
  constructor
  · rintro ⟨⟨t,r⟩,hz,rfl⟩
    simpa [region] using hz
  · intro hx
    refine ⟨(x 0,x 1),hx,?_⟩
    rw [toProd_symm_apply,point_coordinates]

def shortCellOpen (j : Fin 4) : Set Plane :=
  {x | x 0∈Ioo (0:ℝ) 1 ∧ x 1∈Ioo (level j.castSucc (x 0)) (level j.succ (x 0))}

theorem shortCellOpen_isOpen (j : Fin 4) : IsOpen (shortCellOpen j) := by
  have hc₀:Continuous (fun x:Plane=>x 0):=by fun_prop
  have hc₁:Continuous (fun x:Plane=>x 1):=by fun_prop
  exact (isOpen_Ioo.preimage hc₀).inter ((isOpen_lt ((level_continuous _).comp hc₀) hc₁).inter
    (isOpen_lt hc₁ ((level_continuous _).comp hc₀)))

theorem shortCellOpen_subset (j : Fin 4) : shortCellOpen j⊆shortCell j := by
  intro x hx; exact (shortCell_mem j x).mpr ⟨⟨hx.1.1.le,hx.1.2.le⟩,⟨hx.2.1.le,hx.2.2.le⟩⟩

theorem shortCellOpen_nonempty (j : Fin 4) : (shortCellOpen j).Nonempty := by
  refine ⟨point (1/2) ((level j.castSucc (1/2)+level j.succ (1/2))/2),?_⟩
  fin_cases j <;> norm_num [shortCellOpen,layer0,layer1,layer2,layer3,layer4,layer2mk,layer3mk,layer4mk]

theorem shortCell_interior_nonempty (j : Fin 4) : (interior (shortCell j)).Nonempty :=
  (shortCellOpen_nonempty j).mono (interior_maximal (shortCellOpen_subset j) (shortCellOpen_isOpen j))

structure RefinedField (k : ℕ) where
  cell : Fin 4 → totalDegreeSpace 2 k
  bottom : ∀ t∈Icc (0:ℝ) 1, (cell 0).val (point t 0)=0
  joint : ∀ j : Fin 3, ∀ t∈Icc (0:ℝ) 1,
    (cell j.castSucc).val (point t (level j.succ.castSucc t)) =
      (cell j.succ).val (point t (level j.succ.castSucc t))

/-- Keep each old polynomial on both short-side subcells. The resulting
field covers either individual refinement and also the simultaneous one. -/
def Field.shortRefine {k : ℕ} (V : Field k) : RefinedField k where
  cell j := if j.val<2 then V.lower else V.upper
  bottom := by simpa using V.bottom
  joint := by intro j t ht; fin_cases j <;> simp [layer2,V.diagonal t ht]

def RefinedField.top {k : ℕ} (V : RefinedField k) : Polynomial ℝ :=
  readLine (V.cell 3) (point 0 1) (point 1 0)
def RefinedField.diag {k : ℕ} (V : RefinedField k) : Polynomial ℝ :=
  readLine (V.cell 1) (point 0 1) (point 1 (-1))

theorem RefinedField.top_eval {k : ℕ} (V : RefinedField k) (t : ℝ) :
    V.top.eval t=(V.cell 3).val (point t 1) := by
  rw [RefinedField.top,readLine_eval]; apply congrArg (V.cell 3).val; ext i; fin_cases i <;> simp [point]

theorem RefinedField.diag_eval {k : ℕ} (V : RefinedField k) (t : ℝ) :
    V.diag.eval t=(V.cell 1).val (point t (1-t)) := by
  rw [RefinedField.diag,readLine_eval]; apply congrArg (V.cell 1).val; ext i; fin_cases i <;> simp [point] <;> ring

theorem RefinedField.top_degree {k : ℕ} (V : RefinedField k) : V.top.natDegree≤k := readLine_degree _ _ _
theorem RefinedField.diag_degree {k : ℕ} (V : RefinedField k) : V.diag.natDegree≤k := readLine_degree _ _ _

theorem RefinedField.diag_endpoints {k : ℕ} (V : RefinedField k) :
    V.diag.eval 0=V.top.eval 0 ∧ V.diag.eval 1=0 := by
  have h₀:=V.joint 0 1 (by norm_num)
  have h₁:=V.joint 1 0 (by norm_num)
  have h₂:=V.joint 2 0 (by norm_num)
  change (V.cell 0).val (point 1 (level 1 1)) = (V.cell 1).val (point 1 (level 1 1)) at h₀
  change (V.cell 1).val (point 0 (level 2 0)) = (V.cell 2).val (point 0 (level 2 0)) at h₁
  change (V.cell 2).val (point 0 (level 3 0)) = (V.cell 3).val (point 0 (level 3 0)) at h₂
  norm_num [layer1,layer2,layer3] at h₀ h₁ h₂
  constructor
  · rw [V.diag_eval,V.top_eval]; simpa using h₁.trans h₂
  · rw [V.diag_eval]; simpa using h₀.symm.trans (V.bottom 1 (by norm_num))

@[simp] theorem Field.shortRefine_top {k : ℕ} (V : Field k) : V.shortRefine.top=V.top := by
  simp [RefinedField.top,Field.top,Field.shortRefine]

/-- Actual fibre pairing for a calibrated polynomial with constant
normal derivative on a subcell. The second field is arbitrary P_k. -/
theorem layer_pair {k : ℕ} (j : Fin 4) (P V : totalDegreeSpace 2 k) (a : Polynomial ℝ)
    (ha : ∀ t r, normalDerivative P.val (point t r)=a.eval t) :
    (∫ x in shortCell j, normalDerivative P.val x*normalDerivative V.val x)=
      ∫ t in Icc (0:ℝ) 1, a.eval t*(V.val (point t (level j.succ t))-
        V.val (point t (level j.castSucc t))) := by
  rw [shortCell,region_integral (f := fun x => normalDerivative P.val x*normalDerivative V.val x)
    (level_continuous _) (level_continuous _)
    (fun t ht=>(level_order t ht j).1) (fun t ht=>(level_order t ht j).2.2)
    ((normal_continuous (totalDegree_contDiff P.property)).mul
      (normal_continuous (totalDegree_contDiff V.property)))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp_rw [ha]
  rw [integral_const_mul,normal_fibre_integral (totalDegree_contDiff V.property) t _ _ (level_order t ht j).2.1]

def refinedPair {k : ℕ} (U V : RefinedField k) : ℝ :=
  ∑ j : Fin 4, ∫ x in shortCell j,normalDerivative (U.cell j).val x*normalDerivative (V.cell j).val x

theorem refinedPair_nonneg {k : ℕ} (V : RefinedField k) : 0≤refinedPair V V := by
  apply Finset.sum_nonneg; intro j _; exact integral_nonneg (fun _=>mul_self_nonneg _)

theorem refinedPair_symm {k : ℕ} (U V : RefinedField k) : refinedPair U V=refinedPair V U := by
  unfold refinedPair; simp only [mul_comm]

/-- The exact four-cell pairing telescopes across both permitted cuts.
Only the original diagonal and top trace remain in the expression. -/
theorem calibrated_refinedPair {k : ℕ} (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k)
    (V : RefinedField k) : refinedPair (calibratedField k hk q hq).shortRefine V=exactPair k q V.top := by
  let U:=(calibratedField k hk q hq).shortRefine
  let p:=lowPart k q
  let w:=p+C (topScale k q)*derivative (legendre k)
  let f (j : Fin 4) (t : ℝ) := (if j.val<2 then p.eval t else w.eval t)*
    ((V.cell j).val (point t (level j.succ t))-(V.cell j).val (point t (level j.castSucc t)))
  have hpair (j : Fin 4) :
      (∫ x in shortCell j,normalDerivative (U.cell j).val x*normalDerivative (V.cell j).val x)=
        ∫ t in Icc (0:ℝ) 1,f j t := by
    by_cases hj:j.val<2
    · simpa only [f,if_pos hj] using layer_pair j (U.cell j) (V.cell j) p (by
        intro t r
        simpa only [U,Field.shortRefine,if_pos hj,calibratedField,p] using normal_liftLower k hk q hq t r)
    · simpa only [f,if_neg hj] using layer_pair j (U.cell j) (V.cell j) w (by
        intro t r
        simpa only [U,Field.shortRefine,if_neg hj,calibratedField,p,w,eval_add,eval_mul,eval_C] using normal_liftUpper k hk q hq t r)
  have hi (j : Fin 4) : IntegrableOn (f j) (Icc (0:ℝ) 1) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    unfold f
    split_ifs <;> apply Continuous.mul <;> try exact Polynomial.continuous _
    all_goals
      apply Continuous.sub
      · exact (totalDegree_contDiff (V.cell j).property).continuous.comp
          (point_continuous.comp (continuous_id.prodMk (level_continuous j.succ)))
      · exact (totalDegree_contDiff (V.cell j).property).continuous.comp
          (point_continuous.comp (continuous_id.prodMk (level_continuous j.castSucc)))
  have hf (t : ℝ) (ht:t∈Icc (0:ℝ) 1) :
      (∑ j:Fin 4,f j t)=p.eval t*V.diag.eval t+w.eval t*(V.top.eval t-V.diag.eval t) := by
    have h₀:=V.joint 0 t ht
    have h₁:=V.joint 1 t ht
    have h₂:=V.joint 2 t ht
    simp [layer0,layer1,layer2,layer3,layer4,layer2mk,layer3mk,layer4mk] at h₀ h₁ h₂
    simp [Fin.sum_univ_succ,f,layer0,layer1,layer2,layer3,layer4,layer2mk,layer3mk,layer4mk,V.bottom t ht,V.top_eval,V.diag_eval] at ⊢
    rw [h₀,h₁,h₂]
    ring
  change refinedPair U V=_
  rw [refinedPair]
  simp_rw [hpair]
  rw [← integral_finset_sum _ (fun j _=>hi j)]
  have he : (∫ t in Icc (0:ℝ) 1,∑ j:Fin 4,f j t)=
      moment (p*V.diag+w*(V.top-V.diag)) := by
    rw [moment_eq_setIntegral]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht; simpa only [eval_add,eval_mul,eval_sub] using hf t ht
  rw [he,moment_add]
  change moment (lowPart k q*V.diag)+moment ((lowPart k q+C (topScale k q)*derivative (legendre k))*(V.top-V.diag))=_
  rw [add_mul,moment_add,mul_assoc,moment_scale,mul_sub,moment_sub,
    endpointDerivative_pair k hk V.top V.diag V.top_degree V.diag_degree V.diag_endpoints.1 V.diag_endpoints.2]
  linarith only [calibrated_pair_eq_exact k hk q V.top V.top_degree]

/-- Difference of arbitrary full fields preserves the entire matched
trace condition. -/
def RefinedField.sub {k : ℕ} (U V : RefinedField k) : RefinedField k where
  cell j := U.cell j-V.cell j
  bottom := by intro t ht; change (U.cell 0).val _-(V.cell 0).val _=0; rw [U.bottom t ht,V.bottom t ht,sub_self]
  joint := by
    intro j t ht
    change (U.cell j.castSucc).val _-(V.cell j.castSucc).val _=(U.cell j.succ).val _-(V.cell j.succ).val _
    rw [U.joint j t ht,V.joint j t ht]

theorem refinedPair_sub_left {k : ℕ} (U V Z : RefinedField k) :
    refinedPair (U.sub V) Z=refinedPair U Z-refinedPair V Z := by
  have hi (A B : RefinedField k) (j : Fin 4) : IntegrableOn
      (fun x=>normalDerivative (A.cell j).val x*normalDerivative (B.cell j).val x) (shortCell j) :=
    ((normal_continuous (totalDegree_contDiff (A.cell j).property)).mul
      (normal_continuous (totalDegree_contDiff (B.cell j).property))).continuousOn.integrableOn_compact (shortCell_compact j)
  unfold refinedPair
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  change (∫ x in shortCell j,normalDerivative (U.cell j-V.cell j).val x*normalDerivative (Z.cell j).val x)=_
  simp only [normal_sub,Pi.sub_apply,sub_mul]
  exact integral_sub (hi U Z j) (hi V Z j)

/-- Exact minimum in the refined space, including the added modes. -/
theorem calibrated_refined_minimum {k : ℕ} (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k)
    (V : RefinedField k) (ht:V.top=q) : exactPair k q q≤refinedPair V V := by
  let U:=(calibratedField k hk q hq).shortRefine
  have hUU:refinedPair U U=exactPair k q q:=by
    rw [show U=(calibratedField k hk q hq).shortRefine from rfl,calibrated_refinedPair hk q hq,
      Field.shortRefine_top,calibrated_top]
  have hUV:refinedPair U V=exactPair k q q:=by
    rw [show U=(calibratedField k hk q hq).shortRefine from rfl,calibrated_refinedPair hk q hq,ht]
  have h:=refinedPair_nonneg (V.sub U)
  rw [refinedPair_sub_left,refinedPair_symm V (V.sub U),refinedPair_symm U (V.sub U),
    refinedPair_sub_left,refinedPair_sub_left,refinedPair_symm V U,hUV,hUU] at h
  linarith

/-- Vanishing full normal energy implies each actual directional
derivative is zero, then bottom and all complete joints kill the fields. -/
theorem refinedPair_zero_fields {k : ℕ} (V : RefinedField k) (he:refinedPair V V=0) :
    ∀ j, (V.cell j).val=0 := by
  let a (j:Fin 4):=∫ x in shortCell j,normalDerivative (V.cell j).val x*normalDerivative (V.cell j).val x
  have hn (j:Fin 4):0≤a j:=integral_nonneg (fun _=>mul_self_nonneg _)
  have hz (j:Fin 4):a j=0:=by
    have hs:a j≤∑ l:Fin 4,a l:=Finset.single_le_sum (fun l _=>hn l) (Finset.mem_univ j)
    change (∑ j:Fin 4,a j)=0 at he
    linarith [hn j]
  have hd (j:Fin 4):normalDerivative (V.cell j).val=0:=
    directional_zero_of_cellEnergy_zero (V.cell j).property vertical (shortCell_compact j) (shortCell_interior_nonempty j) (hz j)
  have step (j:Fin 4) (hbase:∀ t∈Icc (0:ℝ) 1,(V.cell j).val (point t (level j.castSucc t))=0) :
      (V.cell j).val=0:=by
    apply totalDegree_eq_zero_of_eqOn_open (V.cell j).property (shortCellOpen_isOpen j) (shortCellOpen_nonempty j)
    intro x hx
    have ht:x 0∈Icc (0:ℝ) 1:=⟨hx.1.1.le,hx.1.2.le⟩
    have hi:=normal_fibre_integral (totalDegree_contDiff (V.cell j).property) (x 0) _ (x 1) hx.2.1.le
    rw [hd j,hbase _ ht,point_coordinates] at hi
    simpa using hi.symm
  have h₀:(V.cell 0).val=0:=step 0 (by simpa [layer0,layer1,layer2,layer3,layer4,layer2mk,layer3mk,layer4mk] using V.bottom)
  have nextLayer (i : Fin 3) (h : (V.cell i.castSucc).val = 0) : (V.cell i.succ).val = 0 :=
    step i.succ (by intro t ht; rw [← V.joint i t ht,h]; rfl)
  have h₁:(V.cell 1).val=0:=nextLayer 0 h₀
  have h₂:(V.cell 2).val=0:=nextLayer 1 h₁
  have h₃:(V.cell 3).val=0:=nextLayer 2 h₂
  intro j; fin_cases j <;> assumption

/-- Full physical optimizer uniqueness, not merely equality of the
condensed response. No change of the original diagonal is admitted. -/
theorem calibrated_refined_unique {k : ℕ} (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k)
    (V : RefinedField k) (ht:V.top=q) (he:refinedPair V V=exactPair k q q) :
    ∀ j, V.cell j=((calibratedField k hk q hq).shortRefine).cell j := by
  let U:=(calibratedField k hk q hq).shortRefine
  have hUU:refinedPair U U=exactPair k q q:=by
    rw [show U=(calibratedField k hk q hq).shortRefine from rfl,calibrated_refinedPair hk q hq,
      Field.shortRefine_top,calibrated_top]
  have hUV:refinedPair U V=exactPair k q q:=by
    rw [show U=(calibratedField k hk q hq).shortRefine from rfl,calibrated_refinedPair hk q hq,ht]
  have hz:refinedPair (V.sub U) (V.sub U)=0:=by
    rw [refinedPair_sub_left,refinedPair_symm V (V.sub U),refinedPair_symm U (V.sub U),
      refinedPair_sub_left,refinedPair_sub_left,refinedPair_symm V U,hUV,hUU,he]
    ring
  intro j; apply Subtype.ext
  exact sub_eq_zero.mp (refinedPair_zero_fields (V.sub U) hz j)

end RitzPk.Strip
