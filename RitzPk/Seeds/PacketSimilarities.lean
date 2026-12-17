import RitzPk.Seeds.CompressionFibreDomains
import RitzPk.Seeds.PhysicalFrame

/-! Appendix C §1, HD.4: literal signed cyclic permutation, actual
Euclidean similarities, closed child clearance, and compression
conjugacy. Product coordinates only describe subsets and maps; the
rotation is norm-preserving for the Euclidean norm. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open scoped BigOperators Classical

/-- Output coordinate j reads input p at j=0, j-1 in the other
 tangential positions, and keeps the normal coordinate. -/
def cyclicIndex (p : ℕ) (j : Fin (p+2)) : Fin (p+2) :=
  if j.val=0 then ⟨p,by omega⟩ else if j.val=p+1 then j else ⟨j.val-1,by omega⟩

def cyclicIndexInv (p : ℕ) (j : Fin (p+2)) : Fin (p+2) :=
  if j.val=p then 0 else if h : j.val=p+1 then j else ⟨j.val+1,by omega⟩

theorem cyclicIndex_left (p : ℕ) (j : Fin (p+2)) :
    cyclicIndexInv p (cyclicIndex p j)=j := by
  apply Fin.ext
  unfold cyclicIndex cyclicIndexInv
  split_ifs <;> simp_all <;> omega

theorem cyclicIndex_right (p : ℕ) (j : Fin (p+2)) :
    cyclicIndex p (cyclicIndexInv p j)=j := by
  apply Fin.ext
  unfold cyclicIndex cyclicIndexInv
  split_ifs <;> simp_all <;> omega

def cyclicPerm (p : ℕ) : Equiv.Perm (Fin (p+2)) :=
  ⟨cyclicIndex p,cyclicIndexInv p,cyclicIndex_left p,cyclicIndex_right p⟩

def coordSign (p : ℕ) (j : Fin (p+2)) : ℝ := if j.val=1 ∧ 0<p then -1 else 1

theorem coordSign_sq (p : ℕ) (j : Fin (p+2)) : coordSign p j^2=1 := by
  unfold coordSign; split_ifs <;> norm_num

def rotateLinear (p : ℕ) : E (p+2) ≃ₗ[ℝ] E (p+2) where
  toFun x := WithLp.toLp 2 (fun j => coordSign p j*x (cyclicPerm p j))
  invFun x := WithLp.toLp 2 (fun j => coordSign p ((cyclicPerm p).symm j)*x ((cyclicPerm p).symm j))
  map_add' x y := by ext j; exact mul_add (coordSign p j) (x (cyclicPerm p j)) (y (cyclicPerm p j))
  map_smul' a x := by ext j; change coordSign p j*(a*x _)=a*(coordSign p j*x _); ring
  left_inv x := by
    ext j
    change coordSign p ((cyclicPerm p).symm j)*(coordSign p ((cyclicPerm p).symm j)*x (cyclicPerm p ((cyclicPerm p).symm j)))=x j
    rw [Equiv.apply_symm_apply,← mul_assoc,← pow_two,coordSign_sq,one_mul]
  right_inv x := by
    ext j
    change coordSign p j*(coordSign p ((cyclicPerm p).symm (cyclicPerm p j))*x ((cyclicPerm p).symm (cyclicPerm p j)))=x j
    rw [Equiv.symm_apply_apply,← mul_assoc,← pow_two,coordSign_sq,one_mul]

/-- The signed permutation preserves the exact squared Euclidean norm. -/
def rotate (p : ℕ) : E (p+2) ≃ₗᵢ[ℝ] E (p+2) where
  toLinearEquiv := rotateLinear p
  norm_map' x := by
    have h : ‖rotateLinear p x‖^2=‖x‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
      change (∑ j, (coordSign p j*x (cyclicPerm p j))^2)=∑ j,x j^2
      simp only [mul_pow,coordSign_sq,one_mul]
      exact Equiv.sum_comp (cyclicPerm p) (fun j => x j^2)
    nlinarith [norm_nonneg (rotateLinear p x),norm_nonneg x]

/-- Coordinate description of the genuine Euclidean space. Do not use
this equivalence to transport the norm to the ordinary Pi space. -/
def splitCoord (p : ℕ) (x : E (p+2)) : Ambient p :=
  (fun j=>x j.castSucc,x (Fin.last (p+1)))

def joinCoord (p : ℕ) (x : Ambient p) : E (p+2) :=
  WithLp.toLp 2 (Fin.snoc x.1 x.2)

@[simp] theorem split_join (p : ℕ) (x : Ambient p) : splitCoord p (joinCoord p x)=x := by
  rcases x with ⟨z,s⟩; ext j <;> simp [splitCoord,joinCoord]

@[simp] theorem join_split (p : ℕ) (x : E (p+2)) : joinCoord p (splitCoord p x)=x := by
  ext j
  refine Fin.lastCases ?_ (fun i=>?_) j <;> simp [joinCoord,splitCoord]

def coordHomeomorph (p : ℕ) : E (p+2) ≃ₜ Ambient p where
  toFun := splitCoord p
  invFun := joinCoord p
  left_inv := join_split p
  right_inv := split_join p
  continuous_toFun := by unfold splitCoord; fun_prop
  continuous_invFun := by
    unfold joinCoord
    let g : Ambient p → Fin (p+2) → ℝ := fun x => Fin.snoc x.1 x.2
    refine Continuous.comp (f := g) (g := WithLp.toLp 2) (by fun_prop) ?_
    unfold g
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ (fun i=>?_) j <;> simp only [Fin.snoc_last,Fin.snoc_castSucc] <;> fun_prop

@[simp] theorem rotate_first (p : ℕ) (x : E (p+2)) :
    (rotate p x) 0=x ⟨p,by omega⟩ := by
  change coordSign p 0*x (cyclicIndex p 0)=_
  simp [coordSign,cyclicIndex]

@[simp] theorem rotate_normal (p : ℕ) (x : E (p+2)) :
    (rotate p x) (Fin.last (p+1))=x (Fin.last (p+1)) := by
  change coordSign p (Fin.last (p+1))*x (cyclicIndex p (Fin.last (p+1)))=_
  simp [coordSign,cyclicIndex]

theorem rotate_tangential_succ (p : ℕ) (j : Fin p) (x : E (p+2)) :
    (rotate p x) (j.succ.castSucc)=coordSign p (j.succ.castSucc)*x j.castSucc.castSucc := by
  change coordSign p (j.succ.castSucc)*x (cyclicIndex p (j.succ.castSucc))=_
  have he : cyclicIndex p (j.succ.castSucc)=j.castSucc.castSucc := by
    apply Fin.ext; simp [cyclicIndex]; split_ifs <;> simp_all <;> omega
  rw [he]

/-- The translation is literal center row displacement. -/
def physicalChild {p M : ℕ} (hp : 0<p) (hlarge : 100*100^p<M)
    (i : Fin (childCount p M)) : ChildSimilarity (p+2) where
  ratio := scale M
  ratioPos := (scale_small_of_large hp hlarge).1
  ratioLtOne := (scale_small_of_large hp hlarge).2.1.trans (by norm_num)
  rotation := rotate p
  translation := joinCoord p ((fun j => if j=0 then center p M i else 0),0)

/-- The root is the exact notched open domain in Euclidean coordinates. -/
def physicalRoot (p M : ℕ) : Set (E (p+2)) := splitCoord p ⁻¹' rootOpen p M

theorem notchFootprint_closed (p : ℕ) : IsClosed (notchFootprint p) := by
  rw [notchFootprint, setOf_and, setOf_forall]
  change IsClosed ((⋂ j : Fin p, {z : Z p | |z j.castSucc|≤2}) ∩
      (fun z : Z p=>z (Fin.last p)) ⁻¹' Icc (2:ℝ) 4)
  exact (isClosed_iInter fun j=>isClosed_le (continuous_apply j.castSucc).abs continuous_const).inter
    (isClosed_Icc.preimage (continuous_apply _))

theorem rootOpen_isOpen (p M : ℕ) : IsOpen (rootOpen p M) := by
  have hroot : rootOpen p M = (((⋂ j : Fin (p+1), {x : Ambient p | |x.1 j|<parentWidth p M j}) ∩
      Prod.snd ⁻¹' Ioo (-2:ℝ) 2) \ ((notchFootprint p) ×ˢ Icc (0:ℝ) 1)) := by
    ext x
    simp only [rootOpen, mem_setOf_eq, mem_sdiff, mem_inter_iff, mem_iInter, mem_preimage,
      mem_prod, and_assoc]
  rw [hroot]
  exact ((isOpen_iInter_of_finite fun j=>isOpen_lt ((continuous_apply j).comp continuous_fst).abs continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd)).sdiff ((notchFootprint_closed p).prod isClosed_Icc)

theorem physicalRoot_isOpen (p M : ℕ) : IsOpen (physicalRoot p M) :=
  (rootOpen_isOpen p M).preimage (coordHomeomorph p).continuous_toFun

/-- A closed envelope of the exact root; the closure may touch its
notch but cannot leave this envelope. -/
def rootEnvelope (p M : ℕ) : Set (E (p+2)) :=
  {x | (∀ j : Fin (p+1), |x j.castSucc|≤parentWidth p M j) ∧ |x (Fin.last (p+1))|≤2}

theorem rootEnvelope_closed (p M : ℕ) : IsClosed (rootEnvelope p M) := by
  rw [rootEnvelope, setOf_and, setOf_forall]
  exact (isClosed_iInter fun j=>isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem closure_root_subset_envelope (p M : ℕ) : closure (physicalRoot p M)⊆rootEnvelope p M := by
  apply closure_minimal _ (rootEnvelope_closed p M)
  intro x hx
  exact ⟨fun j=>(hx.1 j).le,abs_le.mpr ⟨hx.2.1.1.le,hx.2.1.2.le⟩⟩

theorem physicalChild_tangent {p M : ℕ} (hp : 0<p) (hlarge : 100*100^p<M)
    (i : Fin (childCount p M)) (x : E (p+2)) (j : Fin (p+1)) :
    (splitCoord p ((physicalChild hp hlarge i).apply x)).1 j =
      (if j=0 then center p M i else 0) + scale M*(rotate p x) j.castSucc := by
  simp [physicalChild,ChildSimilarity.apply,splitCoord,joinCoord]

/-- Every point of the actual closed child is in the already constructed
projected box. This is an exact coordinate consequence of the signed
permutation, not an assumed relation between the two descriptions. -/
theorem child_projected {p M : ℕ} (hp : 0<p) (hlarge : 100*100^p<M)
    (i : Fin (childCount p M)) {x : E (p+2)} (hx : x∈rootEnvelope p M) :
    (splitCoord p ((physicalChild hp hlarge i).apply x)).1∈projectedBox p M i 0 := by
  have ht := (scale_small_of_large hp hlarge).1
  have hM : 0<M := by omega
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM
  intro j
  refine Fin.cases ?_ (fun a=>?_) j
  · change |center p M i+scale M*(rotate p x) 0-center p M i|≤4*scale M+0
    rw [rotate_first,add_sub_cancel_left,abs_mul,abs_of_pos ht,add_zero]
    have he := hx.1 (Fin.last p)
    rw [parentWidth,halfWidth_last] at he
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left he ht.le
  · have ha : (a.succ : Fin (p+1))≠0 := Fin.succ_ne_zero a
    rw [physicalChild_tangent]
    rw [add_sub_cancel_left,rotate_tangential_succ,abs_mul,abs_of_pos ht,abs_mul,projectedWidth,if_neg ha,add_zero]
    have hs : |coordSign p (a.succ.castSucc)|=1 := by unfold coordSign; split_ifs <;> norm_num
    rw [hs,one_mul,← halfWidth_succ p (M:ℝ) hMR a]
    exact mul_le_mul_of_nonneg_left (hx.1 a.castSucc) ht.le

theorem child_normal {p M : ℕ} (hp : 0<p) (hlarge : 100*100^p<M)
    (i : Fin (childCount p M)) (x : E (p+2)) :
    (splitCoord p ((physicalChild hp hlarge i).apply x)).2=scale M*(splitCoord p x).2 := by
  simp [physicalChild,ChildSimilarity.apply,splitCoord,joinCoord,rotate_normal]

/-- Strict clearance from every root side and the root notch. -/
theorem childInterior_physical {p M : ℕ} (hp : 0<p) (hlarge : 100*100^p<M)
    (i : Fin (childCount p M)) :
    (physicalChild hp hlarge i).apply '' closure (physicalRoot p M)⊆physicalRoot p M := by
  rintro _ ⟨x,hx,rfl⟩
  have hxE := closure_root_subset_envelope p M hx
  have ht := scale_small_of_large hp hlarge
  have hz := child_projected hp hlarge i hxE
  have he : (splitCoord p ((physicalChild hp hlarge i).apply x)).1∈projectedBox p M i (2*scale M) := by
    intro j; exact (hz j).trans (by linarith [ht.1])
  have hs : |(splitCoord p ((physicalChild hp hlarge i).apply x)).2|≤2*scale M := by
    rw [child_normal,abs_mul,abs_of_pos ht.1]
    simpa [splitCoord,mul_comm] using mul_le_mul_of_nonneg_left hxE.2 ht.1.le
  change _ ∧ _ ∧ _
  refine ⟨expanded_inside_parent hp hlarge i he,?_,?_⟩
  · have h := abs_le.mp hs; exact ⟨by linarith [ht.2.1,h.1],by linarith [ht.2.1,h.2]⟩
  · intro hnotch
    have hl := expanded_avoids_notch hp hlarge i he
    exact (by linarith [hnotch.1.2.1] : False)

theorem childDisjoint_physical {p M : ℕ} (hp : 0<p) (hlarge : 100*100^p<M) :
    Pairwise (fun i j : Fin (childCount p M) => Disjoint
      ((physicalChild hp hlarge i).apply '' closure (physicalRoot p M))
      ((physicalChild hp hlarge j).apply '' closure (physicalRoot p M))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro y ⟨x,hx,rfl⟩ ⟨w,hw,he⟩
  have hi := child_projected hp hlarge i (closure_root_subset_envelope p M hx)
  have hj := child_projected hp hlarge j (closure_root_subset_envelope p M hw)
  rw [he] at hj
  have ht := (scale_small_of_large hp hlarge).1
  have enlarge (l : Fin (childCount p M)) : projectedBox p M l 0⊆projectedBox p M l (2*scale M) := by
    intro z hz a; exact (hz a).trans (by linarith)
  exact Set.disjoint_left.mp (expanded_disjoint (show 0<M by omega) hij) (enlarge i hi) (enlarge j hj)

/-- On the portion of the closed root envelope with parent radius a₀,
the ambient compression and each literal child commute. The projected child thickness equals t*a₀,
while the parent radius need NOT be a₀ everywhere. Consequently the
conjugacy here is asserted on the actual root OUTER/NOTCH trace where
its radius is a₀, not on the entire root. -/
theorem child_compression_conjugacy {p M : ℕ} (hp : 0<p) (hlarge : 100*100^p<M)
    (i : Fin (childCount p M)) (a₀ r₀ h : ℝ) (ha : 0<a₀) (hr : 0<r₀)
    (hh : 0<h) (hh' : h≤1) (x : E (p+2)) (hx : x∈rootEnvelope p M)
    (hb : ambientRadius p M (parentWidth p M) a₀ r₀ (splitCoord p x).1=a₀) :
    let C := ambientCompression hp hlarge a₀ r₀ h ha hr hh hh'
    C (splitCoord p ((physicalChild hp hlarge i).apply x)) =
      splitCoord p ((physicalChild hp hlarge i).apply (joinCoord p (C (splitCoord p x)))) := by
  dsimp only
  have hc := child_projected hp hlarge i hx
  have hrad := ambientRadius_on_child hp hlarge a₀ r₀ i hc
  apply Prod.ext
  · let y := joinCoord p (ambientCompression hp hlarge a₀ r₀ h ha hr hh hh' (splitCoord p x))
    have ht (j : Fin (p+1)) : x j.castSucc = y j.castSucc := by
      change (splitCoord p x).1 j = (splitCoord p y).1 j
      unfold y
      rw [split_join]
      rfl
    funext j
    change (splitCoord p ((physicalChild hp hlarge i).apply x)).1 j =
      (splitCoord p ((physicalChild hp hlarge i).apply y)).1 j
    rw [physicalChild_tangent,physicalChild_tangent]
    congr 2
    refine Fin.cases ?_ (fun a=>?_) j
    · change (rotate p x) 0 = (rotate p y) 0
      rw [rotate_first,rotate_first]
      exact ht (Fin.last p)
    · rw [rotate_tangential_succ,rotate_tangential_succ,ht a.castSucc]
  · rw [child_normal]
    change ScaleCompression.phi (ambientRadius p M (parentWidth p M) a₀ r₀
      (splitCoord p ((physicalChild hp hlarge i).apply x)).1) h _ = _
    rw [hrad,child_normal,split_join]
    change ScaleCompression.phi (scale M*a₀) h (scale M*(splitCoord p x).2) =
      scale M*ScaleCompression.phi (ambientRadius p M (parentWidth p M) a₀ r₀ (splitCoord p x).1) h (splitCoord p x).2
    rw [hb]
    exact ScaleCompression.phi_scale (scale_small_of_large hp hlarge).1 a₀ h (splitCoord p x).2

end RitzPk.PacketPacking
