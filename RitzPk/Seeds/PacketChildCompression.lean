import RitzPk.Seeds.PacketSimilarities

/-! HD.4–5: exact child fibre conjugacy and root-frontier compatibility.
The parent radius is not constant in the root interior. The constant
radius conjugacy on a child is used for child invariance; equality with
the variable parent compression is proved separately on its frontier. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open scoped BigOperators

/-- Tangential coordinate formula for the literal physical child map. -/
def childTangential (p M : ℕ) (i : Fin (childCount p M)) (z : Z p) : Z p :=
  Fin.cases (center p M i+scale M*z (Fin.last p))
    (fun j=>scale M*(coordSign p j.succ.castSucc*z j.castSucc))

theorem child_tangent {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (i:Fin (childCount p M)) (x:E (p+2)) :
    (splitCoord p ((physicalChild hp hlarge i).apply x)).1=childTangential p M i (splitCoord p x).1 := by
  funext j
  refine Fin.cases ?_ (fun a=>?_) j
  · change center p M i+scale M*(rotate p x) 0=_
    rw [rotate_first] <;> rfl
  · have hj:a.succ≠(0:Fin (p+1)):=Fin.succ_ne_zero a
    rw [physicalChild_tangent]
    rw [if_neg hj,zero_add,rotate_tangential_succ] <;> rfl

def constantCompression (p:ℕ) (a₀ h:ℝ) (ha:0≤a₀) (hh:0<h) (hh':h≤1) : Ambient p≃ₜ Ambient p :=
  ScaleCompression.fibreHomeomorph (fun _=>a₀) (fun _=>ha) continuous_const h hh hh'

theorem constantCompression_root_mem_iff (p M:ℕ) (a₀ h:ℝ) (ha:0≤a₀) (ha':2*a₀≤1)
    (hh:0<h) (hh':h≤1) (x:Ambient p) :
    constantCompression p a₀ h ha hh hh' x∈rootOpen p M↔x∈rootOpen p M := by
  change ((∀ j,|x.1 j|<parentWidth p M j) ∧
    ScaleCompression.phi a₀ h x.2∈Ioo (-2:ℝ) 2 ∧
    ¬(x.1∈notchFootprint p ∧ ScaleCompression.phi a₀ h x.2∈Icc (0:ℝ) 1)) ↔ _
  unfold rootOpen
  apply and_congr_right'
  simpa using phi_notched_fibre (t:=1) (s:=x.2) (by norm_num) ha ha' hh hh' (x.1∈notchFootprint p)

/-- On each whole closed child envelope the actual ambient map is
conjugate to the constant-radius map on the parent coordinates. -/
theorem child_conjugacy_constant {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (i:Fin (childCount p M)) (a₀ r₀ h:ℝ) (ha:0<a₀) (hr:0<r₀) (hh:0<h) (hh':h≤1)
    (x:E (p+2)) (hx:x∈rootEnvelope p M) :
    let C:=ambientCompression hp hlarge a₀ r₀ h ha hr hh hh'
    let K:=constantCompression p a₀ h ha.le hh hh'
    C (splitCoord p ((physicalChild hp hlarge i).apply x))=
      splitCoord p ((physicalChild hp hlarge i).apply (joinCoord p (K (splitCoord p x)))) := by
  dsimp only
  have hrad:=ambientRadius_on_child hp hlarge a₀ r₀ i (child_projected hp hlarge i hx)
  apply Prod.ext
  · change (splitCoord p ((physicalChild hp hlarge i).apply x)).1=
      (splitCoord p ((physicalChild hp hlarge i).apply (joinCoord p
        (constantCompression p a₀ h ha.le hh hh' (splitCoord p x))))).1
    rw [child_tangent,child_tangent,split_join] <;> rfl
  · change ScaleCompression.phi (ambientRadius p M (parentWidth p M) a₀ r₀
      (splitCoord p ((physicalChild hp hlarge i).apply x)).1) h
      (splitCoord p ((physicalChild hp hlarge i).apply x)).2=_
    rw [hrad,child_normal,child_normal,split_join]
    exact ScaleCompression.phi_scale (scale_small_of_large hp hlarge).1 a₀ h (splitCoord p x).2

/-- The actual notched open child, expressed in product coordinates. -/
def childOpenProduct {p M:ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (i:Fin (childCount p M)) : Set (Ambient p) :=
  splitCoord p '' ((physicalChild hp hlarge i).apply '' physicalRoot p M)

/-- The variable ambient compression maps each actual open child onto
itself, not merely its bounding box or its closed carrier. -/
theorem childOpenProduct_image {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (i:Fin (childCount p M)) (a₀ r₀ h:ℝ) (ha:0<a₀) (ha':a₀<1/2) (hr:0<r₀)
    (hh:0<h) (hh':h≤1) :
    ambientCompression hp hlarge a₀ r₀ h ha hr hh hh' '' childOpenProduct hp hlarge i=
      childOpenProduct hp hlarge i := by
  let C:=ambientCompression hp hlarge a₀ r₀ h ha hr hh hh'
  let K:=constantCompression p a₀ h ha.le hh hh'
  let F:=physicalChild hp hlarge i
  have hK(y:Ambient p):K y∈rootOpen p M↔y∈rootOpen p M:=
    constantCompression_root_mem_iff p M a₀ h ha.le (by linarith) hh hh' y
  have hconj(x:E (p+2)) (hx:x∈physicalRoot p M):
      C (splitCoord p (F.apply x))=splitCoord p (F.apply (joinCoord p (K (splitCoord p x)))) :=
    child_conjugacy_constant hp hlarge i a₀ r₀ h ha hr hh hh' x
      (closure_root_subset_envelope p M (subset_closure hx))
  change C '' (splitCoord p '' (F.apply '' physicalRoot p M))=splitCoord p '' (F.apply '' physicalRoot p M)
  apply Subset.antisymm
  · rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    rw [hconj x hx]
    refine ⟨_,⟨joinCoord p (K (splitCoord p x)),?_,rfl⟩,rfl⟩
    change splitCoord p (joinCoord p (K (splitCoord p x)))∈rootOpen p M
    rw [split_join]
    exact (hK _).mpr hx
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    let x':=joinCoord p (K.symm (splitCoord p x))
    have hx':x'∈physicalRoot p M:=by
      change splitCoord p (joinCoord p (K.symm (splitCoord p x)))∈rootOpen p M
      rw [split_join,← hK,K.apply_symm_apply]; exact hx
    refine ⟨splitCoord p (F.apply x'),⟨_,⟨x',hx',rfl⟩,rfl⟩,?_⟩
    rw [hconj x' hx']
    simp [x',split_join,join_split]

/-- On the actual parent frontier the ambient variable-radius map
coincides with the constant-radius map. Points outside the central
slab are fixed by both; the remaining frontier points are on a side
or in the notch footprint. No assumption that the whole parent
interior has constant radius is made. -/
theorem compression_eq_constant_on_frontier {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (a₀ r₀ h:ℝ) (ha:0<a₀) (ha':a₀<1/2) (hr:0<r₀) (hh:0<h) (hh':h≤1)
    (x:E (p+2)) (hx:x∈frontier (physicalRoot p M)) :
    ambientCompression hp hlarge a₀ r₀ h ha hr hh hh' (splitCoord p x)=
      constantCompression p a₀ h ha.le hh hh' (splitCoord p x) := by
  have hE:=closure_root_subset_envelope p M (frontier_subset_closure hx)
  have hout:x∉physicalRoot p M:=by
    have he:=hx
    rw [frontier,(physicalRoot_isOpen p M).interior_eq] at he
    exact he.2
  let z:Z p:=(splitCoord p x).1
  let s:ℝ:=(splitCoord p x).2
  have hz:z∈rootBox p (parentWidth p M) 0:=by intro j; simpa [z,splitCoord] using hE.1 j
  have hb:=ambientRadius_bounds hp hlarge ha hr z
  refine Prod.ext rfl ?_
  change ScaleCompression.phi (ambientRadius p M (parentWidth p M) a₀ r₀ z) h s=
    ScaleCompression.phi a₀ h s
  by_cases hs:2*a₀≤|s|
  · rw [ScaleCompression.phi_fixed hb.1 (by linarith [hb.2]),ScaleCompression.phi_fixed ha.le hs]
  · have hs':s∈Ioo (-2:ℝ) 2:=by
      have h:=abs_lt.mp (lt_of_not_ge hs)
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    have hside:(∃ j,|z j|=parentWidth p M j) ∨ 2≤z (Fin.last p):=by
      by_contra! hside
      apply hout
      change (∀ j, |z j|<parentWidth p M j) ∧ s∈Ioo (-2:ℝ) 2 ∧ ¬(z∈notchFootprint p ∧ s∈Icc (0:ℝ) 1)
      refine ⟨fun j=>lt_of_le_of_ne (by simpa using hz j) (hside.1 j),hs',?_⟩
      intro hn; exact (not_le_of_gt hside.2) hn.1.2.1
    rw [ambientRadius_root_undented hp hlarge a₀ r₀ hz hside]

/-- Whole-frontier conjugacy, the exact condition needed by a future
similarity-matching boundary triangulation. -/
theorem child_conjugacy_on_frontier {p M:ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (i:Fin (childCount p M)) (a₀ r₀ h:ℝ) (ha:0<a₀) (ha':a₀<1/2) (hr:0<r₀)
    (hh:0<h) (hh':h≤1) (x:E (p+2)) (hx:x∈frontier (physicalRoot p M)) :
    let C:=ambientCompression hp hlarge a₀ r₀ h ha hr hh hh'
    C (splitCoord p ((physicalChild hp hlarge i).apply x))=
      splitCoord p ((physicalChild hp hlarge i).apply (joinCoord p (C (splitCoord p x)))) := by
  dsimp only
  rw [compression_eq_constant_on_frontier hp hlarge a₀ r₀ h ha ha' hr hh hh' x hx]
  exact child_conjugacy_constant hp hlarge i a₀ r₀ h ha hr hh hh' x
    (closure_root_subset_envelope p M (frontier_subset_closure hx))

/-- The literal count and child ratio give total energy weight 3. -/
theorem packet_total_energyWeight {p M:ℕ} (hp:0<p) (hlarge:100*100^p<M) :
    (∑ i:Fin (childCount p M),(physicalChild hp hlarge i).ratio^p)=3 := by
  have hM:0<M:=by omega
  have hR:(M:ℝ)≠0:=by exact_mod_cast hM.ne'
  change (∑ _ : Fin (childCount p M), (scale M)^p) = 3
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  simp only [childCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,scale,inv_pow]
  field_simp [hR] <;> ring

/-- The derivative budget follows before h is chosen, independently
of any spectral expansion. -/
theorem packet_derivativeGate {p M:ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (β:Fin (childCount p M)→ℝ) (hb:∀ i,|β i|≤1) :
    (∑ i:Fin (childCount p M),(physicalChild hp hlarge i).ratio^p*|β i| *
      (physicalChild hp hlarge i).ratio)≤1 := by
  have ht:=scale_small_of_large hp hlarge
  calc
    _ ≤ ∑ i:Fin (childCount p M),(physicalChild hp hlarge i).ratio^p*scale M := by
      apply Finset.sum_le_sum
      intro i _
      have h:=mul_le_mul_of_nonneg_left (hb i) (pow_nonneg ht.1.le p)
      exact mul_le_mul_of_nonneg_right (by simpa [physicalChild] using h) ht.1.le
    _ = 3*scale M := by rw [← Finset.sum_mul,packet_total_energyWeight hp hlarge]
    _ ≤ 1 := by linarith [ht.2.1]

end RitzPk.PacketPacking
