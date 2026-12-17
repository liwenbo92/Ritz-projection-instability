import RitzPk.Seeds.CompressionPartition

/-! HD.4–6 and the compact ambient extension: actual scalar thickness,
identity off a compact box, and literal parent/child thickness. The geometry here is
literal tangential/normal product coordinates. The still-missing
orthogonal Euclidean adapter, full boundary triangulations and
network realization are not assumed proved by this module. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set
open scoped BigOperators Classical

def parentWidth (p M : ℕ) : Z p := halfWidth p (M:ℝ)

theorem scale_small_of_large {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M) :
    0<scale M ∧ scale M<1/8 ∧ (100:ℝ)≤M := by
  have hpw : 1 ≤ (100:ℕ)^p := one_le_pow₀ (by norm_num)
  have hM:100<M:=by nlinarith
  have hR:(100:ℝ)<M:=by exact_mod_cast hM
  refine ⟨by unfold scale; positivity,?_,hR.le⟩
  unfold scale
  rw [← one_div]
  exact (div_lt_iff₀ (by positivity : (0:ℝ)<M)).mpr (by linarith)

/-- The actual enlarged supports are strictly inside the entire root
box, not just disjoint in the first coordinate. -/
theorem expanded_inside_parent {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (i : Fin (childCount p M)) {z : Z p} (hz:z∈projectedBox p M i (2*scale M)) :
    ∀ j,|z j|<parentWidth p M j := by
  obtain ⟨ht,ht',hMR⟩:=scale_small_of_large hp hlarge
  intro j
  have hA:=halfWidth_ge_four p (M:ℝ) hMR j
  have hj:=hz j
  by_cases h:j=0
  · subst j
    have hm:=center_margin hp hlarge i
    change |z 0-center p M i|≤4*scale M+2*scale M at hj
    have htri:=abs_add_le (z 0-center p M i) (center p M i)
    rw [sub_add_cancel] at htri
    change |z 0|<halfWidth p (M:ℝ) 0
    linarith
  · simp [projectedWidth,h] at hj
    change |z j|<halfWidth p (M:ℝ) j
    linarith

theorem expanded_inside_rootBox {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (i : Fin (childCount p M)) : projectedBox p M i (2*scale M)⊆rootBox p (parentWidth p M) 0 := by
  intro z hz j
  simpa using (expanded_inside_parent hp hlarge i hz j).le

/-- In particular the closed support misses the root notch footprint,
whose last coordinate is at least two. -/
theorem expanded_avoids_notch {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (i : Fin (childCount p M)) {z : Z p} (hz:z∈projectedBox p M i (2*scale M)) :
    z (Fin.last p)<1 := by
  have hM:0<M:=by omega
  exact (le_abs_self _).trans_lt (expanded_last_small hp hM (scale_small_of_large hp hlarge).2.1 i hz)

theorem bump_zero_off_root {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    {z : Z p} (hz:z∉rootBox p (parentWidth p M) 0) (i : Fin (childCount p M)) : bump p M i z=0 := by
  have hM:0<M:=by omega
  apply le_antisymm _ (bump_nonneg p M i z)
  by_contra! h
  exact hz (expanded_inside_rootBox hp hlarge i (bump_pos_mem hM i z h))

theorem ambientRadius_on_root {p M : ℕ} (a₀ r₀ : ℝ) {z : Z p}
    (hz:z∈rootBox p (parentWidth p M) 0) :
    ambientRadius p M (parentWidth p M) a₀ r₀ z=packedThickness p M a₀ z := by
  have he:rootExcess p (parentWidth p M) z=0:=le_antisymm
    ((rootExcess_le_iff p _ z 0 le_rfl).mpr hz) (maxZero_nonneg _ _)
  simp [ambientRadius,he,packedThickness,thickness]; ring

theorem ambientRadius_off_root {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (a₀ r₀ : ℝ) {z : Z p} (hz:z∉rootBox p (parentWidth p M) 0) :
    ambientRadius p M (parentWidth p M) a₀ r₀ z=a₀*max 0 (1-rootExcess p (parentWidth p M) z/r₀) := by
  simp [ambientRadius,bump_zero_off_root hp hlarge hz]

theorem ambientRadius_bounds {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    {a₀ r₀ : ℝ} (ha:0<a₀) (hr:0<r₀) (z : Z p) :
    0≤ambientRadius p M (parentWidth p M) a₀ r₀ z ∧ ambientRadius p M (parentWidth p M) a₀ r₀ z≤a₀ := by
  by_cases hz:z∈rootBox p (parentWidth p M) 0
  · rw [ambientRadius_on_root a₀ r₀ hz]
    have h:=packedThickness_bounds (show 0<M by omega) a₀ ha z
    exact ⟨(mul_nonneg (scale_small_of_large hp hlarge).1.le ha.le).trans h.1,h.2⟩
  · rw [ambientRadius_off_root hp hlarge a₀ r₀ hz]
    have he:0≤rootExcess p (parentWidth p M) z/r₀:=div_nonneg (maxZero_nonneg _ _) hr.le
    exact ⟨mul_nonneg ha.le (le_max_left _ _),by
      simpa using mul_le_mul_of_nonneg_left (max_le zero_le_one (by linarith : 1-rootExcess p (parentWidth p M) z/r₀≤1)) ha.le⟩

theorem ambientRadius_continuous (p M : ℕ) (A : Z p) (a₀ r₀ : ℝ) : Continuous (ambientRadius p M A a₀ r₀) := by
  have he:Continuous (rootExcess p A):=by
    unfold rootExcess
    exact continuous_maxZero _ _ (fun j=>((continuous_apply j).abs.sub continuous_const))
  unfold ambientRadius
  exact (continuous_const.mul (continuous_const.max (continuous_const.sub (he.div_const r₀)))).sub
    (continuous_const.mul (continuous_finset_sum _ fun i _=>bump_continuous p M i))

theorem ambientRadius_zero_outside {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (a₀ : ℝ) {r₀ : ℝ} (hr:0<r₀) {z : Z p} (hz:z∉rootBox p (parentWidth p M) r₀) :
    ambientRadius p M (parentWidth p M) a₀ r₀ z=0 := by
  have hroot:z∉rootBox p (parentWidth p M) 0:=fun hz' => hz (fun j=>by linarith [hz' j])
  have he:r₀<rootExcess p (parentWidth p M) z:=lt_of_not_ge (fun h=>hz ((rootExcess_le_iff p _ z r₀ hr.le).mp h))
  rw [ambientRadius_off_root hp hlarge a₀ r₀ hroot,max_eq_left]
  · ring
  · have h:1≤rootExcess p (parentWidth p M) z/r₀:=(le_div_iff₀ hr).mpr (by linarith)
    linarith

def ambientCompression {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (a₀ r₀ h : ℝ) (ha:0<a₀) (hr:0<r₀) (hh:0<h) (hh':h≤1) : Ambient p ≃ₜ Ambient p :=
  ScaleCompression.fibreHomeomorph (ambientRadius p M (parentWidth p M) a₀ r₀)
    (fun z=>(ambientRadius_bounds hp hlarge ha hr z).1)
    (ambientRadius_continuous p M _ a₀ r₀) h hh hh'

def movingBox (p M : ℕ) (a₀ r₀ : ℝ) : Set (Ambient p) :=
  rootBox p (parentWidth p M) r₀ ×ˢ Icc (-2*a₀) (2*a₀)

theorem rootBox_compact (p : ℕ) (A : Z p) (r : ℝ) : IsCompact (rootBox p A r) := by
  have he:rootBox p A r=Set.pi Set.univ (fun j=>Icc (-(A j+r)) (A j+r)):=by
    ext z; simp only [rootBox, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]
  rw [he]
  exact isCompact_univ_pi (fun j=>isCompact_Icc)

theorem movingBox_compact (p M : ℕ) (a₀ r₀ : ℝ) : IsCompact (movingBox p M a₀ r₀) :=
  (rootBox_compact p _ _).prod isCompact_Icc

/-- The ambient homeomorphism is identity off a fixed compact set. -/
theorem ambientCompression_fixed_outside {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (a₀ r₀ h : ℝ) (ha:0<a₀) (hr:0<r₀) (hh:0<h) (hh':h≤1)
    (x : Ambient p) (hx:x∉movingBox p M a₀ r₀) : ambientCompression hp hlarge a₀ r₀ h ha hr hh hh' x=x := by
  have hb:=ambientRadius_bounds hp hlarge ha hr x.1
  refine Prod.ext rfl ?_
  change ScaleCompression.phi (ambientRadius p M (parentWidth p M) a₀ r₀ x.1) h x.2=x.2
  by_cases hz:x.1∈rootBox p (parentWidth p M) r₀
  · apply ScaleCompression.phi_fixed hb.1
    have hs:2*a₀≤|x.2|:=by
      by_contra! hbad
      exact hx ⟨hz,by simpa only [neg_mul, Set.mem_Icc] using abs_le.mp hbad.le⟩
    linarith [hb.2]
  · rw [ambientRadius_zero_outside hp hlarge a₀ hr hz]
    exact ScaleCompression.phi_fixed le_rfl (by simpa using abs_nonneg x.2)

/-- The physical box on every actual child receives exactly ta₀. -/
theorem ambientRadius_on_child {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (a₀ r₀ : ℝ) (i : Fin (childCount p M)) {z : Z p} (hz:z∈projectedBox p M i 0) :
    ambientRadius p M (parentWidth p M) a₀ r₀ z=scale M*a₀ := by
  have hm: z∈projectedBox p M i (2*scale M):=fun j=>by linarith [hz j,(scale_small_of_large hp hlarge).1]
  rw [ambientRadius_on_root a₀ r₀ (expanded_inside_rootBox hp hlarge i hm)]
  exact packedThickness_on_child (by omega) a₀ i z hz

/-- The root nonhorizontal outer sides and the notch footprint have
radius a₀. The proof uses the strict containment, not just a distance
calculation at a finite set of nodes. -/
theorem ambientRadius_root_undented {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (a₀ r₀ : ℝ) {z : Z p} (hz:z∈rootBox p (parentWidth p M) 0)
    (hedge:(∃ j,|z j|=parentWidth p M j) ∨ 2≤z (Fin.last p)) :
    ambientRadius p M (parentWidth p M) a₀ r₀ z=a₀ := by
  have hM:0<M:=by omega
  have hb(i : Fin (childCount p M)):bump p M i z=0:=by
    apply le_antisymm _ (bump_nonneg p M i z)
    by_contra! h
    have hm:=bump_pos_mem hM i z h
    rcases hedge with ⟨j,hj⟩|hj
    · exact (ne_of_lt (expanded_inside_parent hp hlarge i hm j)) hj
    · linarith [expanded_avoids_notch hp hlarge i hm]
  rw [ambientRadius_on_root a₀ r₀ hz]
  simp [packedThickness,thickness,hb]

end RitzPk.PacketPacking
