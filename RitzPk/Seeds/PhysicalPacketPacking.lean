import RitzPk.Seeds.TangentialPackets
import RitzPk.Seeds.ScaleCompression

/-! Appendix C §1 and the box bump part of §4. The coordinate row is
literal. Distinct atom numbers are used, with the existing binary
bijection available to enumerate each packet. No network or
triangulation existence follows from packing alone. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set
open scoped BigOperators

/-- p=m-1=d-2, so p>0 in this branch. Zero-based coordinate j has
half-width 4(M/100)^(p-j). -/
def halfWidth (p : ℕ) (M : ℝ) (j : Fin (p+1)) : ℝ := 4*(M/100)^(p-j.val)
def childCount (p M : ℕ) := 3*M^p
def scale (M : ℕ) : ℝ := (M:ℝ)⁻¹

def center (p M : ℕ) (i : Fin (childCount p M)) : ℝ :=
  40*scale M*((i.val:ℝ)-((childCount p M:ℝ)-1)/2)

theorem large_multiple (p k : ℕ) : ∃ M : ℕ, 100*100^p<M ∧ 2^(k+1) ∣ M := by
  refine ⟨(100*100^p+1)*2^(k+1),?_,?_⟩
  · have h : 1 ≤ (2:ℕ)^(k+1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
    calc
      100*100^p < 100*100^p+1 := by omega
      _ ≤ (100*100^p+1)*2^(k+1) := by simpa using Nat.mul_le_mul_left (100*100^p+1) h
  · exact ⟨100*100^p+1,by ring⟩

theorem packet_divides_count (p M k : ℕ) (hp : 0<p) (hM : 2^(k+1) ∣ M) :
    2^(k+1) ∣ childCount p M := by
  obtain ⟨q,rfl⟩ : ∃ q,p=q+1 := ⟨p-1,by omega⟩
  rw [childCount,pow_succ M q,← mul_assoc]
  exact dvd_mul_of_dvd_right hM _

theorem halfWidth_last (p : ℕ) (M : ℝ) : halfWidth p M (Fin.last p)=4 := by
  simp [halfWidth]

theorem halfWidth_succ (p : ℕ) (M : ℝ) (hM : 0<M) (j : Fin p) :
    M⁻¹*halfWidth p M j.castSucc=halfWidth p M j.succ/100 := by
  have he : p-j.val=(p-(j.val+1))+1 := by omega
  unfold halfWidth
  simp only [Fin.val_castSucc,Fin.val_succ]
  rw [he,pow_succ]
  field_simp [hM.ne'] <;> ring

theorem halfWidth_ge_four (p : ℕ) (M : ℝ) (hM : 100≤M) (j : Fin (p+1)) : 4≤halfWidth p M j := by
  have h : 1≤(M/100)^(p-j.val) := one_le_pow₀ (by linarith)
  unfold halfWidth
  linarith

/-- Literal integer row centers; the separation is 40t, not a
packing estimate with an unspecified constant. -/
theorem center_sep {p M : ℕ} (hM : 0<M) {i j : Fin (childCount p M)} (hij : i≠j) :
    40*scale M≤|center p M i-center p M j| := by
  have ht : 0<scale M := by unfold scale; positivity
  have he : center p M i-center p M j=40*scale M*((i.val:ℝ)-(j.val:ℝ)) := by unfold center; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤40*scale M)]
  have hval : i.val≠j.val := fun h => hij (Fin.ext h)
  have h : 1≤|(i.val:ℝ)-(j.val:ℝ)| := by
    rcases lt_or_gt_of_ne hval with hlt|hgt
    · have hh : (i.val:ℝ)+1≤(j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hh : (j.val:ℝ)+1≤(i.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      rw [abs_of_nonneg (by linarith)]; linarith
  simpa using mul_le_mul_of_nonneg_left h (by positivity : 0≤40*scale M)

theorem center_bound {p M : ℕ} (hM : 0<M) (i : Fin (childCount p M)) :
    |center p M i|≤20*scale M*((childCount p M:ℝ)-1) := by
  have ht : 0<scale M := by unfold scale; positivity
  have hi : (i.val:ℝ)≤(childCount p M:ℝ)-1 := by
    have h : i.val+1≤childCount p M := Nat.succ_le_of_lt i.isLt
    have hr : (i.val:ℝ)+1≤(childCount p M:ℝ) := by exact_mod_cast h
    linarith
  have hi0 : 0≤(i.val:ℝ) := by positivity
  rw [center,abs_mul,abs_of_nonneg (by positivity : 0≤40*scale M)]
  have hh : |(i.val:ℝ)-((childCount p M:ℝ)-1)/2|≤((childCount p M:ℝ)-1)/2 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have h := mul_le_mul_of_nonneg_left hh (by positivity : 0≤40*scale M)
  linarith

/-- The source's sufficient M threshold implies the required row margin. -/
theorem center_margin {p M : ℕ} (hp : 0<p) (hlarge : 100*100^p<M)
    (i : Fin (childCount p M)) : |center p M i|+10*scale M<halfWidth p M 0/2 := by
  have hM : 0<M := by omega
  have ht : 0<scale M := by unfold scale; positivity
  have hb := center_bound hM i
  have h1 : |center p M i|+10*scale M < 20*scale M*(childCount p M:ℝ) := by nlinarith
  apply h1.trans
  have hlargeR : (100:ℝ)*100^p<(M:ℝ) := by exact_mod_cast hlarge
  have hMR : 0<(M:ℝ) := by positivity
  have hpow : 0<(M:ℝ)^p := pow_pos hMR _
  have h100 : 0<(100:ℝ)^p := by positivity
  simp only [scale,childCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,halfWidth,Fin.val_zero,Nat.sub_zero,div_pow]
  have he : 20*(M:ℝ)⁻¹*(3*(M:ℝ)^p)<4*((M:ℝ)^p/100^p)/2 := by
    have hm : 60*(100:ℝ)^p<2*(M:ℝ) := by nlinarith
    have hm' := mul_lt_mul_of_pos_right hm hpow
    apply (lt_div_iff₀ (show (2:ℝ)>0 by norm_num)).2
    field_simp [hMR.ne',h100.ne'] <;> nlinarith
  exact he

/-- All original and expanded projected boxes are written coordinatewise.
This is the axis-aligned enclosure of the source signed rotation. The
actual isometric signed permutation still needs its Euclidean adapter. -/
def projectedWidth (p M : ℕ) (j : Fin (p+1)) : ℝ :=
  if j=0 then 4*scale M else halfWidth p M j/100

def projectedBox (p M : ℕ) (i : Fin (childCount p M)) (margin : ℝ) : Set (Fin (p+1)→ℝ) :=
  {z | ∀ j, |z j-(if j=0 then center p M i else 0)|≤projectedWidth p M j+margin}

theorem expanded_disjoint {p M : ℕ} (hM : 0<M) :
    Pairwise (fun i j : Fin (childCount p M) => Disjoint (projectedBox p M i (2*scale M)) (projectedBox p M j (2*scale M))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hzi hzj
  have h0 := hzi 0
  have h1 := hzj 0
  simp only [projectedBox,projectedWidth,if_true] at h0 h1
  have hsum : |center p M i-center p M j|≤|z 0-center p M i|+|z 0-center p M j| := by
    calc
      _ = |(center p M i-z 0)+(z 0-center p M j)| := by congr 1; ring
      _ ≤ |center p M i-z 0|+|z 0-center p M j| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (center p M i) (z 0)]
  have hsep := center_sep hM hij
  have ht : 0<scale M := by unfold scale; positivity
  linarith

theorem expanded_last_small {p M : ℕ} (hp : 0<p) (hM : 0<M) (ht : scale M<1/8)
    (i : Fin (childCount p M)) {z : Fin (p+1)→ℝ} (hz : z∈projectedBox p M i (2*scale M)) :
    |z (Fin.last p)|<1 := by
  have hlast : Fin.last p≠(0:Fin (p+1)) := by intro h; have he:=congrArg Fin.val h; simp at he; omega
  have h := hz (Fin.last p)
  simp [projectedWidth,hlast,halfWidth_last] at h
  linarith

/-- Abstract finite box bumps with the actual disjoint-support proof.
The positive supports, not their zero-valued boundary, control the sum. -/
theorem sum_bumps_le_one {ι Z : Type*} [Fintype ι] (ω : ι→Z→ℝ)
    (h0 : ∀ i z,0≤ω i z) (h1 : ∀ i z,ω i z≤1)
    (hdisj : ∀ i j, i≠j→∀ z,0<ω i z→ω j z=0) (z : Z) :
    (∑ i,ω i z)≤1 := by
  classical
  by_cases he : ∃ i,0<ω i z
  · obtain ⟨i,hi⟩:=he
    rw [Finset.sum_eq_single i]
    · exact h1 i z
    · intro j hj hji; exact hdisj i j hji.symm z hi
    · simp
  · have hz : ∀ i,ω i z=0 := fun i => le_antisymm (le_of_not_gt (fun h=>he ⟨i,h⟩)) (h0 i z)
    simp [hz]

def thickness {ι Z : Type*} [Fintype ι] (a₀ t : ℝ) (ω : ι→Z→ℝ) (z : Z) :=
  a₀*(1-(1-t)*∑ i,ω i z)

theorem thickness_bounds {ι Z : Type*} [Fintype ι] (a₀ t : ℝ) (ω : ι→Z→ℝ)
    (ha : 0<a₀) (ht : 0<t) (ht' : t≤1)
    (h0 : ∀ i z,0≤ω i z) (h1 : ∀ i z,ω i z≤1)
    (hdisj : ∀ i j, i≠j→∀ z,0<ω i z→ω j z=0) (z : Z) :
    t*a₀≤thickness a₀ t ω z ∧ thickness a₀ t ω z≤a₀ := by
  have hlo : 0≤∑ i,ω i z := Finset.sum_nonneg fun i _ => h0 i z
  have hhi := sum_bumps_le_one ω h0 h1 hdisj z
  have hprod := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr ht')
  have hprod0 := mul_nonneg (sub_nonneg.mpr ht') hlo
  unfold thickness
  constructor
  · rw [mul_comm t a₀]
    exact mul_le_mul_of_nonneg_left (by linarith) ha.le
  · calc
      _ ≤ a₀*1 := mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = a₀ := mul_one _

theorem thickness_on_child {ι Z : Type*} [Fintype ι] (a₀ t : ℝ) (ω : ι→Z→ℝ)
    (hdisj : ∀ i j, i≠j→∀ z,0<ω i z→ω j z=0) (i : ι) (z : Z) (hi : ω i z=1) :
    thickness a₀ t ω z=t*a₀ := by
  classical
  unfold thickness
  rw [Finset.sum_eq_single i]
  · rw [hi]; ring
  · intro j hj hji; exact hdisj i j hji.symm z (by rw [hi]; norm_num)
  · simp

end RitzPk.PacketPacking
