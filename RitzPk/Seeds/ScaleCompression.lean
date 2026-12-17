import RitzPk.Seeds.TangentialPackets

/-! Appendix C §4, the literal scale-adapted normal map. The clamp
representation makes the scalar slope estimates uniform even at b=0.
The inverse is explicit. This gives the continuous ambient map and
its actual fibrewise conjugacy, not the finite PL triangulation of it. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.ScaleCompression
open Set

/-- Signed clamp, with radius b. -/
def clamp (b s : ℝ) : ℝ := max (-b) (min s b)

theorem clamp_of_mem {b s : ℝ} (h₁ : -b ≤ s) (h₂ : s≤b) : clamp b s=s := by
  simp [clamp,min_eq_left h₂,max_eq_right h₁]

theorem clamp_above {b s : ℝ} (hb : 0≤b) (hs : b ≤ s) : clamp b s=b := by
  simp [clamp,min_eq_right hs,max_eq_right (by linarith : -b≤b)]

theorem clamp_below {b s : ℝ} (hb : 0≤b) (hs : s≤-b) : clamp b s= -b := by
  simp [clamp,min_eq_left (by linarith : s≤b),max_eq_left hs]

theorem clamp_mono (b : ℝ) : Monotone (clamp b) := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem clamp_gap (b s u : ℝ) (h : s≤u) : clamp b u-clamp b s≤u-s := by
  unfold clamp
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem clamp_nested {b B : ℝ} (hb : 0≤b) (hB : b≤B) (s : ℝ) : clamp b (clamp B s)=clamp b s := by
  unfold clamp
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem clamp_odd {b : ℝ} (hb : 0≤b) (s : ℝ) : clamp b (-s)= -clamp b s := by
  unfold clamp
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem clamp_scale {t : ℝ} (ht : 0<t) (b s : ℝ) : clamp (t*b) (t*s)=t*clamp b s := by
  unfold clamp
  rw [show -(t*b)=t*(-b) by ring,← mul_min_of_nonneg _ _ ht.le,← mul_max_of_nonneg _ _ ht.le]

def tent (b s : ℝ) := 2*clamp b s-clamp (2*b) s

def phi (b h s : ℝ) : ℝ := s-(1-h)*tent b s

theorem phi_central {b h s : ℝ} (hs : |s|≤b) : phi b h s=h*s := by
  have hl := (abs_le.mp hs).1
  have hu := (abs_le.mp hs).2
  have hb := (abs_nonneg s).trans hs
  rw [phi,tent,clamp_of_mem hl hu,clamp_of_mem (by linarith : -(2*b) ≤ s) (by linarith : s≤2*b)]
  ring

theorem phi_transition {b h s : ℝ} (hb : 0≤b) (hs : b ≤ s) (hs' : s≤2*b) :
    phi b h s=(2-h)*s-2*(1-h)*b := by
  rw [phi,tent,clamp_above hb hs,clamp_of_mem (by linarith : -(2*b) ≤ s) hs']; ring

theorem phi_odd {b : ℝ} (hb : 0≤b) (h s : ℝ) : phi b h (-s)= -phi b h s := by
  simp only [phi,tent,clamp_odd hb,clamp_odd (show 0≤2*b by positivity)]; ring

theorem phi_fixed {b h s : ℝ} (hb : 0≤b) (hs : 2*b≤|s|) : phi b h s=s := by
  rcases le_or_gt 0 s with hpos|hneg
  · rw [abs_of_nonneg hpos] at hs
    rw [phi,tent,clamp_above hb (by linarith : b ≤ s),clamp_above (by positivity : 0≤2*b) hs]; ring
  · rw [abs_of_neg hneg] at hs
    rw [phi,tent,clamp_below hb (by linarith : s≤-b),clamp_below (by positivity : 0≤2*b) (by linarith : s≤-(2*b))]; ring

theorem phi_zero (b h : ℝ) (hb : 0≤b) : phi b h 0=0 := by rw [phi_central (by simpa using hb),mul_zero]

theorem phi_scale {t : ℝ} (ht : 0<t) (b h s : ℝ) : phi (t*b) h (t*s)=t*phi b h s := by
  simp only [phi,tent,clamp_scale ht,show 2*(t*b)=t*(2*b) by ring]; ring

/-- Two-sided slope control. The smaller clamp is a contraction of the
larger clamp; this proves the needed signed-tent gap bound. -/
theorem phi_gap {b h s u : ℝ} (hb : 0≤b) (hh : 0<h) (hh' : h≤1) (hsu : s≤u) :
    h*(u-s)≤phi b h u-phi b h s ∧ phi b h u-phi b h s≤(2-h)*(u-s) := by
  let a:=clamp b u-clamp b s
  let c:=clamp (2*b) u-clamp (2*b) s
  have ha : 0≤a := sub_nonneg.mpr (clamp_mono b hsu)
  have hac : a≤c := by
    have he := clamp_gap b (clamp (2*b) s) (clamp (2*b) u) (clamp_mono (2*b) hsu)
    simp only [clamp_nested hb (by linarith : b≤2*b)] at he
    exact he
  have hc := clamp_gap (2*b) s u hsu
  change c≤u-s at hc
  have hlo : -(u-s)≤2*a-c := by linarith
  have hhi : 2*a-c≤u-s := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hh')
  have h₂ := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hh')
  dsimp [a,c] at h₁ h₂
  constructor <;> unfold phi tent <;> linarith

theorem phi_strictMono {b h : ℝ} (hb : 0≤b) (hh : 0<h) (hh' : h≤1) : StrictMono (phi b h) := by
  intro s u hsu
  have he := (phi_gap hb hh hh' hsu.le).1
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos hh (sub_pos.mpr hsu)) he)

/-- Explicit inverse, also continuous at vanishing radius. -/
def invPhi (b h s : ℝ) : ℝ :=
  s+(h⁻¹-1)*clamp (h*b) s+((2-h)⁻¹-1)*(clamp (2*b) s-clamp (h*b) s)

theorem invPhi_central {b h s : ℝ} (hb : 0≤b) (hh : 0<h) (hh' : h≤1) (hs : |s|≤h*b) :
    invPhi b h s=s/h := by
  have hr : h*b≤2*b := by nlinarith [mul_nonneg (sub_nonneg.mpr hh') hb]
  have hs' : |s|≤2*b := hs.trans hr
  rw [invPhi,clamp_of_mem (abs_le.mp hs).1 (abs_le.mp hs).2,
    clamp_of_mem (abs_le.mp hs').1 (abs_le.mp hs').2]
  ring

theorem invPhi_transition {b h s : ℝ} (hb : 0≤b) (hh : 0<h) (hh' : h≤1)
    (hs : h*b ≤ s) (hs' : s≤2*b) : invPhi b h s=(s+2*(1-h)*b)/(2-h) := by
  have hpos : 0≤h*b := mul_nonneg hh.le hb
  rw [invPhi,clamp_above hpos hs,clamp_of_mem (by linarith : -(2*b) ≤ s) hs']
  field_simp [hh.ne',show 2-h≠0 by linarith] <;> ring

theorem invPhi_odd {b h : ℝ} (hb : 0≤b) (hh : 0<h) (s : ℝ) : invPhi b h (-s)= -invPhi b h s := by
  simp only [invPhi,clamp_odd (mul_nonneg hh.le hb),clamp_odd (show 0≤2*b by positivity)]; ring

theorem invPhi_fixed {b h s : ℝ} (hb : 0≤b) (hh : 0<h) (hh' : h≤1) (hs : 2*b ≤ s) : invPhi b h s=s := by
  have hr : h*b≤2*b := by nlinarith [mul_nonneg (sub_nonneg.mpr hh') hb]
  rw [invPhi,clamp_above (mul_nonneg hh.le hb) (hr.trans hs),clamp_above (by positivity : 0≤2*b) hs]
  field_simp [hh.ne',show 2-h≠0 by linarith] <;> ring

theorem invPhi_phi_nonneg {b h s : ℝ} (hb : 0≤b) (hh : 0<h) (hh' : h≤1) (hs : 0 ≤ s) : invPhi b h (phi b h s)=s := by
  by_cases h₁ : s≤b
  · rw [phi_central (by rwa [abs_of_nonneg hs]),invPhi_central hb hh hh' (by rw [abs_of_nonneg (mul_nonneg hh.le hs)]; exact mul_le_mul_of_nonneg_left h₁ hh.le)]
    field_simp [hh.ne']
  · by_cases h₂ : s≤2*b
    · have hm := phi_strictMono hb hh hh'
      have hlow := hm.monotone (le_of_lt (lt_of_not_ge h₁))
      have hhigh := hm.monotone h₂
      rw [phi_central (s := b) (by rw [abs_of_nonneg hb])] at hlow
      rw [phi_fixed (s := 2*b) hb (by rw [abs_of_nonneg (by positivity : 0≤2*b)])] at hhigh
      rw [invPhi_transition hb hh hh' hlow hhigh,phi_transition hb (le_of_lt (lt_of_not_ge h₁)) h₂]
      field_simp [show 2-h≠0 by linarith] <;> ring
    · have h₂' : 2*b ≤ s := le_of_lt (lt_of_not_ge h₂)
      rw [phi_fixed hb (by rwa [abs_of_nonneg hs]),invPhi_fixed hb hh hh' h₂']

theorem invPhi_phi {b h : ℝ} (hb : 0≤b) (hh : 0<h) (hh' : h≤1) (s : ℝ) : invPhi b h (phi b h s)=s := by
  rcases le_or_gt 0 s with hs|hs
  · exact invPhi_phi_nonneg hb hh hh' hs
  · have he := invPhi_phi_nonneg hb hh hh' (show 0≤-s by linarith)
    rw [phi_odd hb,invPhi_odd hb hh] at he
    linarith

theorem phi_surjective {b h : ℝ} (hb : 0≤b) (hh : 0<h) (hh' : h≤1) : Function.Surjective (phi b h) := by
  intro y
  let A:=max (2*b) (|y|+1)
  have hA : 0≤A := (by positivity : 0≤2*b).trans (le_max_left _ _)
  have hAy : |y|<A := lt_of_lt_of_le (by linarith : |y| < |y|+1) (le_max_right _ _)
  have hc : Continuous (phi b h) := by unfold phi tent clamp; fun_prop
  have hL : phi b h (-A)= -A := phi_fixed hb (by rw [abs_neg,abs_of_nonneg hA]; exact le_max_left _ _)
  have hR : phi b h A=A := phi_fixed hb (by rw [abs_of_nonneg hA]; exact le_max_left _ _)
  have hmem : y∈Icc (phi b h (-A)) (phi b h A) := by
    rw [hL,hR]; exact ⟨by linarith [neg_abs_le y], (le_abs_self y).trans hAy.le⟩
  obtain ⟨s,_,he⟩ := intermediate_value_Icc (by linarith : -A≤A) hc.continuousOn hmem
  exact ⟨s,he⟩

theorem phi_invPhi {b h : ℝ} (hb : 0≤b) (hh : 0<h) (hh' : h≤1) (s : ℝ) : phi b h (invPhi b h s)=s := by
  obtain ⟨u,rfl⟩ := phi_surjective hb hh hh' s
  rw [invPhi_phi hb hh hh']

/-- Global continuous bijection with continuous inverse on normal fibres.
No common triangulation or nondegenerate affine simplex is inferred
from this homeomorphism alone. -/
def fibreHomeomorph {Z : Type*} [TopologicalSpace Z] (b : Z→ℝ) (hb : ∀ z,0≤b z)
    (hc : Continuous b) (h : ℝ) (hh : 0<h) (hh' : h≤1) : Z×ℝ ≃ₜ Z×ℝ where
  toFun z := (z.1,phi (b z.1) h z.2)
  invFun z := (z.1,invPhi (b z.1) h z.2)
  left_inv z := Prod.ext rfl (invPhi_phi (hb z.1) hh hh' z.2)
  right_inv z := Prod.ext rfl (phi_invPhi (hb z.1) hh hh' z.2)
  continuous_toFun := by unfold phi tent clamp; fun_prop
  continuous_invFun := by unfold invPhi clamp; fun_prop

/-- Exact preservation of an open interval when both literal endpoints
are fixed. Apply on each root/child fibre, including notch floors. -/
theorem phi_Ioo_iff {b h a c s : ℝ} (hb : 0≤b) (hh : 0<h) (hh' : h≤1)
    (ha : phi b h a=a) (hc : phi b h c=c) : phi b h s∈Ioo a c ↔ s∈Ioo a c := by
  have hm := phi_strictMono hb hh hh'
  conv_lhs => rw [← ha,← hc]
  change phi b h a<phi b h s ∧ phi b h s<phi b h c ↔ a<s ∧ s<c
  exact and_congr hm.lt_iff_lt hm.lt_iff_lt

/-- HD.5 on any point where the thickness data scale exactly. -/
theorem conjugacy_of_scaled_thickness {Z : Type*} (F : Z→Z) (b : Z→ℝ) (t h : ℝ)
    (ht : 0<t) (z : Z) (s : ℝ) (hb : b (F z)=t*b z) :
    (F z,phi (b (F z)) h (t*s))=(F z,t*phi (b z) h s) := by
  rw [hb,phi_scale ht]

end RitzPk.ScaleCompression
