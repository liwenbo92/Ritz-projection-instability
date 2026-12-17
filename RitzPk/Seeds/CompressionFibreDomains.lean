import RitzPk.Seeds.AmbientCompression

/-! The literal open root and scaled material fibres of the notched box.
Prove invariance by fixing actual endpoints, not by identifying closed
carriers. No global network or triangulation result is used here. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set

/-- Root notch in the actual tangential coordinates. -/
def notchFootprint (p : ℕ) : Set (Z p) :=
  {z | (∀ j : Fin p, |z j.castSucc|≤2) ∧ z (Fin.last p)∈Icc 2 4}

def rootOpen (p M : ℕ) : Set (Ambient p) :=
  {x | (∀ j, |x.1 j|<parentWidth p M j) ∧ x.2∈Ioo (-2:ℝ) 2 ∧
    ¬ (x.1∈notchFootprint p ∧ x.2∈Icc (0:ℝ) 1)}

theorem phi_interval_open {b h s a c : ℝ} (hb:0≤b) (hh:0<h) (hh':h≤1)
    (ha:ScaleCompression.phi b h a=a) (hc:ScaleCompression.phi b h c=c) :
    ScaleCompression.phi b h s∈Ioo a c ↔ s∈Ioo a c := by
  have hm:=ScaleCompression.phi_strictMono hb hh hh'
  change a<ScaleCompression.phi b h s ∧ ScaleCompression.phi b h s<c ↔ a<s ∧ s<c
  have h₁ : ScaleCompression.phi b h a<ScaleCompression.phi b h s ↔ a<s := hm.lt_iff_lt
  have h₂ : ScaleCompression.phi b h s<ScaleCompression.phi b h c ↔ s<c := hm.lt_iff_lt
  simpa only [ha,hc] using and_congr h₁ h₂

theorem phi_interval_closed {b h s a c : ℝ} (hb:0≤b) (hh:0<h) (hh':h≤1)
    (ha:ScaleCompression.phi b h a=a) (hc:ScaleCompression.phi b h c=c) :
    ScaleCompression.phi b h s∈Icc a c ↔ s∈Icc a c := by
  have hm:=ScaleCompression.phi_strictMono hb hh hh'
  change a≤ScaleCompression.phi b h s ∧ ScaleCompression.phi b h s≤c ↔ a ≤ s ∧ s≤c
  have h₁ : ScaleCompression.phi b h a≤ScaleCompression.phi b h s ↔ a ≤ s := hm.le_iff_le
  have h₂ : ScaleCompression.phi b h s≤ScaleCompression.phi b h c ↔ s≤c := hm.le_iff_le
  simpa only [ha,hc] using and_congr h₁ h₂

/-- Every normal fibre with outer endpoints ±2t and optional deletion
[0,t] is preserved when its radius is at most t/2. This includes the
literal notch floor, ceiling and the nonhorizontal side pieces. -/
theorem phi_notched_fibre {t b h s : ℝ} (ht:0<t) (hb:0≤b) (hb':2*b≤t)
    (hh:0<h) (hh':h≤1) (notched:Prop) :
    (ScaleCompression.phi b h s∈Ioo (-2*t) (2*t) ∧
      ¬(notched ∧ ScaleCompression.phi b h s∈Icc 0 t)) ↔
    (s∈Ioo (-2*t) (2*t) ∧ ¬(notched ∧ s∈Icc 0 t)) := by
  have hL : ScaleCompression.phi b h (-2*t)= -2*t :=
    ScaleCompression.phi_fixed hb (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hR : ScaleCompression.phi b h (2*t)=2*t :=
    ScaleCompression.phi_fixed hb (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hz:=ScaleCompression.phi_zero b h hb
  have hT : ScaleCompression.phi b h t=t := ScaleCompression.phi_fixed hb (by rwa [abs_of_pos ht])
  rw [phi_interval_open hb hh hh' hL hR,phi_interval_closed hb hh hh' hz hT]

/-- The extension maps the same actual root open set onto itself. -/
theorem ambientCompression_root_mem_iff {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (a₀ r₀ h : ℝ) (ha:0<a₀) (ha':a₀<1/2) (hr:0<r₀) (hh:0<h) (hh':h≤1)
    (x : Ambient p) : ambientCompression hp hlarge a₀ r₀ h ha hr hh hh' x∈rootOpen p M ↔ x∈rootOpen p M := by
  have hb:=ambientRadius_bounds hp hlarge ha hr x.1
  change ((∀ j,|x.1 j|<parentWidth p M j) ∧
    ScaleCompression.phi (ambientRadius p M (parentWidth p M) a₀ r₀ x.1) h x.2∈Ioo (-2:ℝ) 2 ∧
    ¬(x.1∈notchFootprint p ∧ ScaleCompression.phi (ambientRadius p M (parentWidth p M) a₀ r₀ x.1) h x.2∈Icc (0:ℝ) 1)) ↔ _
  unfold rootOpen
  apply and_congr_right'
  simpa using phi_notched_fibre (t:=1) (s:=x.2) (by norm_num) hb.1 (by linarith [hb.2]) hh hh' (x.1∈notchFootprint p)

theorem ambientCompression_root_image {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (a₀ r₀ h : ℝ) (ha:0<a₀) (ha':a₀<1/2) (hr:0<r₀) (hh:0<h) (hh':h≤1) :
    ambientCompression hp hlarge a₀ r₀ h ha hr hh hh' '' rootOpen p M=rootOpen p M := by
  let F:=ambientCompression hp hlarge a₀ r₀ h ha hr hh hh'
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (ambientCompression_root_mem_iff hp hlarge a₀ r₀ h ha ha' hr hh hh' x).mpr hx
  · intro y hy
    refine ⟨F.symm y,?_,F.apply_symm_apply y⟩
    apply (ambientCompression_root_mem_iff hp hlarge a₀ r₀ h ha ha' hr hh hh' (F.symm y)).mp
    simpa only [show ambientCompression hp hlarge a₀ r₀ h ha hr hh hh'=F from rfl,F.apply_symm_apply] using hy

/-- Literal child normal fibre preservation on the whole projected
child box. The notch truth value may depend on z (it is untouched).
A later adapter must identify the exact rotated child footprint. -/
theorem ambientCompression_child_fibre {p M : ℕ} (hp:0<p) (hlarge:100*100^p<M)
    (a₀ r₀ h : ℝ) (ha:0<a₀) (ha':a₀<1/2) (hr:0<r₀) (hh:0<h) (hh':h≤1)
    (i : Fin (childCount p M)) (x : Ambient p) (hz:x.1∈projectedBox p M i 0) (notched:Prop) :
    let s':=(ambientCompression hp hlarge a₀ r₀ h ha hr hh hh' x).2
    (s'∈Ioo (-2*scale M) (2*scale M) ∧ ¬(notched ∧ s'∈Icc 0 (scale M))) ↔
      (x.2∈Ioo (-2*scale M) (2*scale M) ∧ ¬(notched ∧ x.2∈Icc 0 (scale M))) := by
  dsimp only
  change (_ ∧ ¬_) ↔ _
  have hb:=ambientRadius_on_child hp hlarge a₀ r₀ i hz
  change (ScaleCompression.phi (ambientRadius p M (parentWidth p M) a₀ r₀ x.1) h x.2∈Ioo (-2*scale M) (2*scale M) ∧
    ¬(notched ∧ ScaleCompression.phi (ambientRadius p M (parentWidth p M) a₀ r₀ x.1) h x.2∈Icc 0 (scale M))) ↔ _
  rw [hb]
  have ht:0<scale M:=(scale_small_of_large hp hlarge).1
  exact phi_notched_fibre ht (mul_nonneg ht.le ha.le)
    (by nlinarith [mul_pos ht (sub_pos.mpr ha')]) hh hh' notched

/-- HD.6: for a trial already constructed to be independent of the
normal coordinate on the entire central slab, compression leaves that
trial literally invariant. This does not construct the trial. -/
theorem central_trial_invariance {Z : Type*} [TopologicalSpace Z] (b:Z→ℝ) (a₀ h : ℝ)
    (hb:∀ z,0≤b z) (hb':∀ z,b z≤a₀) (hc:Continuous b) (hh:0<h) (hh':h≤1)
    (U:Z×ℝ→ℝ) (hU:∀ z s t, |s|≤2*a₀ → |t|≤2*a₀ → U (z,s)=U (z,t)) :
    U ∘ (ScaleCompression.fibreHomeomorph b hb hc h hh hh').symm=U := by
  let F:=ScaleCompression.fibreHomeomorph b hb hc h hh hh'
  have hfixed (x:Z×ℝ):U (F x)=U x:=by
    by_cases hs:|x.2|≤2*a₀
    · have ha:0≤a₀:=(hb x.1).trans (hb' x.1)
      have hL:ScaleCompression.phi (b x.1) h (-(2*a₀))= -(2*a₀):=
        ScaleCompression.phi_fixed (hb x.1) (by rw [abs_of_nonpos (by linarith)]; linarith [hb' x.1])
      have hR:ScaleCompression.phi (b x.1) h (2*a₀)=2*a₀:=
        ScaleCompression.phi_fixed (hb x.1) (by rw [abs_of_nonneg (by linarith)]; linarith [hb' x.1])
      have hmem:= (phi_interval_closed (hb x.1) hh hh' hL hR).mpr (abs_le.mp hs)
      exact hU x.1 _ _ (abs_le.mpr hmem) hs
    · have he:ScaleCompression.phi (b x.1) h x.2=x.2:=ScaleCompression.phi_fixed (hb x.1) (by linarith [hb' x.1])
      change U (x.1,ScaleCompression.phi (b x.1) h x.2)=U x
      rw [he]
  funext y
  have he:=hfixed (F.symm y)
  rw [F.apply_symm_apply] at he
  exact he.symm

end RitzPk.PacketPacking
