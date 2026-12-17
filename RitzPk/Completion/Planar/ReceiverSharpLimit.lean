import RitzPk.Completion.Planar.ReceiverMaterialEnergy

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Topology Classical

/-- Parameters for algebraic material expressions. This is not asserted
to be an admitted physical frame at epsilon=1. -/
def receiverSharpLimitParameters (u : ℝ) (t : ℝ × ℝ) : Parameters :=
  ⟨u,t.1,t.1*t.2,1⟩

def receiverCornerDenominator (u eta tau : ℝ) : ℝ :=
  2*eta^2*u*tau-8*eta^2*tau+4*eta+3*eta*u*tau-4*eta*tau+4-2*u*tau+4*tau

def receiverSharpGradientExtension (u : ℝ) (t : ℝ × ℝ) (i : Fin 8) : E 2 :=
  if i=0 then stripPoint
    ((2*t.1^2*u*t.2-12*t.1^2*t.2+6*t.1+3*t.1*u*t.2-6*t.1*t.2+6-2*u*t.2+6*t.2)/
      (3*receiverCornerDenominator u t.1 t.2))
    ((2*(t.1+1)*(2*t.1*u*t.2-6*t.1*t.2+3-u*t.2+3*t.2))/
      (3*receiverCornerDenominator u t.1 t.2))
  else if i=3 ∨ i=4 then stripPoint 0 (t.1/(2+t.1))
  else if i=6 ∨ i=7 then stripPoint (1/3) 0
  else receiverSharpMaterialGradient (receiverSharpLimitParameters u t) i

def receiverSharpEnergyExtension (u : ℝ) (t : ℝ × ℝ) : ℝ :=
  ∑ i : Fin 8, (|receiverDet u t.1 (t.1*t.2) i|/2)*
    ((receiverSharpGradientExtension u t i 0)^2+(receiverSharpGradientExtension u t i 1)^2)

theorem receiverDet_corner_ratio (u eta tau : ℝ) :
    receiverDet u eta (eta*tau) 0=eta*receiverCornerDenominator u eta tau/8 := by
  change orient (receiverChild u eta (eta*tau) 0) (receiverOuter eta 1) (receiverOuter eta 2) = _
  simp only [orient,det,receiverChild,receiverCentroid_formula,receiverUnshrunk,
    parent_coord0,outer_coord1,outer_coord2,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    point_smul_fst,point_smul_snd,receiverCornerDenominator]
  ring

private theorem sharpGradientOfValues (p : Parameters) (i : Fin 8)
    (hd : receiverDet p.u p.eta p.zeta i ≠ 0)
    (gx gy c : ℝ)
    (hw : ∀ j : Fin 3, receiverSharpVertexValue p (receiverMaterialLabel (receiverFaces i j)) =
      gx*(receiverMaterialCell p i j 0)+gy*(receiverMaterialCell p i j 1)+c) :
    receiverSharpMaterialGradient p i = stripPoint gx gy := by
  rw [← receiverMaterialCell_det p i] at hd
  unfold receiverSharpMaterialGradient realTriangleNodalGradient
  apply congrArg₂ stripPoint <;> apply (div_eq_iff hd).mpr <;>
    simp only [hw,planeCross,PiLp.sub_apply] <;> ring

/-- Exact gradients at every positive nondegenerate material tuple.
No limit, response matrix or trial property of the minimizer is assumed. -/
theorem receiverSharpMaterialGradient_extension (u eta tau : ℝ)
    (he : eta ≠ 0) (he2 : 2+eta ≠ 0)
    (hd : ∀ i : Fin 8, receiverDet u eta (eta*tau) i ≠ 0) (i : Fin 8) :
    receiverSharpMaterialGradient (receiverSharpLimitParameters u (eta,tau)) i=
      receiverSharpGradientExtension u (eta,tau) i := by
  have hcorner : receiverCornerDenominator u eta tau ≠ 0 := by
    intro hz
    have h := hd 0
    rw [receiverDet_corner_ratio,hz,mul_zero,zero_div] at h
    exact h rfl
  let p := receiverSharpLimitParameters u (eta,tau)
  let gx := (2*eta^2*u*tau-12*eta^2*tau+6*eta+3*eta*u*tau-6*eta*tau+6-2*u*tau+6*tau)/
      (3*receiverCornerDenominator u eta tau)
  let gy := (2*(eta+1)*(2*eta*u*tau-6*eta*tau+3-u*tau+3*tau))/
      (3*receiverCornerDenominator u eta tau)
  have hleft (v : Fin 8) (hv : v=2 ∨ v=3 ∨ v=5 ∨ v=6) :
      receiverSharpVertexValue p (receiverMaterialLabel v)=
        0*(ofPoint (receiverVertices u eta (eta*tau) v)) 0+
          eta/(2+eta)*(ofPoint (receiverVertices u eta (eta*tau) v)) 1+
          eta*(1+eta)/(2+eta) := by
    rw [zero_mul,zero_add]
    rcases hv with rfl|rfl|rfl|rfl
    · change eta*1=eta/(2+eta)*1+eta*(1+eta)/(2+eta)
      field_simp [he2]
      ring
    · change eta*(1/2)=eta/(2+eta)*(-eta/2)+eta*(1+eta)/(2+eta)
      field_simp [he2]
      ring
    · change receiverLeftTrialValue eta (receiverChild u eta (eta*tau) 1).2=
        eta/(2+eta)*(receiverChild u eta (eta*tau) 1).2+eta*(1+eta)/(2+eta)
      unfold receiverLeftTrialValue
      field_simp [he2]
      ring
    · change receiverLeftTrialValue eta (receiverChild u eta (eta*tau) 2).2=
        eta/(2+eta)*(receiverChild u eta (eta*tau) 2).2+eta*(1+eta)/(2+eta)
      unfold receiverLeftTrialValue
      field_simp [he2]
      ring
  have hcontact (v : Fin 8) (hv : v=0 ∨ v=1 ∨ v=4 ∨ v=7) :
      receiverSharpVertexValue p (receiverMaterialLabel v)=
        (1/3)*(ofPoint (receiverVertices u eta (eta*tau) v)) 0+
          0*(ofPoint (receiverVertices u eta (eta*tau) v)) 1+(-(1/3)) := by
    rw [zero_mul,add_zero]
    rcases hv with rfl|rfl|rfl|rfl
    · change eta*0=(1/3)*1+(-(1/3))
      ring
    · change eta*(1/2)=(1/3)*(1+3*eta/2)+(-(1/3))
      ring
    · change ((receiverChild u eta (eta*tau) 0).1-1)/3=
        (1/3)*(receiverChild u eta (eta*tau) 0).1+(-(1/3))
      ring
    · change ((receiverChild u eta (eta*tau) 3).1-1)/3=
        (1/3)*(receiverChild u eta (eta*tau) 3).1+(-(1/3))
      ring
  fin_cases i
  · apply sharpGradientOfValues p 0 (hd 0) gx gy (eta-2*eta*gx-gy)
    intro j
    fin_cases j
    · change ((receiverChild u eta (eta*tau) 0).1-1)/3=
        gx*(receiverChild u eta (eta*tau) 0).1+gy*(receiverChild u eta (eta*tau) 0).2+
        (eta-2*eta*gx-gy)
      dsimp only [gx,gy]
      field_simp [hcorner]
      simp only [receiverCornerDenominator,receiverChild,receiverCentroid_formula,
        receiverUnshrunk,parent_coord0,Prod.fst_add,Prod.snd_add,
        point_smul_fst,point_smul_snd]
      ring
    · change eta*(1/2)=gx*(1+3*eta/2)+gy*(-eta/2)+(eta-2*eta*gx-gy)
      dsimp only [gx,gy]
      field_simp [hcorner]
      unfold receiverCornerDenominator
      ring
    · change eta*1=gx*(2*eta)+gy*1+(eta-2*eta*gx-gy)
      ring
  · rfl
  · rfl
  · apply sharpGradientOfValues p 3 (hd 3) 0 (eta/(2+eta)) (eta*(1+eta)/(2+eta))
    exact fun j => hleft (receiverFaces 3 j) (by fin_cases j <;> decide)
  · apply sharpGradientOfValues p 4 (hd 4) 0 (eta/(2+eta)) (eta*(1+eta)/(2+eta))
    exact fun j => hleft (receiverFaces 4 j) (by fin_cases j <;> decide)
  · rfl
  · apply sharpGradientOfValues p 6 (hd 6) (1/3) 0 (-(1/3))
    exact fun j => hcontact (receiverFaces 6 j) (by fin_cases j <;> decide)
  · apply sharpGradientOfValues p 7 (hd 7) (1/3) 0 (-(1/3))
    exact fun j => hcontact (receiverFaces 7 j) (by fin_cases j <;> decide)

private theorem sharpVertexCoordContinuous (u : ℝ) (v : Fin 8) :
    Continuous (fun t : ℝ × ℝ => receiverVertices u t.1 (t.1*t.2) v) := by
  have hc (j : Fin 4) : Continuous (fun t : ℝ × ℝ => receiverChild u t.1 (t.1*t.2) j) := by
    unfold receiverChild receiverCentroid receiverUnshrunk
    fun_prop
  fin_cases v
  · exact continuous_const (y := ((1,0) : Point))
  · change Continuous (fun t : ℝ × ℝ => (1+3*t.1/2,-t.1/2))
    fun_prop
  · change Continuous (fun t : ℝ × ℝ => (2*t.1,(1:ℝ)))
    fun_prop
  · change Continuous (fun t : ℝ × ℝ => (t.1/2,-t.1/2))
    fun_prop
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact hc 3

theorem receiverMaterialCell_coordinate_continuous (u : ℝ) (i : Fin 8)
    (j : Fin 3) (a : Fin 2) :
    ContinuousAt (fun t : ℝ × ℝ => receiverMaterialCell (receiverSharpLimitParameters u t) i j a)
      (0,0) := by
  have h := sharpVertexCoordContinuous u (receiverFaces i j)
  fin_cases a
  · exact h.fst.continuousAt
  · exact h.snd.continuousAt

theorem receiverSharpLimitValue_continuous (u : ℝ) (v : Fin 8) :
    ContinuousAt (fun t : ℝ × ℝ => receiverSharpVertexValue
      (receiverSharpLimitParameters u t) (receiverMaterialLabel v)) (0,0) := by
  have hc (j : Fin 4) : Continuous (fun t : ℝ × ℝ => receiverChild u t.1 (t.1*t.2) j) := by
    unfold receiverChild receiverCentroid receiverUnshrunk
    fun_prop
  have hleft (j : Fin 4) : ContinuousAt (fun t : ℝ × ℝ =>
      t.1*((receiverChild u t.1 (t.1*t.2) j).2+1+t.1)/(2+t.1)) (0,0) :=
    (continuousAt_fst.mul (((hc j).snd.continuousAt.add_const 1).add continuousAt_fst)).div
      (continuousAt_const.add continuousAt_fst) (by norm_num)
  fin_cases v
  · exact continuousAt_fst.mul_const (0:ℝ)
  · exact continuousAt_fst.mul_const (1/2:ℝ)
  · exact continuousAt_fst.mul_const (1:ℝ)
  · exact continuousAt_fst.mul_const (1/2:ℝ)
  · exact ((hc 0).fst.continuousAt.sub_const 1).div_const 3
  · exact hleft 1
  · exact hleft 2
  · exact ((hc 3).fst.continuousAt.sub_const 1).div_const 3

theorem receiverSharpLimitDet_continuous (u : ℝ) (i : Fin 8) :
    ContinuousAt (fun t : ℝ × ℝ => receiverDet u t.1 (t.1*t.2) i) (0,0) := by
  have h (j : Fin 3) := sharpVertexCoordContinuous u (receiverFaces i j)
  exact ((((h 1).sub (h 0)).fst.mul ((h 2).sub (h 0)).snd).sub
    (((h 1).sub (h 0)).snd.mul ((h 2).sub (h 0)).fst)).continuousAt

theorem receiverSharp_regularGradient_continuous (u : ℝ) (i : Fin 8)
    (hd : receiverDet u 0 0 i ≠ 0) (a : Fin 2) :
    ContinuousAt (fun t : ℝ × ℝ =>
      receiverSharpMaterialGradient (receiverSharpLimitParameters u t) i a) (0,0) := by
  have hc := receiverMaterialCell_coordinate_continuous u i
  have hw (j : Fin 3) := receiverSharpLimitValue_continuous u (receiverFaces i j)
  have hdet := receiverSharpLimitDet_continuous u i
  fin_cases a
  · change ContinuousAt (fun t : ℝ × ℝ =>
      ((receiverSharpVertexValue (receiverSharpLimitParameters u t) (receiverMaterialLabel (receiverFaces i 1))-
        receiverSharpVertexValue (receiverSharpLimitParameters u t) (receiverMaterialLabel (receiverFaces i 0)))*
       (receiverMaterialCell (receiverSharpLimitParameters u t) i 2 1-
        receiverMaterialCell (receiverSharpLimitParameters u t) i 0 1)-
       (receiverSharpVertexValue (receiverSharpLimitParameters u t) (receiverMaterialLabel (receiverFaces i 2))-
        receiverSharpVertexValue (receiverSharpLimitParameters u t) (receiverMaterialLabel (receiverFaces i 0)))*
       (receiverMaterialCell (receiverSharpLimitParameters u t) i 1 1-
        receiverMaterialCell (receiverSharpLimitParameters u t) i 0 1))/
        receiverDet u t.1 (t.1*t.2) i) (0,0)
    exact ((((hw 1).sub (hw 0)).mul ((hc 2 1).sub (hc 0 1))).sub
      (((hw 2).sub (hw 0)).mul ((hc 1 1).sub (hc 0 1)))).div hdet (by simpa using hd)
  · change ContinuousAt (fun t : ℝ × ℝ =>
      ((receiverMaterialCell (receiverSharpLimitParameters u t) i 1 0-
        receiverMaterialCell (receiverSharpLimitParameters u t) i 0 0)*
       (receiverSharpVertexValue (receiverSharpLimitParameters u t) (receiverMaterialLabel (receiverFaces i 2))-
        receiverSharpVertexValue (receiverSharpLimitParameters u t) (receiverMaterialLabel (receiverFaces i 0)))-
       (receiverMaterialCell (receiverSharpLimitParameters u t) i 2 0-
        receiverMaterialCell (receiverSharpLimitParameters u t) i 0 0)*
       (receiverSharpVertexValue (receiverSharpLimitParameters u t) (receiverMaterialLabel (receiverFaces i 1))-
        receiverSharpVertexValue (receiverSharpLimitParameters u t) (receiverMaterialLabel (receiverFaces i 0))))/
        receiverDet u t.1 (t.1*t.2) i) (0,0)
    exact ((((hc 1 0).sub (hc 0 0)).mul ((hw 2).sub (hw 0))).sub
      (((hc 2 0).sub (hc 0 0)).mul ((hw 1).sub (hw 0)))).div hdet (by simpa using hd)

theorem receiverSharpDet_zero (u : ℝ) (i : Fin 8) :
    receiverDet u 0 0 i=![0,s u,u*s u,0,0,2*s u,0,0] i := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := receiverDet_zeroGap u 0
  obtain ⟨h6,h7⟩ := receiverDet_gapFaces u 0 0
  fin_cases i
  · change receiverDet u 0 0 0=0
    rw [h0]
    ring
  · change receiverDet u 0 0 1=s u
    rw [h1]
    unfold s
    ring
  · change receiverDet u 0 0 2=u*s u
    rw [h2]
    unfold s
    ring
  · change receiverDet u 0 0 3=0
    rw [h3]
    ring
  · change receiverDet u 0 0 4=0
    rw [h4]
    ring
  · change receiverDet u 0 0 5=2*s u
    rw [h5]
    unfold s
    ring
  · change receiverDet u 0 0 6=0
    rw [h6]
    ring
  · change receiverDet u 0 0 7=0
    rw [h7]
    ring

theorem receiverSharpGradientExtension_continuous {u : ℝ} (hu : 0 < u)
    (hu' : u < 1/8) (i : Fin 8) (a : Fin 2) :
    ContinuousAt (fun t : ℝ × ℝ => receiverSharpGradientExtension u t i a) (0,0) := by
  have hs : 0 < s u := by unfold s; linarith
  have hregular (j : Fin 8) (hj : j=1 ∨ j=2 ∨ j=5) : receiverDet u 0 0 j ≠ 0 := by
    rw [receiverSharpDet_zero]
    rcases hj with rfl|rfl|rfl
    · exact hs.ne'
    · exact (mul_pos hu hs).ne'
    · exact (mul_pos (by norm_num : (0:ℝ) < 2) hs).ne'
  have hleft : ContinuousAt (fun t : ℝ × ℝ => stripPoint 0 (t.1/(2+t.1)) a) (0,0) := by
    fin_cases a
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ => (0:ℝ)) (0,0))
    · change ContinuousAt (fun t : ℝ × ℝ => t.1/(2+t.1)) (0,0)
      exact continuousAt_fst.div (continuousAt_const.add continuousAt_fst) (by norm_num)
  have hcontact : ContinuousAt (fun _ : ℝ × ℝ => stripPoint (1/3) 0 a) (0,0) := continuousAt_const
  fin_cases i
  · have hx : ContinuousAt (fun t : ℝ × ℝ =>
        (2*t.1^2*u*t.2-12*t.1^2*t.2+6*t.1+3*t.1*u*t.2-6*t.1*t.2+6-2*u*t.2+6*t.2)/
          (3*receiverCornerDenominator u t.1 t.2)) (0,0) := by
      apply ContinuousAt.div
      · fun_prop
      · unfold receiverCornerDenominator
        fun_prop
      · norm_num [receiverCornerDenominator]
    have hy : ContinuousAt (fun t : ℝ × ℝ =>
        2*(t.1+1)*(2*t.1*u*t.2-6*t.1*t.2+3-u*t.2+3*t.2)/
          (3*receiverCornerDenominator u t.1 t.2)) (0,0) := by
      apply ContinuousAt.div
      · fun_prop
      · unfold receiverCornerDenominator
        fun_prop
      · norm_num [receiverCornerDenominator]
    fin_cases a
    · exact hx
    · exact hy
  · exact receiverSharp_regularGradient_continuous u 1 (hregular 1 (by simp)) a
  · exact receiverSharp_regularGradient_continuous u 2 (hregular 2 (by simp)) a
  · exact hleft
  · exact hleft
  · exact receiverSharp_regularGradient_continuous u 5 (hregular 5 (by simp)) a
  · exact hcontact
  · exact hcontact

theorem receiverSharpEnergyExtension_continuous {u : ℝ} (hu : 0 < u) (hu' : u < 1/8) :
    ContinuousAt (receiverSharpEnergyExtension u) (0,0) := by
  unfold ContinuousAt receiverSharpEnergyExtension
  apply tendsto_finsetSum
  intro i hi
  exact ((receiverSharpLimitDet_continuous u i).abs.div_const 2).mul
    (((receiverSharpGradientExtension_continuous hu hu' i 0).pow 2).add
      ((receiverSharpGradientExtension_continuous hu hu' i 1).pow 2))

theorem receiverSharpGradientExtension_zero {u : ℝ} (hu : 0 < u)
    (hu' : u < 1/8) (i : Fin 8) :
    receiverSharpGradientExtension u (0,0) i=
      ![stripPoint (1/2) (1/2),stripPoint 0 (-1),stripPoint (-(s u)/u) 0,
        stripPoint 0 0,stripPoint 0 0,stripPoint 0 0,
        stripPoint (1/3) 0,stripPoint (1/3) 0] i := by
  let p := receiverSharpLimitParameters u (0,0)
  have hs : 0 < s u := by unfold s; linarith
  have hdet (i : Fin 8) (hi : i = 1 ∨ i = 2 ∨ i = 5) : receiverDet p.u p.eta p.zeta i ≠ 0 := by
    change receiverDet u 0 (0*0) i ≠ 0
    rw [zero_mul,receiverSharpDet_zero]
    rcases hi with rfl|rfl|rfl
    · exact hs.ne'
    · exact (mul_pos hu hs).ne'
    · exact (mul_pos (by norm_num : (0:ℝ) < 2) hs).ne'
  have hchild (j : Fin 4) : receiverChild u 0 (0*0) j=parent u j := by
    simp [receiverChild,receiverUnshrunk]
  fin_cases i
  · change stripPoint
        ((2*0^2*u*0-12*0^2*0+6*0+3*0*u*0-6*0*0+6-2*u*0+6*0)/
          (3*receiverCornerDenominator u 0 0))
        ((2*(0+1)*(2*0*u*0-6*0*0+3-u*0+3*0))/
          (3*receiverCornerDenominator u 0 0)) = stripPoint (1/2) (1/2)
    norm_num [receiverCornerDenominator]
  · apply sharpGradientOfValues p 1 (hdet 1 (by simp)) (0) (-1) 0
    intro j
    fin_cases j
    · change 0*(1/2)=(0)*(receiverOuter 0 3).1+(-1)*(receiverOuter 0 3).2+0
      simp only [outer_coord3]
      ring
    · change 0*0=(0)*(receiverOuter 0 0).1+(-1)*(receiverOuter 0 0).2+0
      simp only [outer_coord0]
      ring
    · change ((receiverChild u 0 (0*0) 3).1-1)/3=(0)*(receiverChild u 0 (0*0) 3).1+(-1)*(receiverChild u 0 (0*0) 3).2+0
      simp only [hchild,parent_coord3,s]
      ring
  · apply sharpGradientOfValues p 2 (hdet 2 (by simp)) (-(s u)/u) (0) 0
    intro j
    fin_cases j
    · change 0*(1/2)=(-(s u)/u)*(receiverOuter 0 3).1+(0)*(receiverOuter 0 3).2+0
      simp only [outer_coord3]
      ring
    · change ((receiverChild u 0 (0*0) 3).1-1)/3=(-(s u)/u)*(receiverChild u 0 (0*0) 3).1+(0)*(receiverChild u 0 (0*0) 3).2+0
      simp only [hchild,parent_coord3,s]
      field_simp [hu.ne'] <;> ring
    · change receiverLeftTrialValue 0 (receiverChild u 0 (0*0) 2).2=(-(s u)/u)*(receiverChild u 0 (0*0) 2).1+(0)*(receiverChild u 0 (0*0) 2).2+0
      simp only [hchild,parent_coord2,receiverLeftTrialValue]
      ring
  · change stripPoint 0 ((0:ℝ)/(2+0))=stripPoint 0 0
    rw [zero_div]
  · change stripPoint 0 ((0:ℝ)/(2+0))=stripPoint 0 0
    rw [zero_div]
  · apply sharpGradientOfValues p 5 (hdet 5 (by simp)) (0) (0) 0
    intro j
    fin_cases j
    · change ((receiverChild u 0 (0*0) 0).1-1)/3=(0)*(receiverChild u 0 (0*0) 0).1+(0)*(receiverChild u 0 (0*0) 0).2+0
      simp only [hchild,parent_coord0]
      ring
    · change 0*1=(0)*(receiverOuter 0 2).1+(0)*(receiverOuter 0 2).2+0
      simp only [outer_coord2]
      ring
    · change receiverLeftTrialValue 0 (receiverChild u 0 (0*0) 1).2=(0)*(receiverChild u 0 (0*0) 1).1+(0)*(receiverChild u 0 (0*0) 1).2+0
      simp only [hchild,parent_coord1,receiverLeftTrialValue]
      ring
  · rfl
  · rfl

theorem receiverSharpEnergyExtension_zero {u : ℝ} (hu : 0 < u) (hu' : u < 1/8) :
    receiverSharpEnergyExtension u (0,0)=s u/2+(s u)^3/(2*u) := by
  have hs : 0 < s u := by unfold s; linarith
  simp only [receiverSharpEnergyExtension,zero_mul,
    receiverSharpDet_zero,receiverSharpGradientExtension_zero hu hu']
  norm_num [Fin.sum_univ_succ,receiverStripPoint_x,receiverStripPoint_y,abs_of_pos hs,
    abs_of_pos (mul_pos hu hs),abs_of_pos (mul_pos (by norm_num : (0 : ℝ)<2) hs)]
  field_simp [hu.ne']

theorem receiverSharpEnergyExtension_scaled_zero_lt_one {u : ℝ}
    (hu : 0 < u) (hu' : u < 1/8) :
    u*receiverSharpEnergyExtension u (0,0) < 1 := by
  rw [receiverSharpEnergyExtension_zero hu hu']
  have hs : 0 ≤ s u := by unfold s; linarith
  have hs1 : s u ≤ 1 := by unfold s; linarith
  have hc : (s u)^3 ≤ 1 := by simpa using pow_le_pow_left₀ hs hs1 3
  have hp : u*s u ≤ u := by simpa using mul_le_mul_of_nonneg_left hs1 hu.le
  have he : u*(s u/2+(s u)^3/(2*u))=u*s u/2+(s u)^3/2 := by
    field_simp [hu.ne']
  rw [he]
  nlinarith

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem receiverSharpMaterialEnergy_extension (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverSharpMaterialEnergy p=
      receiverSharpEnergyExtension p.u (p.eta,p.zeta/p.eta) := by
  have hz : p.eta*(p.zeta/p.eta)=p.zeta := by field_simp [hp.eta_pos.ne']
  have hd (i : Fin 8) : receiverDet p.u p.eta (p.eta*(p.zeta/p.eta)) i ≠ 0 := by
    rw [hz,← receiverMaterialCell_det p i]
    exact receiverMaterialCell_det_ne_zero hsg i
  have hgrad (i : Fin 8) := receiverSharpMaterialGradient_extension
    p.u p.eta (p.zeta/p.eta) hp.eta_pos.ne' (by linarith [hp.eta_pos]) hd i
  have hparams (i : Fin 8) :
      receiverSharpMaterialGradient (receiverSharpLimitParameters p.u (p.eta,p.zeta/p.eta)) i=
        receiverSharpMaterialGradient p i := by
    simp only [receiverSharpMaterialGradient,receiverSharpLimitParameters,
      receiverMaterialCell,receiverSharpVertexValue,hz] <;> rfl
  unfold receiverSharpMaterialEnergy receiverSharpEnergyExtension
  apply Finset.sum_congr rfl
  intro i hi
  have hg := hgrad i
  rw [hparams i] at hg
  rw [hz,hg,← real_inner_self_eq_norm_sq,plane_inner]
  ring

/-- A genuine ordered window for the actual physical bare trial energy.
The final width epsilon is arbitrary inside the admitted FullSigns frame;
its exact similarity factor has already cancelled. -/
theorem receiverSharpTrial_uniform_bare_energy_window (hk : 0 < k)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1/8) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (p : Parameters), p.u=u →
      ∀ (hp : Positive alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.eta < delta → p.zeta/p.eta < delta →
        p.u*matchedEnergy (receiverSharpTrial hk hsg) (receiverSharpTrial hk hsg) < 1 := by
  have hcont := (receiverSharpEnergyExtension_continuous hu hu').const_mul u
  have hsmall : ∀ᶠ t in 𝓝 ((0,0) : ℝ × ℝ), u*receiverSharpEnergyExtension u t < 1 :=
    hcont.eventually (gt_mem_nhds (receiverSharpEnergyExtension_scaled_zero_lt_one hu hu'))
  obtain ⟨delta,hdelta,hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨delta,hdelta,?_⟩
  intro p hpu hp hsg heta hratio
  have hdist : dist (p.eta,p.zeta/p.eta) ((0,0) : ℝ × ℝ) < delta := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [sub_zero,abs_of_pos hp.eta_pos,abs_of_pos (div_pos hp.zeta_pos hp.eta_pos)]
    exact max_lt heta hratio
  have h := hball (show (p.eta,p.zeta/p.eta) ∈ Metric.ball ((0,0) : ℝ × ℝ) delta from hdist)
  rw [receiverSharpTrial_energy_material hk hp hsg,receiverSharpMaterialEnergy_extension hp hsg,hpu]
  exact h

end RitzPk.Completion.Planar
