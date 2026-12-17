import RitzPk.Completion.Planar.SignedGeometry

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace RitzPk.Completion.Planar
open RitzPk.PlanarGeometry

/-- The 118 reduced determinants have only 28 different expressions.
Each is a positive linear combination of the factors below. -/
private theorem fixed_u_positive (α u : ℝ) (ha : 0 < α) (ha' : α < 1/3)
    (hu : 0 < u) (hu' : u < 1/8) (i : FullSignIndex) : 0 < URed α u i := by
  have A : 0 < 1-α := by linarith
  have m : 0 < 1-u := by linarith
  have aa := pow_pos A 2
  have ma := mul_pos m A
  have ua := mul_pos hu A
  have maa := mul_pos m aa
  have uaa := mul_pos hu aa
  have m2 := mul_pos m (show 0 < 2/3-α by linarith)
  have h0 : 0 < ((1:ℝ)/16)*α^2 -((1:ℝ)/8)*α +((1:ℝ)/16) := by linarith only [aa]
  have h1 : 0 < ((1:ℝ)/2)*α^2 -α +((1:ℝ)/2) := by linarith only [aa]
  have h2 : 0 < ((1:ℝ)/3)*u*α -((1:ℝ)/3)*u -((1:ℝ)/3)*α +((1:ℝ)/3) := by linarith only [ma]
  have h3 : 0 < ((1:ℝ)/3)*u*α^2 -((2:ℝ)/3)*u*α +((1:ℝ)/3)*u +((1:ℝ)/6)*α^2 -((1:ℝ)/3)*α +((1:ℝ)/6) := by linarith only [aa,uaa]
  have h4 : 0 < ((1:ℝ)/4)*u*α^2 -((1:ℝ)/2)*u*α +((1:ℝ)/4)*u +((7:ℝ)/8)*α^2 -((7:ℝ)/4)*α +((7:ℝ)/8) := by linarith only [aa,uaa]
  have h5 : 0 < ((1:ℝ)/4)*α^2 -((1:ℝ)/2)*α +((1:ℝ)/4) := by linarith only [aa]
  have h6 : 0 < ((1:ℝ)/6)*u*α -((1:ℝ)/6)*u -((2:ℝ)/3)*α +((2:ℝ)/3) := by linarith only [ma,A]
  have h7 : 0 < ((1:ℝ)/6)*u*α^2 -((1:ℝ)/3)*u*α +((1:ℝ)/6)*u +((1:ℝ)/3)*α^2 -((2:ℝ)/3)*α +((1:ℝ)/3) := by linarith only [aa,uaa]
  have h8 : 0 < ((1:ℝ)/8)*α^2 -((1:ℝ)/4)*α +((1:ℝ)/8) := by linarith only [aa]
  have h9 : 0 < ((2:ℝ)/3)*u*α -((2:ℝ)/3)*u -((2:ℝ)/3)*α +((2:ℝ)/3) := by linarith only [ma]
  have h10 : 0 < ((3:ℝ)/8)*α^2 -((3:ℝ)/4)*α +((3:ℝ)/8) := by linarith only [aa]
  have h11 : 0 < ((9:ℝ)/8)*α^2 -((9:ℝ)/4)*α +((9:ℝ)/8) := by linarith only [aa]
  have h12 : 0 < (1:ℝ) := by norm_num
  have h13 : 0 < -((1:ℝ)/2)*u*α^2 +u*α -((1:ℝ)/2)*u +((7:ℝ)/8)*α^2 -((7:ℝ)/4)*α +((7:ℝ)/8) := by linarith only [maa,aa]
  have h14 : 0 < -((1:ℝ)/2)*α +((1:ℝ)/2) := by linarith only [A]
  have h15 : 0 < -((1:ℝ)/24)*u*α^2 +((1:ℝ)/12)*u*α -((1:ℝ)/24)*u +((1:ℝ)/24)*α^2 -((1:ℝ)/12)*α +((1:ℝ)/24) := by linarith only [maa]
  have h16 : 0 < -((1:ℝ)/3)*u +((1:ℝ)/3) := by linarith only [m]
  have h17 : 0 < -((1:ℝ)/3)*u*α +((1:ℝ)/3)*u -((2:ℝ)/3)*α +((2:ℝ)/3) := by linarith only [ua,A]
  have h18 : 0 < -((1:ℝ)/3)*u*α^2 +((2:ℝ)/3)*u*α -((1:ℝ)/3)*u +((1:ℝ)/3)*α^2 -((2:ℝ)/3)*α +((1:ℝ)/3) := by linarith only [maa]
  have h19 : 0 < -((1:ℝ)/4)*α +((1:ℝ)/4) := by linarith only [A]
  have h20 : 0 < -((1:ℝ)/6)*u*α +((1:ℝ)/6)*u -((1:ℝ)/3)*α +((1:ℝ)/3) := by linarith only [ua,A]
  have h21 : 0 < -((1:ℝ)/6)*u*α +((1:ℝ)/6)*u -((5:ℝ)/6)*α +((5:ℝ)/6) := by linarith only [ua,A]
  have h22 : 0 < -((1:ℝ)/6)*u*α^2 +((1:ℝ)/3)*u*α -((1:ℝ)/6)*u +((1:ℝ)/6)*α^2 -((1:ℝ)/3)*α +((1:ℝ)/6) := by linarith only [maa]
  have h23 : 0 < -((2:ℝ)/3)*u +((2:ℝ)/3) := by linarith only [m]
  have h24 : 0 < -((3:ℝ)/4)*α +((3:ℝ)/4) := by linarith only [A]
  have h25 : 0 < -α +(1:ℝ) := by linarith only [A]
  have h26 : 0 < u*α -((2:ℝ)/3)*u -α +((2:ℝ)/3) := by linarith only [m2]
  have h27 : 0 < α := by linarith only [ha]
  fin_cases i
  · exact h23
  · exact h27
  · exact h23
  · exact h12
  · exact h12
  · exact h16
  · exact h26
  · exact h26
  · exact h26
  · exact h12
  · exact h23
  · exact h16
  · exact h16
  · exact h16
  · exact h16
  · exact h16
  · exact h16
  · exact h12
  · exact h12
  · exact h25
  · exact h23
  · exact h27
  · exact h12
  · exact h23
  · exact h12
  · exact h12
  · exact h12
  · exact h12
  · exact h12
  · exact h12
  · exact h25
  · exact h25
  · exact h25
  · exact h25
  · exact h25
  · exact h12
  · exact h25
  · exact h25
  · exact h14
  · exact h25
  · exact h12
  · exact h25
  · exact h12
  · exact h14
  · exact h14
  · exact h24
  · exact h2
  · exact h20
  · exact h2
  · exact h1
  · exact h1
  · exact h18
  · exact h7
  · exact h25
  · exact h1
  · exact h1
  · exact h13
  · exact h4
  · exact h1
  · exact h5
  · exact h18
  · exact h7
  · exact h18
  · exact h18
  · exact h7
  · exact h18
  · exact h10
  · exact h18
  · exact h7
  · exact h23
  · exact h12
  · exact h12
  · exact h25
  · exact h14
  · exact h25
  · exact h17
  · exact h6
  · exact h9
  · exact h25
  · exact h25
  · exact h25
  · exact h25
  · exact h25
  · exact h12
  · exact h23
  · exact h12
  · exact h12
  · exact h12
  · exact h12
  · exact h21
  · exact h12
  · exact h14
  · exact h14
  · exact h19
  · exact h2
  · exact h20
  · exact h2
  · exact h25
  · exact h5
  · exact h3
  · exact h22
  · exact h22
  · exact h0
  · exact h1
  · exact h0
  · exact h15
  · exact h18
  · exact h22
  · exact h8
  · exact h22
  · exact h11
  · exact h3
  · exact h22
  · exact h5
  · exact h8
  · exact h15
  · exact h18
  · exact h1

/-- The later thresholds are chosen after fixing both the center and u,
and work for every smaller positive value of the next parameter. -/
theorem full_sign_parameters_fixed_u (alpha u : ℝ) (ha : 0 < alpha) (ha' : alpha < 1/3)
    (hu : 0 < u) (hu' : u < 1/8) :
    ∃ H > 0, ∀ eta, 0 < eta → eta < H →
      ∃ Z > 0, ∀ zeta, 0 < zeta → zeta < Z →
        ∃ B > 0, ∀ epsilon, 0 < epsilon → epsilon < B →
          Positive alpha ⟨u,eta,zeta,epsilon⟩ ∧ FullSigns alpha u eta zeta epsilon := by
  have hH0 (i : FullSignIndex) : 0 < HRed alpha u 0 i := by
    rw [full_u_factor]
    exact mul_pos (pow_pos hu _) (fixed_u_positive alpha u ha ha' hu hu' i)
  obtain ⟨H,hH,heta⟩ := finite_positive_near_zero
    (fun (i : FullSignIndex) eta => HRed alpha u eta i) (HRed_continuous alpha u) hH0
  refine ⟨min H (1/100),by positivity,?_⟩
  intro eta he heH
  have he' := lt_of_lt_of_le heH (min_le_right _ _)
  have hZ0 (i : FullSignIndex) : 0 < ZRed alpha u eta 0 i := by
    rw [full_h_factor]
    exact mul_pos (pow_pos he _) (heta eta he (heH.trans_le (min_le_left _ _)) i)
  obtain ⟨Z,hZ,hzeta⟩ := finite_positive_near_zero
    (fun (i : FullSignIndex) zeta => ZRed alpha u eta zeta i) (ZRed_continuous alpha u eta) hZ0
  refine ⟨min Z 1,by positivity,?_⟩
  intro zeta hz hzZ
  have hB0 (i : FullSignIndex) : 0 < ERed alpha u eta zeta 0 i := by
    rw [full_z_factor]
    exact mul_pos (pow_pos hz _) (hzeta zeta hz (hzZ.trans_le (min_le_left _ _)) i)
  obtain ⟨B,hB,hepsilon⟩ := finite_positive_near_zero
    (fun (i : FullSignIndex) epsilon => ERed alpha u eta zeta epsilon i)
    (ERed_continuous alpha u eta zeta) hB0
  refine ⟨min B 1,by positivity,?_⟩
  intro epsilon ht htB
  constructor
  · refine ⟨ha,by linarith,hu,hu',he,he',hz,hzZ.trans_le (min_le_right _ _),
      ht,htB.trans_le (min_le_right _ _),?_⟩
    change 0 < 2/3-alpha-2/3*(1-alpha)*eta
    linarith only [ha',he',mul_pos ha he]
  intro i
  rw [fullDet_factor]
  exact mul_pos (pow_pos ht _) (hepsilon epsilon ht (htB.trans_le (min_le_left _ _)) i)

end RitzPk.Completion.Planar
