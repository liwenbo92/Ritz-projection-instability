import RitzPk.FlowV9Pieces
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

open Completion Completion.Geometry
variable (B : GaugeLevel A)

open Presentation AffineExpressions
variable {N q : ℕ}
theorem centered [NeZero N] (hd : 0 < d) (G : E N → E d) (hg : ContDiff ℝ 1 G)
    (ε : ℝ≥0) (he : 0 < ε) :
    ∃ P : Family N d, LipschitzOnWith ε (G - val P) (cube N) ∧ (G - val P) 0 = 0 := by
  obtain ⟨P,hP⟩ := vector_approx hd (affine_extension N) G hg ε he
  let c := (G - val P) 0
  let Q : Family N d := fun i => .add (P i) (.leaf ⟨0,c i⟩)
  have h (x : E N) : (G - val Q) x = (G - val P) x - c := by
    ext i
    simp [Pi.sub_apply,Q,val_apply,Expr.eval,Form.eval,sub_add_eq_sub_sub]
  refine ⟨Q,LipschitzOnWith.of_dist_le_mul ?_,by rw [h]; exact sub_self _⟩
  intro x hx y hy
  rw [h,h,dist_sub_right]
  exact hP.dist_le_mul x hx y hy

theorem flatten_small (D : Data Ω q N) (hd : 0 < d) (hq : 1 ≤ q)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : D.Flattening, (∀ x, ‖A.F.symm x - x‖ ≤ δ) ∧
      ∀ x y, dist (A.F.symm x-x) (A.F.symm y-y) ≤ δ * dist x y := by
  letI : NeZero d := ⟨hd.ne'⟩
  letI : NeZero N := ⟨(D.labels_pos hd).ne'⟩
  obtain ⟨G,hG,hβ⟩ := D.smooth_trace hq
  obtain ⟨M,_,hM⟩ := D.inverse_bound
  obtain ⟨C,_,hC⟩ := LabelExtension.extend_unit d
  let V := N * (C * (2*M))

  obtain ⟨η,hη,hM',hV'⟩ := tolerance M V
  let b := 1 + max (diam (cube N)) (2*(V:ℝ))
  have hb : 0 < b := by unfold b; positivity
  let ε := min η (⟨δ/b,(div_pos hδ hb).le⟩ : ℝ≥0)
  have hε : 0 < ε := lt_min hη (show 0 < δ/b from div_pos hδ hb)
  have hεb : (ε:ℝ)*b ≤ δ := (le_div_iff₀ hb).mp (show (ε:ℝ) ≤ δ/b from min_le_right _ _)
  have heM := (mul_le_mul_of_nonneg_right (show ε ≤ η from min_le_left _ _) zero_le).trans hM'
  have heV := (mul_le_mul_of_nonneg_right (show ε ≤ η from min_le_left _ _) zero_le).trans hV'
  obtain ⟨P,hP,h0⟩ := centered hd G hG ε hε
  have hlow : ∀ x ∈ carrier D.facets, ∀ y ∈ carrier D.facets, dist x y ≤ M * dist (G x) (G y) := by
    intro x hx y hy
    rw [hβ hx,hβ hy]
    exact hM x hx y hy
  obtain ⟨L,hL,hV,hu⟩ := inverse_labels (C := C) hC
    (Presentation.absorb hlow (hP.mono (carrier_cube D.facets)) heM)
  obtain ⟨Q,hQ⟩ := family_comp L P
  obtain ⟨T,hT,hbr⟩ := branch_tests L P Q
  have hdisp : LipschitzWith (ε * V) ((G - val P) ∘ val L) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_mul,mul_assoc]
    exact (hP.dist_le_mul _ (hu x) _ (hu y)).trans
      (mul_le_mul_of_nonneg_left (hV.dist_le_mul x y) (NNReal.coe_nonneg _))
  obtain ⟨F,hF,hfw,hbw⟩ := Collar.exists_halfLipschitz_ambientHomeomorph (hdisp.weaken heV)

  let W := (G - val P) ∘ val L
  have eqn (x) : F.symm x - x = -W (F.symm x) := by
    have h : F.symm x + W (F.symm x) = x := (hF _).symm.trans (F.apply_symm_apply x)
    calc
      _ = F.symm x - (F.symm x + W (F.symm x)) := congrArg (F.symm x - ·) h.symm
      _ = _ := by abel
  refine ⟨⟨G,hG,hβ,P,L,Q,hL,hQ,T,hT,hbr,F,?_,hfw,hbw⟩,?_,?_⟩
  · intro x
    rw [hQ]; exact hF x
  · intro x
    change ‖F.symm x - x‖ ≤ δ
    rw [eqn,norm_neg]
    have hc : (0 : E N) ∈ cube N := by intro i; simp
    have a := hP.dist_le_mul _ (hu (F.symm x)) 0 hc
    rw [h0,dist_zero_right] at a
    exact a.trans ((mul_le_mul_of_nonneg_left
      ((dist_le_diam_of_mem (cube_bounded N) (hu _) hc).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one))) ε.coe_nonneg).trans hεb)
  intro x y
  change dist (F.symm x - x) (F.symm y - y) ≤ _
  rw [eqn,eqn,dist_neg_neg]
  have h := (hdisp.comp hbw).dist_le_mul x y
  rw [NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_ofNat] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [mul_assoc,mul_comm (V:ℝ)]
  exact (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans
    (le_add_of_nonneg_left zero_le_one)) ε.coe_nonneg).trans hεb
end RitzPk.FitV9.Tube
end
