import RitzPk.Seeds.PlanarGeometry

noncomputable section
set_option autoImplicit false
namespace RitzPk.PlanarGeometry
open Filter Set
open scoped Topology BigOperators

def frameDet (α u η ζ ε : ℝ) (i : Fin 18) : ℝ :=
  orient (frameVertices α u η ζ ε (frameFaces i 0))
    (frameVertices α u η ζ ε (frameFaces i 1))
    (frameVertices α u η ζ ε (frameFaces i 2))

/-- The retained band cells, in their actual incidence order. -/
theorem frameDet_band (α u η ζ ε : ℝ) :
    frameDet α u η ζ ε 0 = ε * starDet α u η 0 ∧
    frameDet α u η ζ ε 1 = ε*(1-ε)*starDet α u η 0 ∧
    frameDet α u η ζ ε 2 = ε*starDet α u η 1 ∧
    frameDet α u η ζ ε 3 = ε*(1-ε)/2*starDet α u η 1 ∧
    frameDet α u η ζ ε 4 = ε*((1-ε)/2-ε*cutWeight α η)*starDet α u η 1 ∧
    frameDet α u η ζ ε 5 = ε/2*starDet α u η 2 ∧
    frameDet α u η ζ ε 6 = ε*(1/2-ε*cutWeight α η)*starDet α u η 2 ∧
    frameDet α u η ζ ε 7 = ε*(1-ε)*starDet α u η 2 ∧
    frameDet α u η ζ ε 8 = ε*starDet α u η 3 ∧
    frameDet α u η ζ ε 9 = ε*(1-ε)*starDet α u η 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change orient (parent u 0) (parent u 1) (centralChild α u η ε 0) =
      ε * det (parent u 0-center α u η) (parent u 1-parent u 0)
    simp only [orient, det, centralChild, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (parent u 1) (centralChild α u η ε 1) (centralChild α u η ε 0) =
      ε*(1-ε)*det (parent u 0-center α u η) (parent u 1-parent u 0)
    simp only [orient, det, centralChild, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (parent u 1) (parent u 2) (centralChild α u η ε 1) =
      ε*det (parent u 1-center α u η) (parent u 2-parent u 1)
    simp only [orient, det, centralChild, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (centralChild α u η ε 2) (centralChild α u η ε 1) (cutMinus α u η ε) =
      ε*(1-ε)/2*det (parent u 1-center α u η) (parent u 2-parent u 1)
    simp only [orient, det, centralChild, cutMinus, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (centralChild α u η ε 1) (parent u 2) (cutMinus α u η ε) =
      ε*((1-ε)/2-ε*cutWeight α η)*det (parent u 1-center α u η) (parent u 2-parent u 1)
    simp only [orient, det, centralChild, cutMinus, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (parent u 2) (parent u 3) (cutPlus α u η ε) =
      ε/2*det (parent u 2-center α u η) (parent u 3-parent u 2)
    simp only [orient, det, centralChild, cutPlus, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (parent u 3) (centralChild α u η ε 2) (cutPlus α u η ε) =
      ε*(1/2-ε*cutWeight α η)*det (parent u 2-center α u η) (parent u 3-parent u 2)
    simp only [orient, det, centralChild, cutPlus, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (parent u 3) (centralChild α u η ε 3) (centralChild α u η ε 2) =
      ε*(1-ε)*det (parent u 2-center α u η) (parent u 3-parent u 2)
    simp only [orient, det, centralChild, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (parent u 3) (parent u 0) (centralChild α u η ε 3) =
      ε*det (parent u 3-center α u η) (parent u 0-parent u 3)
    simp only [orient, det, centralChild, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (parent u 0) (centralChild α u η ε 0) (centralChild α u η ε 3) =
      ε*(1-ε)*det (parent u 3-center α u η) (parent u 0-parent u 3)
    simp only [orient, det, centralChild, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring

/-- The placement has positive signed area factor, including its rotation. -/
theorem orient_placement (α u η ε : ℝ) (a b c : Point) :
    orient (placement α u η ε a) (placement α u η ε b) (placement α u η ε c) =
      (ε^2*u^2*(1-α)^2/2)*orient a b c := by
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩; rcases c with ⟨c₀,c₁⟩
  simp only [placement, receiverJ, orient, det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
  ring

/-- Receiver triangles are not new unrelated triples: the eight literal
faces are the placed receiver faces in their original order. -/
theorem frameDet_receiver (α u η ζ ε : ℝ) (i : Fin 8) :
    frameDet α u η ζ ε ⟨10+i.val,by omega⟩ =
      (ε^2*u^2*(1-α)^2/2)*receiverDet u η ζ i := by
  obtain ⟨h0,h1,h2,h3⟩ := receiver_placement_vertices α u η ε
  fin_cases i
  · simpa only [h1, h2] using!
      orient_placement α u η ε (receiverChild u η ζ 0) (receiverOuter η 1) (receiverOuter η 2)
  · simpa only [h3, h0] using!
      orient_placement α u η ε (receiverOuter η 3) (receiverOuter η 0) (receiverChild u η ζ 3)
  · simpa only [h3] using!
      orient_placement α u η ε (receiverOuter η 3) (receiverChild u η ζ 3) (receiverChild u η ζ 2)
  · simpa only [h2, h3] using!
      orient_placement α u η ε (receiverOuter η 2) (receiverOuter η 3) (receiverChild u η ζ 2)
  · simpa only [h2] using!
      orient_placement α u η ε (receiverOuter η 2) (receiverChild u η ζ 2) (receiverChild u η ζ 1)
  · simpa only [h2] using!
      orient_placement α u η ε (receiverChild u η ζ 0) (receiverOuter η 2) (receiverChild u η ζ 1)
  · simpa only [h0] using!
      orient_placement α u η ε (receiverOuter η 0) (receiverChild u η ζ 0) (receiverChild u η ζ 3)
  · simpa only [h0, h1] using!
      orient_placement α u η ε (receiverOuter η 0) (receiverOuter η 1) (receiverChild u η ζ 0)

/-- Continuity is used only for the six determinants positive at zero gap.
The other two use their exact positive-gap formulas. -/
theorem receiverDet_continuous (u η : ℝ) (i : Fin 8) :
    Continuous (receiverDet u η · i) := by
  have hv (j : Fin 8) : Continuous (fun ζ => receiverVertices u η ζ j) := by
    fin_cases j
    · exact continuous_const (y := receiverOuter η 0)
    · exact continuous_const (y := receiverOuter η 1)
    · exact continuous_const (y := receiverOuter η 2)
    · exact continuous_const (y := receiverOuter η 3)
    · change Continuous (fun ζ => receiverChild u η ζ 0)
      unfold receiverChild
      fun_prop
    · change Continuous (fun ζ => receiverChild u η ζ 1)
      unfold receiverChild
      fun_prop
    · change Continuous (fun ζ => receiverChild u η ζ 2)
      unfold receiverChild
      fun_prop
    · change Continuous (fun ζ => receiverChild u η ζ 3)
      unfold receiverChild
      fun_prop
  have h0 := hv (receiverFaces i 0)
  have h1 := hv (receiverFaces i 1)
  have h2 := hv (receiverFaces i 2)
  exact ((h1.sub h0).fst.mul (h2.sub h0).snd).sub ((h1.sub h0).snd.mul (h2.sub h0).fst)

theorem receiver_gap_eventually_positive (u η : ℝ) (hu : 0 < u) (hu' : u < 1/8)
    (hη : 0 < η) (hη' : η < 1/100) :
    ∃ δ > (0:ℝ), ∀ ζ, 0 < ζ → ζ < δ → ∀ i : Fin 8, 0 < receiverDet u η ζ i := by
  let U : Set ℝ := ⋂ i : Fin 6, {ζ | 0 < receiverDet u η ζ ⟨i.val,by omega⟩}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (receiverDet_continuous u η ⟨i.val,by omega⟩)
  have h0 : (0:ℝ) ∈ U := mem_iInter.mpr (receiverDet_zeroGap_positive u η hu hu' hη hη')
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨min r 1,lt_min hr zero_lt_one,?_⟩
  intro ζ hζ hζδ i
  have hζr := hζδ.trans_le (min_le_left r 1)
  have hζ1 := hζδ.trans_le (min_le_right r 1)
  have hmem : ζ ∈ U := hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hζ] using hζr)
  obtain ⟨h6,h7⟩ := receiver_gap_positive u η ζ hu (by linarith) hη (by linarith) hζ hζ1
  by_cases hi : i.val < 6
  · exact mem_iInter.mp hmem ⟨i.val,hi⟩
  · have hi' : i = 6 ∨ i = 7 := by omega
    rcases hi' with rfl | rfl <;> assumption

/-- η is chosen with the actual star restriction; positive ζ may then
be arbitrarily small. Every positive ε below its separate threshold
works simultaneously on the ten retained band and eight receiver cells. -/
theorem all_frameDet_positive (α u η ζ ε : ℝ)
    (ha : 0 < α) (ha' : α < 2/3) (hu : 0 < u) (hu' : u < 1/8)
    (hη : 0 < η) (hη' : η < 1/100)
    (hstar : 0 < 2/3-α-(2/3)*(1-α)*η)
    (hr : ∀ i : Fin 8, 0 < receiverDet u η ζ i)
    (hε : 0 < ε) (hε' : ε < 1/4) : ∀ i, 0 < frameDet α u η ζ ε i := by
  have hs := star_positive α u η ha ha' hu hu' hη (by linarith) hstar
  have hs0 := hs (0:Fin 4)
  have hs1 := hs (1:Fin 4)
  have hs2 := hs (2:Fin 4)
  have hs3 := hs (3:Fin 4)
  have hα0 : 0 < 1-α := by linarith
  have hcut : 0 < cutWeight α η := by unfold cutWeight; positivity
  have hcut' : cutWeight α η < 1 := by
    unfold cutWeight
    nlinarith [mul_nonneg ha.le hη.le]
  have hεl : ε*cutWeight α η < ε := by nlinarith [mul_pos hε (sub_pos.mpr hcut')]
  have hcut1 : 0 < 1/2-ε*cutWeight α η := by linarith
  have hcut2 : 0 < (1-ε)/2-ε*cutWeight α η := by linarith
  have hε1 : 0 < 1-ε := by linarith
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := frameDet_band α u η ζ ε
  have hα1 : 0 < 1-α := by linarith
  have harea : 0 < ε^2*u^2*(1-α)^2/2 := by positivity
  intro i
  fin_cases i
  · change 0 < frameDet α u η ζ ε 0
    rw [h0]; positivity
  · change 0 < frameDet α u η ζ ε 1
    rw [h1]; positivity
  · change 0 < frameDet α u η ζ ε 2
    rw [h2]; positivity
  · change 0 < frameDet α u η ζ ε 3
    rw [h3]; positivity
  · change 0 < frameDet α u η ζ ε 4
    rw [h4]; positivity
  · change 0 < frameDet α u η ζ ε 5
    rw [h5]; positivity
  · change 0 < frameDet α u η ζ ε 6
    rw [h6]; positivity
  · change 0 < frameDet α u η ζ ε 7
    rw [h7]; positivity
  · change 0 < frameDet α u η ζ ε 8
    rw [h8]; positivity
  · change 0 < frameDet α u η ζ ε 9
    rw [h9]; positivity
  · exact lt_of_lt_of_eq (mul_pos harea (hr 0)) (frameDet_receiver α u η ζ ε 0).symm
  · exact lt_of_lt_of_eq (mul_pos harea (hr 1)) (frameDet_receiver α u η ζ ε 1).symm
  · exact lt_of_lt_of_eq (mul_pos harea (hr 2)) (frameDet_receiver α u η ζ ε 2).symm
  · exact lt_of_lt_of_eq (mul_pos harea (hr 3)) (frameDet_receiver α u η ζ ε 3).symm
  · exact lt_of_lt_of_eq (mul_pos harea (hr 4)) (frameDet_receiver α u η ζ ε 4).symm
  · exact lt_of_lt_of_eq (mul_pos harea (hr 5)) (frameDet_receiver α u η ζ ε 5).symm
  · exact lt_of_lt_of_eq (mul_pos harea (hr 6)) (frameDet_receiver α u η ζ ε 6).symm
  · exact lt_of_lt_of_eq (mul_pos harea (hr 7)) (frameDet_receiver α u η ζ ε 7).symm

/-- Strictly positive parameter selection at any fixed α and u. This is
geometry-only; it does not spend the later O(η) spectral error budget. -/
theorem positive_frame_parameters (α u : ℝ) (ha : 0 < α) (ha' : α < 2/3)
    (hu : 0 < u) (hu' : u < 1/8) :
    ∃ ηmax > (0:ℝ), ∀ η, 0 < η → η < ηmax →
      ∃ ζmax > (0:ℝ), ∀ ζ, 0 < ζ → ζ < ζmax →
        ∀ ε, 0 < ε → ε < 1/4 → ∀ i, 0 < frameDet α u η ζ ε i := by
  let a := (2/3-α)/((2/3:ℝ)*(1-α))
  have ha1 : 0 < 1-α := by linarith
  have ha2 : 0 < 2/3-α := by linarith
  have ha0 : 0 < a := by dsimp [a]; positivity
  refine ⟨min (1/100) a,lt_min (by norm_num) ha0,?_⟩
  intro η hη hηm
  have hη' := hηm.trans_le (min_le_left _ _)
  have hs : 0 < 2/3-α-(2/3)*(1-α)*η := by
    have hh := hηm.trans_le (min_le_right (1/100:ℝ) a)
    dsimp [a] at hh
    have hden : 0 < (2/3:ℝ)*(1-α) := by positivity
    have hh' := (lt_div_iff₀ hden).mp hh
    linarith
  obtain ⟨δ,hδ,hg⟩ := receiver_gap_eventually_positive u η hu hu' hη hη'
  exact ⟨δ,hδ,fun ζ hz hzδ ε he he' =>
    all_frameDet_positive α u η ζ ε ha ha' hu hu' hη hη' hs (hg ζ hz hzδ) he he'⟩

end RitzPk.PlanarGeometry
