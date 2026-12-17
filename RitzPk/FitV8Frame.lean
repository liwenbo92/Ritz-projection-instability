import RitzPk.FitV8Step
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Completion.Geometry Completion.Geometry.Chamber
open Completion.Geometry.Transition (Mesh Cell)
open Set Metric
open scoped NNReal Classical
variable {d a b : ℕ} {K : Mesh d} {s t : Finset (Point d)}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]

theorem frame_bounds (e : Point d ≃L[ℝ] F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Point d)), (hull s).Nonempty →
      diam (e '' hull s) ≤ C * diam (hull s) ∧
      diam (hull s) ≤ C * diam (e '' hull s) ∧
      physicalInradius (hull s) ≤ C * physicalInradius (e '' hull s) := by
  let L := max ‖e.toContinuousLinearMap‖₊ ‖e.symm.toContinuousLinearMap‖₊ + 1
  have hL : 0 < L := by unfold L; positivity
  have hl : LipschitzWith L e := e.toContinuousLinearMap.lipschitz.weaken
    ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hi : LipschitzWith L e.symm := e.symm.toContinuousLinearMap.lipschitz.weaken
    ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hp : 0 < (L : ℝ) := hL
  refine ⟨L,hp,?_⟩
  intro s hn
  have hs : IsCompact (hull s) := s.finite_toSet.isCompact_convexHull ℝ
  have ht := (hs.image e.continuous).isBounded
  refine ⟨hl.diam_image_le _ hs.isBounded,?_,?_⟩
  · have h := hi.diam_image_le _ ht
    rwa [image_image,show (fun x => e.symm (e x)) = id by ext; simp,image_id] at h
  · apply csSup_le ⟨0,zero_mem_inscribedRadii hn⟩
    rintro r ⟨hr,x,hx⟩
    have hball : closedBall (e x) (r/L) ⊆ e '' hull s := by
      intro y hy
      refine ⟨e.symm y,hx (mem_closedBall.mpr ?_),e.apply_symm_apply _⟩
      have hh := hi.dist_le_mul y (e x)
      rw [e.symm_apply_apply] at hh
      exact hh.trans ((le_div_iff₀' hp).mp (mem_closedBall.mp hy))
    exact (div_le_iff₀' hp).mp (le_physicalInradius_of_closedBall ht (div_nonneg hr hp.le) hball)

theorem lemma_G1_frame (hd : 0 < d) (e : Point d ≃L[ℝ] F) :
    ∃ (a₀ : ℕ) (M C : ℝ), 0 < M ∧ 0 < C ∧ ∀ a b : ℕ, a₀ ≤ a → a ≤ b →
      ∃ L : Mesh d, Subdivision a b M L ∧
        ∀ s ∈ full L, let S := e '' hull s
                      dyadic b / C ≤ physicalInradius S ∧ dyadic b / C ≤ diam S ∧
                      diam S ≤ dyadic a * C ∧ diam S / physicalInradius S ≤ C^2 := by
  obtain ⟨N,M,hM,h⟩ := lemma_G1 d hd
  obtain ⟨C,hC,hb⟩ := frame_bounds e
  refine ⟨N,M,C*M,hM,mul_pos hC hM,?_⟩
  intro a b ha hab
  obtain ⟨L,H⟩ := h a b ha hab
  refine ⟨L,H,?_⟩
  intro s hs
  obtain ⟨hr,hl,hu,hq⟩ := H.bounds _ hs
  obtain ⟨hx,hy,hz⟩ := hb s ((show (s : Cell d).Nonempty from
    L.nonempty_of_mem_faces hs.1).mono (subset_convexHull ℝ _))
  have hp := lt_of_lt_of_le (mul_pos (dyadic_pos b) (inv_pos.mpr hM)) hr
  have ht := pos_of_mul_pos_right (hp.trans_le hz) hC.le
  dsimp only
  rw [mul_comm C M,show dyadic b / (M*C) = dyadic b * M⁻¹ / C by ring]
  refine ⟨(div_le_iff₀' hC).mpr (hr.trans hz),(div_le_iff₀' hC).mpr (hl.trans hy),?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hu hC.le]
  · rw [div_le_iff₀ ht]
    have hv := ((div_le_iff₀ hp).mp hq).trans (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hv hC.le]

end RitzPk.FitV8.Step
