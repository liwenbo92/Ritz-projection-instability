import RitzPk.Completion.Geometry.PieceNormalBoundaryDomain
import RitzMain.Geometry.BoundedExtension
import RitzMain.Realization.HostPerturbationGeometry

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Structural constants precede the supplied boundary map and both
independent error budgets. Domain preservation is a constructed output. -/
theorem exists_boundary_homeomorph_extension (hd : 2 ≤ d) (R : FixedRealization Ω) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧
      ∀ (H : (frontier (Ω : Set (E d))) ≃ₜ (frontier (Ω : Set (E d))))
        (a b : ℝ), 0 ≤ a → a < ε → 0 ≤ b → b < ε →
        (∀ x : frontier (Ω : Set (E d)), dist (H x : E d) x ≤ a) →
        (∀ x y : frontier (Ω : Set (E d)),
          dist ((H x : E d)-x) ((H y : E d)-y) ≤ b*dist x y) →
        ∃ F : E d ≃ₜ E d,
          F '' (Ω : Set (E d)) = (Ω : Set (E d)) ∧
          (∀ x : frontier (Ω : Set (E d)), F x = H x) ∧
          (∀ x, dist (F x) x ≤ C*a) ∧
          (∀ x y, dist (F x-x) (F y-y) ≤ C*b*dist x y) ∧
          (∀ x y, dist (F.symm x) (F.symm y) ≤ 2*dist x y) := by
  classical
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨C₀,hC₀,hext⟩ := exists_bounded_lipschitz_extension_constant (E := E d)
  obtain ⟨r,hr,hside⟩ := exists_boundary_side_radius R
  let C : ℝ := max 1 (C₀ : ℝ)
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hC₀le : (C₀ : ℝ) ≤ C := le_max_right _ _
  let ε : ℝ := min (r/C) (1/(2*C))
  have hε : 0 < ε := lt_min (div_pos hr hCpos) (by positivity)
  refine ⟨C,ε,hC,hε,?_⟩
  intro H a b ha haε hb hbε hvalue hresidual
  have hCa : C*a < r := by
    have h := (lt_div_iff₀ hCpos).mp (haε.trans_le (min_le_left _ _))
    simpa only [mul_comm] using h
  have hCb : C*b < 1/2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp
      (hbε.trans_le (min_le_right _ _))
    nlinarith
  let g : E d → E d := fun x =>
    if hx : x ∈ frontier (Ω : Set (E d)) then (H ⟨x,hx⟩ : E d)-x else 0
  have hg : LipschitzOnWith ⟨b,hb⟩ g (frontier (Ω : Set (E d))) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [g,dif_pos hx,dif_pos hy,NNReal.coe_mk,Subtype.dist_eq] using!
      hresidual ⟨x,hx⟩ ⟨y,hy⟩
  have hnorm : ∀ x ∈ frontier (Ω : Set (E d)), ‖g x‖ ≤ (⟨a,ha⟩ : ℝ≥0) := by
    intro x hx
    simpa only [g,dif_pos hx,← dist_eq_norm,NNReal.coe_mk] using hvalue ⟨x,hx⟩
  obtain ⟨e,heq,he,henorm⟩ := hext (frontier (Ω : Set (E d))) g
    ⟨b,hb⟩ ⟨a,ha⟩ hg hnorm
  have hehalf : LipschitzWith (1/2 : ℝ≥0) e := by
    apply he.weaken
    have h := (mul_le_mul_of_nonneg_right hC₀le hb).trans hCb.le
    exact_mod_cast h
  obtain ⟨F,hF,_hFlip,hFinv⟩ :=
    RitzMain.Geometry.Collar.exists_halfLipschitz_ambientHomeomorph hehalf
  have hboundary (x : frontier (Ω : Set (E d))) : F x = H x := by
    rw [hF,heq x.property]
    simp only [g,dif_pos x.property]
    abel
  have hfront : F '' frontier (Ω : Set (E d)) = frontier (Ω : Set (E d)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [hboundary ⟨x,hx⟩]
      exact (H ⟨x,hx⟩).property
    · intro hy
      let x := H.symm ⟨y,hy⟩
      refine ⟨(x : E d),x.property,?_⟩
      rw [hboundary x]
      exact congrArg Subtype.val (H.apply_symm_apply ⟨y,hy⟩)
  have hdisp (x : E d) : dist (F x) x ≤ C*a := by
    rw [hF,dist_eq_norm,add_sub_cancel_left]
    exact (henorm x).trans (by
      exact_mod_cast mul_le_mul_of_nonneg_right hC₀le ha)
  have hdomain := hside F (fun x => (hdisp x).trans_lt hCa) hfront
  refine ⟨F,hdomain,hboundary,hdisp,?_,?_⟩
  · intro x y
    have h := he.dist_le_mul x y
    have hcoef : (C₀ : ℝ)*b ≤ C*b := mul_le_mul_of_nonneg_right hC₀le hb
    calc
      dist (F x-x) (F y-y) = dist (e x) (e y) := by
        rw [hF,hF,add_sub_cancel_left,add_sub_cancel_left]
      _ ≤ ((C₀ : ℝ)*b)*dist x y := by
        simpa only [NNReal.coe_mul,NNReal.coe_mk] using! h
      _ ≤ C*b*dist x y := mul_le_mul_of_nonneg_right hcoef dist_nonneg
  · intro x y
    simpa only [NNReal.coe_ofNat] using hFinv.dist_le_mul x y

end RitzPk.Completion.Geometry.PieceNormal
