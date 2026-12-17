import RitzMain.Geometry.BoundedExtension
import RitzMain.Realization.AdmissibleRitzBackground
import RitzMain.Realization.UniformPerturbedBoundaryCharts

/-!
# From a secant error on a set to an ambient map with uniform charts

The protected bounded extension controls both norms at once. The admissible
scale depends only on dimension, the secant estimates and the common graph
slope. The prescription set, its scale, the chart radius and the map itself
are allowed to vary. The input secant estimates are still necessary.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SecantAmbient
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal

variable {d : ℕ}

/-- Unlike a compactness choice on each individual domain, this extension
keeps exactly the radius and Lipschitz budget common to a whole family. -/
theorem extend_graph {U : Set (E d)} {z : E d} (G : BoundaryGraph U z)
    {L : ℝ≥0} (hG : LipschitzOnWith L G.height (ball 0 G.radius)) :
    ∃ J : BoundaryGraph U z, J.radius = G.radius ∧ LipschitzWith L J.height := by
  obtain ⟨f,hf,heq⟩ := hG.extend_real
  let J : BoundaryGraph U z :=
    { G with
      height := f
      height_zero := (heq (mem_ball_self G.radius_pos)).symm.trans G.height_zero
      height_continuous := hf.continuous.continuousAt
      mem_iff := by
        intro x hx
        have hx0 : x-z ∈ ball (0 : E d) G.radius := by
          simpa only [mem_ball,dist_eq_norm,sub_zero] using hx
        rw [← heq (tangentPart_mem_ball G.axis_unit hx0)]
        exact G.mem_iff x hx }
  exact ⟨J,rfl,hf⟩

/-- A common perturbation budget depends on the slope alone. -/
theorem graph_budget (L : ℝ≥0) :
    ∃ k : ℝ≥0, 0 < (k : ℝ) ∧ (k : ℝ) ≤ 1/2 ∧
      (k : ℝ)*(graphParameterFactor L : ℝ) ≤ 1/2 := by
  let G := graphParameterFactor L
  have hG : (1 : ℝ) ≤ (G : ℝ) := one_le_graphParameterFactor L
  have hGpos : 0 < (G : ℝ) := zero_lt_one.trans_le hG
  let k : ℝ≥0 := (2*G)⁻¹
  have hk : (k : ℝ) = 1/(2*(G : ℝ)) := by simp [k,one_div]
  refine ⟨k,?_,?_,?_⟩
  · rw [hk]
    positivity
  · rw [hk]
    apply (div_le_iff₀ (by positivity : 0 < 2*(G : ℝ))).mpr
    linarith
  · change (k : ℝ)*(G : ℝ) ≤ 1/2
    rw [hk]
    exact le_of_eq (by field_simp [hGpos.ne'])

/-- Use the original one-sided chart theorem on each chart with the
same budget, even when the domain itself depends on the scale. -/
theorem uniform_charts [Nontrivial (E d)] {k L : ℝ≥0} {u : E d → E d}
    (hu : LipschitzWith k u) (hk : k < 1)
    (hhalf : (k : ℝ) ≤ 1/2) (hsmall : (k : ℝ)*(graphParameterFactor L : ℝ) ≤ 1/2)
    (t : IsotopyTime) {U : Set (E d)} {r : ℝ} (hU : HasUniformLipschitzBoundary U r L) :
    HasUniformLipschitzBoundary (ambientHomeomorph hu hk t '' U)
      (r/2) (4*graphParameterFactor L) := by
  let G := graphParameterFactor L
  have hG : (1 : ℝ) ≤ (G : ℝ) := one_le_graphParameterFactor L
  have hpos : 0 < (G : ℝ) := zero_lt_one.trans_le hG
  have hkg : k*G < 1 := by
    exact_mod_cast hsmall.trans_lt (by norm_num : (1/2 : ℝ) < 1)
  have hnew : ((1+k)*G)*(1-k*G)⁻¹ ≤ 4*G := by
    change (↑(((1+k)*G)*(1-k*G)⁻¹) : ℝ) ≤ (↑(4*G) : ℝ)
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_sub hkg.le, NNReal.coe_ofNat]
    rw [← div_eq_mul_inv]
    change (k : ℝ)*(G : ℝ) ≤ 1/2 at hsmall
    apply (div_le_iff₀ (by linarith : 0 < 1-(k : ℝ)*(G : ℝ))).mpr
    calc
      _ ≤ 2*(G : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hpos.le
      _ = 4*(G : ℝ)*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨half_pos hU.1,?_⟩
  intro y hy
  rw [← (ambientHomeomorph hu hk t).image_frontier] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨I,hIr,hI⟩ := hU.2 z hz
  rw [← hIr] at hI
  obtain ⟨J,hJr,hJ⟩ := extend_graph I hI
  obtain ⟨K,_,hKr,hK⟩ := J.exists_ambientHomeomorph_chart hJ hu hk hkg t
  have hr : r/2 ≤ K.radius := by
    rw [hKr,hJr,hIr]
    calc
      r/2 = (1/2 : ℝ)*r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hU.1.le
  exact ⟨K.restrictRadius (r/2) (half_pos hU.1) hr,rfl,(hK.weaken hnew).lipschitzOnWith⟩

/-- The chart statement applies to any set with the indicated charts.
Use agreement on the volume for the image, not agreement on its frontier. -/
structure Extension (S : Set (E d)) (Y : E d → E d) (C H : ℝ) (L : ℝ≥0) where
  map : E d ≃ₜ E d
  constant_pos : 0 < C
  agrees : EqOn map Y S
  displacement : ∀ x, dist (map x) x ≤ C*H^2
  inverseDisplacement : ∀ x, dist (map.symm x) x ≤ C*H^2
  residual : ∀ x y, dist (map x-x) (map y-y) ≤ C*H*dist x y
  forward : ∀ x y, dist (map x) (map y) ≤ 2*dist x y
  backward : ∀ x y, dist (map.symm x) (map.symm y) ≤ 2*dist x y
  charts : ∀ {U : Set (E d)} {r : ℝ}, HasUniformLipschitzBoundary U r L →
    HasUniformLipschitzBoundary (map '' U) (r/2) (4*graphParameterFactor L)

theorem Extension.image_eq {S U : Set (E d)} {Y : E d → E d} {C H : ℝ} {L : ℝ≥0}
    (X : Extension S Y C H L) (h : U ⊆ S) : X.map '' U = Y '' U := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(X.agrees (h hx)).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,X.agrees (h hx)⟩

theorem exists_uniform (hd : 0 < d) (A : ℝ) (hA : 0 ≤ A) (L : ℝ≥0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ H : ℝ, 0 ≤ H → H ≤ δ →
      ∀ (S : Set (E d)) (Y : E d → E d),
        (∀ x ∈ S, dist (Y x) x ≤ A*H^2) →
        (∀ x ∈ S, ∀ y ∈ S, dist (Y x-x) (Y y-y) ≤ A*H*dist x y) →
          Nonempty (Extension S Y C H L) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨B,_,hext⟩ := exists_bounded_lipschitz_extension_constant (E := E d)
  obtain ⟨k,hk0,hhalf,hsmall⟩ := graph_budget L
  have hk : k < 1 := show (k : ℝ) < 1 from hhalf.trans_lt (by norm_num)
  let C := (B : ℝ)*A+1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg B.coe_nonneg hA) zero_lt_one
  have hBA : (B : ℝ)*A ≤ C := le_add_of_nonneg_right zero_le_one
  refine ⟨C,(k : ℝ)/C,hC,div_pos hk0 hC,?_⟩
  intro H hH hδ S Y hY hLip
  let g : E d → E d := fun x => Y x-x
  let b : ℝ≥0 := ⟨A*H,mul_nonneg hA hH⟩
  let m : ℝ≥0 := ⟨A*H^2,mul_nonneg hA (sq_nonneg _)⟩
  have hg : LipschitzOnWith b g S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact hLip x hx y hy
  have hgm : ∀ x ∈ S, ‖g x‖ ≤ (m : ℝ) := by
    intro x hx
    simpa only [dist_eq_norm] using! hY x hx
  obtain ⟨u,huS,hu,hmu⟩ := hext S g b m hg hgm
  have hb : ((B*b : ℝ≥0) : ℝ) ≤ C*H := by
    rw [NNReal.coe_mul]
    change (B : ℝ)*(A*H) ≤ C*H
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBA hH
  have hbk : B*b ≤ k := by
    change ((B*b : ℝ≥0) : ℝ) ≤ (k : ℝ)
    exact hb.trans ((mul_comm C H).le.trans ((le_div_iff₀ hC).mp hδ))
  have hM : ∀ x, ‖u x‖ ≤ C*H^2 := by
    intro x
    apply (hmu x).trans
    rw [NNReal.coe_mul]
    change (B : ℝ)*(A*H^2) ≤ C*H^2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBA (sq_nonneg _)
  have hu' := hu.weaken hbk
  let t : IsotopyTime := ⟨1,by constructor <;> norm_num⟩
  let F := ambientHomeomorph hu' hk t
  have hF (x : E d) : F x = x+u x := by
    simp only [F,ambientHomeomorph_apply,t,one_smul]
  have hres (x : E d) : F x-x = u x := by rw [hF,add_sub_cancel_left]
  refine ⟨⟨F,hC,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    rw [hF,huS hx]
    dsimp only [g]
    abel
  · intro x
    rw [dist_eq_norm,hres]
    exact hM x
  · intro x
    rw [dist_eq_norm]
    exact inverse_displacement hu' hk hM t x
  · intro x y
    rw [hres,hres]
    exact (hu.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hb dist_nonneg)
  · intro x y
    have h := (ambientHomeomorph_shifted_lipschitz hu' hk t 0).dist_le_mul x y
    simp only [dist_sub_right,NNReal.coe_add,NNReal.coe_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  · intro x y
    rw [dist_eq_norm,dist_eq_norm]
    have h := inverse_stability hu' hk hM t t x y
    rw [sub_self,abs_zero,mul_zero,add_zero] at h
    apply h.trans
    apply (div_le_iff₀ (by linarith : 0 < 1-(k : ℝ))).mpr
    calc
      ‖x-y‖ = 2*‖x-y‖*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro U r hU
    exact uniform_charts hu' hk hhalf hsmall t hU

end RitzPk.Completion.Geometry.SecantAmbient
