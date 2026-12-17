import RitzPk.Completion.Geometry.SecantAmbient

/-!
# Two physical changes of domain for the faithful construction

A Lipschitz height change need not be a small Lipschitz perturbation.
Only the second map, the secant extension, uses that argument. The two
displacements add, while the Lipschitz constants multiply.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SecantAmbient
open RitzMain.Analysis.Sobolev Set Metric
open scoped NNReal ENNReal

variable {d : ℕ}

theorem symm_displacement (Z : E d ≃ₜ E d) {b : ℝ}
    (h : ∀ x, dist (Z x) x ≤ b) (x : E d) : dist (Z.symm x) x ≤ b := by
  rw [dist_comm]
  simpa only [Z.apply_symm_apply] using h (Z.symm x)

/-- Both directions of boundary approximation use the same point match. -/
theorem frontier_distance (Z : E d ≃ₜ E d) (Ω : Set (E d)) {b : ℝ}
    (h : ∀ x, dist (Z x) x ≤ b) :
    hausdorffDist (frontier (Z '' Ω)) (frontier Ω) ≤ b := by
  have hb : 0 ≤ b := dist_nonneg.trans (h 0)
  have he (x : E d) : edist (Z x) x ≤ ENNReal.ofReal b :=
    (edist_le_ofReal hb).mpr (h x)
  rw [← Z.image_frontier]
  apply ENNReal.toReal_le_of_le_ofReal hb
  apply hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,he x⟩
  · intro x hx
    exact ⟨Z x,mem_image_of_mem _ hx,by rw [edist_comm]; exact he x⟩

/-- Core coverage requires a displacement estimate on the inverse.
The Hausdorff estimate alone does not give this inclusion. -/
theorem core_subset (Z : E d ≃ₜ E d) (Ω : Set (E d)) {b : ℝ}
    (h : ∀ x, dist (Z x) x ≤ b) : deepInterior Ω b ⊆ Z '' Ω := by
  rintro y ⟨hy,hdepth⟩
  refine ⟨Z.symm y,?_,Z.apply_symm_apply y⟩
  by_cases hs : Ω = univ
  · rw [hs]
    exact mem_univ _
  obtain ⟨z,hz,hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hy hs
  have hle : infDist y (frontier Ω) ≤ infDist y Ωᶜ := by
    rw [hdist]
    exact infDist_le_dist_of_mem hz
  by_contra hn
  have hdist' : dist y (Z.symm y) ≤ b := by
    rw [dist_comm]
    exact symm_displacement Z h y
  exact (hdepth.trans_le hle).not_ge
    ((infDist_le_dist_of_mem (show Z.symm y ∈ Ωᶜ from hn)).trans hdist')

structure Composite (Z : E d ≃ₜ E d) (Ω D : Set (E d)) (R e : ℝ) : Prop where
  domainImage : Z '' Ω = D
  displacement : ∀ x, dist (Z x) x ≤ R*e
  inverseDisplacement : ∀ x, dist (Z.symm x) x ≤ R*e
  mapLipschitz : ∀ x y, dist (Z x) (Z y) ≤ R*dist x y
  inverseLipschitz : ∀ x y, dist (Z.symm x) (Z.symm y) ≤ R*dist x y
  hausdorff : hausdorffDist (frontier D) (frontier Ω) ≤ R*e
  coreInclusion : deepInterior Ω (R*e) ⊆ D

variable {S : Set (E d)} {Y : E d → E d} {C H : ℝ} {L : ℝ≥0}

/-- The error clock may be irregular. Its lower bound by the squared
scale is the only relationship needed for this composition. -/
theorem Extension.composite (X : Extension S Y C H L) {Ω U : Set (E d)}
    (W : E d ≃ₜ E d) {M e : ℝ} (hM : 0 ≤ M) (he : H^2 ≤ e)
    (hWU : W '' Ω = U) (hw : ∀ x, dist (W x) x ≤ M*e)
    (hf : ∀ x y, dist (W x) (W y) ≤ M*dist x y)
    (hb : ∀ x y, dist (W.symm x) (W.symm y) ≤ M*dist x y) :
    Composite (W.trans X.map) Ω (X.map '' U) (2*M+C) e := by
  have hC := X.constant_pos.le
  have hdom : (W.trans X.map) '' Ω = X.map '' U := by
    rw [← hWU,Set.image_image] <;> rfl
  have hdist (x : E d) : dist ((W.trans X.map) x) x ≤ (2*M+C)*e := by
    calc
      _ ≤ dist (X.map (W x)) (W x) + dist (W x) x := dist_triangle _ _ _
      _ ≤ C*H^2 + M*e := add_le_add (X.displacement _) (hw x)
      _ ≤ (2*M+C)*e := by
        linarith [mul_le_mul_of_nonneg_left he hC,mul_nonneg hM ((sq_nonneg H).trans he)]
  refine ⟨hdom,hdist,symm_displacement _ hdist,?_,?_,?_,?_⟩
  · intro x y
    calc
      _ ≤ 2*dist (W x) (W y) := X.forward _ _
      _ ≤ 2*(M*dist x y) := mul_le_mul_of_nonneg_left (hf x y) (by norm_num)
      _ ≤ (2*M+C)*dist x y := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) dist_nonneg
  · intro x y
    calc
      _ ≤ M*dist (X.map.symm x) (X.map.symm y) := hb _ _
      _ ≤ M*(2*dist x y) := mul_le_mul_of_nonneg_left (X.backward x y) hM
      _ ≤ (2*M+C)*dist x y := by
        rw [← mul_assoc,mul_comm M]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) dist_nonneg
  · rw [← hdom]
    exact frontier_distance _ _ hdist
  · rw [← hdom]
    exact core_subset _ _ hdist

/-- A whole-intermediate clearance makes the entire closed secant image
strictly inner, including all interior creases. -/
theorem Extension.closure_subset (X : Extension S Y C H L) {Ω U : Set (E d)}
    (h : ∀ x ∈ closure U, 2*C*H^2 < infDist x Ωᶜ) : closure (X.map '' U) ⊆ Ω := by
  rw [← X.map.image_closure]
  rintro _ ⟨x,hx,rfl⟩
  by_contra hn
  have hcost : C*H^2 ≤ 2*C*H^2 :=
    mul_le_mul_of_nonneg_right (by linarith [X.constant_pos]) (sq_nonneg _)
  have hd : dist x (X.map x) ≤ 2*C*H^2 := by
    rw [dist_comm]
    exact (X.displacement x).trans hcost
  exact (h x hx).not_ge
    ((infDist_le_dist_of_mem (show X.map x ∈ Ωᶜ from hn)).trans hd)

end RitzPk.Completion.Geometry.SecantAmbient
