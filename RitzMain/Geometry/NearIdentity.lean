import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

set_option autoImplicit false
open scoped NNReal
open Set Metric

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The isotopy parameter is confined to the actual closed interval `[0,1]`. -/
abbrev IsotopyTime := Set.Icc (0 : ℝ) 1

def timeZero : IsotopyTime := ⟨0, by constructor <;> norm_num⟩

def perturbation (e : E → E) (θ : IsotopyTime) (x : E) : E :=
  x + (θ : ℝ) • e x

theorem perturbation_approximates {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (θ : IsotopyTime) :
    ApproximatesLinearOn (perturbation e θ)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) Set.univ k := by
  intro x _ y _
  have hid : perturbation e θ x - perturbation e θ y - (x - y) =
      (θ : ℝ) • (e x - e y) := by
    simp only [perturbation, smul_sub]
    abel
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, hid,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg θ.property.1]
  calc
    (θ : ℝ) * ‖e x - e y‖ ≤ (θ : ℝ) * ((k : ℝ) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (he.norm_sub_le x y) θ.property.1
    _ ≤ (k : ℝ) * ‖x - y‖ :=
      mul_le_of_le_one_left (mul_nonneg k.coe_nonneg (norm_nonneg _)) θ.property.2

variable [CompleteSpace E] [Nontrivial E]

/-- A global homeomorphism, using the installed checked Banach inverse theorem. -/
noncomputable def ambientHomeomorph {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) (θ : IsotopyTime) : E ≃ₜ E :=
  (perturbation_approximates he θ).toHomeomorph (perturbation e θ)
    (Or.inr (by simpa using hk))

@[simp] theorem ambientHomeomorph_apply {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) (θ : IsotopyTime) (x : E) :
    ambientHomeomorph he hk θ x = x + (θ : ℝ) • e x := rfl

theorem forward_displacement {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ} (hM : ∀ x, ‖e x‖ ≤ M)
    (θ : IsotopyTime) (x : E) : ‖ambientHomeomorph he hk θ x - x‖ ≤ M := by
  simp only [ambientHomeomorph_apply, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg θ.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) θ.property.2).trans (hM x)

/-- The inverse has the same displacement bound, without an extra inverse factor. -/
theorem inverse_displacement {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ} (hM : ∀ x, ‖e x‖ ≤ M)
    (θ : IsotopyTime) (y : E) :
    ‖(ambientHomeomorph he hk θ).symm y - y‖ ≤ M := by
  simpa only [Homeomorph.apply_symm_apply, norm_sub_rev] using
    forward_displacement he hk hM θ ((ambientHomeomorph he hk θ).symm y)

/-- Joint inverse stability. The denominator is strictly positive because `k < 1`. -/
theorem inverse_stability {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ} (hM : ∀ x, ‖e x‖ ≤ M)
    (θ η : IsotopyTime) (y z : E) :
    ‖(ambientHomeomorph he hk θ).symm y - (ambientHomeomorph he hk η).symm z‖ ≤
      (‖y - z‖ + M * |(θ : ℝ) - (η : ℝ)|) / (1 - (k : ℝ)) := by
  let x := (ambientHomeomorph he hk θ).symm y
  let w := (ambientHomeomorph he hk η).symm z
  have hx : x + (θ : ℝ) • e x = y :=
    (ambientHomeomorph he hk θ).apply_symm_apply y
  have hw : w + (η : ℝ) • e w = z :=
    (ambientHomeomorph he hk η).apply_symm_apply z
  have halg : x - w = (y - z) - (θ : ℝ) • (e x - e w) -
      ((θ : ℝ) - (η : ℝ)) • e w := by
    rw [← hx, ← hw]
    module
  have hdiff : ‖(θ : ℝ) • (e x - e w)‖ ≤ (k : ℝ) * ‖x - w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg θ.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) θ.property.2).trans
      (he.norm_sub_le x w)
  have htime : ‖((θ : ℝ) - (η : ℝ)) • e w‖ ≤
      M * |(θ : ℝ) - (η : ℝ)| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM w) (abs_nonneg _)
  have hbound : ‖x - w‖ ≤ ‖y - z‖ + (k : ℝ) * ‖x - w‖ +
      M * |(θ : ℝ) - (η : ℝ)| := by
    calc
      ‖x - w‖ = ‖(y - z) - (θ : ℝ) • (e x - e w) -
          ((θ : ℝ) - (η : ℝ)) • e w‖ := congrArg norm halg
      _ ≤ ‖(y - z) - (θ : ℝ) • (e x - e w)‖ +
          ‖((θ : ℝ) - (η : ℝ)) • e w‖ := norm_sub_le _ _
      _ ≤ ‖y - z‖ + ‖(θ : ℝ) • (e x - e w)‖ +
          ‖((θ : ℝ) - (η : ℝ)) • e w‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ ‖y - z‖ + (k : ℝ) * ‖x - w‖ + M * |(θ : ℝ) - (η : ℝ)| := by
        gcongr
  have hk' : 0 < 1 - (k : ℝ) := by exact sub_pos.mpr hk
  apply (le_div_iff₀ hk').mpr
  dsimp only [x, w] at hbound ⊢
  nlinarith

/-- The inverses vary jointly Lipschitzly in time and target, with the product metric. -/
theorem inverse_joint_lipschitz {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ≥0}
    (hM : ∀ x, ‖e x‖ ≤ (M : ℝ)) :
    LipschitzWith ((1 + M) / (1 - k))
      (fun p : IsotopyTime × E => (ambientHomeomorph he hk p.1).symm p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have ht : |(p.1 : ℝ) - (q.1 : ℝ)| ≤ dist p q := by
    simpa only [Subtype.dist_eq, Real.dist_eq, Prod.dist_eq] using
      (le_max_left (dist p.1 q.1) (dist p.2 q.2))
  have hy : ‖p.2 - q.2‖ ≤ dist p q := by
    simpa only [dist_eq_norm, Prod.dist_eq] using
      (le_max_right (dist p.1 q.1) (dist p.2 q.2))
  have hk' : 0 < 1 - (k : ℝ) := sub_pos.mpr hk
  rw [dist_eq_norm]
  calc
    _ ≤ (‖p.2 - q.2‖ + (M : ℝ) * |(p.1 : ℝ) - (q.1 : ℝ)|) /
        (1 - (k : ℝ)) := inverse_stability he hk hM p.1 q.1 p.2 q.2
    _ ≤ ((1 + (M : ℝ)) * dist p q) / (1 - (k : ℝ)) := by
      apply div_le_div_of_nonneg_right _ hk'.le
      nlinarith [mul_le_mul_of_nonneg_left ht M.coe_nonneg]
    _ = (((1 + M) / (1 - k) : ℝ≥0) : ℝ) * dist p q := by
      simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_sub hk.le]
      ring

theorem inverse_joint_continuous {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ≥0}
    (hM : ∀ x, ‖e x‖ ≤ (M : ℝ)) :
    Continuous (fun p : IsotopyTime × E => (ambientHomeomorph he hk p.1).symm p.2) :=
  (inverse_joint_lipschitz he hk hM).continuous

theorem inverse_path_lipschitz {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ≥0}
    (hM : ∀ x, ‖e x‖ ≤ (M : ℝ)) (y : E) :
    LipschitzWith (M / (1 - k))
      (fun θ : IsotopyTime => (ambientHomeomorph he hk θ).symm y) := by
  apply LipschitzWith.of_dist_le_mul
  intro θ η
  have h := inverse_stability he hk hM θ η y y
  rw [dist_eq_norm]
  simp only [sub_self, norm_zero, zero_add] at h
  convert h using 1
  simp only [NNReal.coe_div, NNReal.coe_sub hk.le, NNReal.coe_one,
    Subtype.dist_eq, Real.dist_eq]
  ring

theorem forward_joint_continuous {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) :
    Continuous (fun p : IsotopyTime × E => ambientHomeomorph he hk p.1 p.2) := by
  change Continuous (fun p : IsotopyTime × E => p.2 + (p.1 : ℝ) • e p.2)
  exact continuous_snd.add ((continuous_subtype_val.comp continuous_fst).smul
    (he.continuous.comp continuous_snd))

/-- The extended Hausdorff distance is finite and bounded, including for empty sets. -/
theorem hausdorffEDist_image_le {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ} (hM : ∀ x, ‖e x‖ ≤ M)
    (θ : IsotopyTime) (s : Set E) :
    hausdorffEDist (ambientHomeomorph he hk θ '' s) s ≤ ENNReal.ofReal M := by
  have hM0 : 0 ≤ M := (norm_nonneg (e 0)).trans (hM 0)
  have hd (x : E) : edist (ambientHomeomorph he hk θ x) x ≤ ENNReal.ofReal M :=
    (edist_le_ofReal hM0).mpr (by
      simpa only [dist_eq_norm] using forward_displacement he hk hM θ x)
  apply hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, hd x⟩
  · intro x hx
    exact ⟨ambientHomeomorph he hk θ x, mem_image_of_mem _ hx, by
      simpa only [edist_comm] using hd x⟩

theorem frontier_hausdorffDist_le {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ} (hM : ∀ x, ‖e x‖ ≤ M)
    (θ : IsotopyTime) (Ω : Set E) :
    hausdorffDist (frontier (ambientHomeomorph he hk θ '' Ω)) (frontier Ω) ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg (e 0)).trans (hM 0)
  rw [← (ambientHomeomorph he hk θ).image_frontier]
  exact ENNReal.toReal_le_of_le_ofReal hM0 (hausdorffEDist_image_le he hk hM θ _)

/-- A displacement bound controls missing interior, independently of boundary proximity. -/
theorem deep_complement_interior_subset_image {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ} (hM : ∀ x, ‖e x‖ ≤ M)
    (θ : IsotopyTime) (Ω : Set E) :
    {x | M < infDist x Ωᶜ} ⊆ ambientHomeomorph he hk θ '' Ω := by
  intro y hy
  refine ⟨(ambientHomeomorph he hk θ).symm y, ?_,
    (ambientHomeomorph he hk θ).apply_symm_apply y⟩
  apply ball_infDist_compl_subset
  change dist ((ambientHomeomorph he hk θ).symm y) y < infDist y Ωᶜ
  rw [dist_eq_norm]
  exact (inverse_displacement he hk hM θ y).trans_lt hy

/-- The source's distance-to-boundary formulation of the deep-interior inclusion. -/
theorem deep_interior_subset_image [FiniteDimensional ℝ E] {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ} (hM : ∀ x, ‖e x‖ ≤ M)
    (θ : IsotopyTime) (Ω : Set E) :
    {x | x ∈ Ω ∧ M < infDist x (frontier Ω)} ⊆ ambientHomeomorph he hk θ '' Ω := by
  rintro y ⟨hy, hdepth⟩
  by_cases hΩ : Ω = univ
  · exact ⟨(ambientHomeomorph he hk θ).symm y, by simp [hΩ],
      (ambientHomeomorph he hk θ).apply_symm_apply y⟩
  obtain ⟨z, hz, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hy hΩ
  have hle : infDist y (frontier Ω) ≤ infDist y Ωᶜ := by
    rw [hdist]
    exact infDist_le_dist_of_mem hz
  exact deep_complement_interior_subset_image he hk hM θ Ω (hdepth.trans_le hle)

@[simp] theorem inverse_timeZero {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) (y : E) :
    (ambientHomeomorph he hk timeZero).symm y = y := by
  apply (ambientHomeomorph he hk timeZero).injective
  simp [ambientHomeomorph_apply, timeZero]

/-- Inward motion of the whole boundary throughout the isotopy prevents exterior
points from crossing it. This is a geometric helper: inward motion itself still
has to be constructed from the signed-distance estimates. -/
theorem inverse_exterior_of_boundary_inward {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ≥0}
    (hM : ∀ x, ‖e x‖ ≤ (M : ℝ)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hinward : ∀ θ : IsotopyTime, 0 < (θ : ℝ) →
      ambientHomeomorph he hk θ '' frontier Ω ⊆ Ω)
    {y : E} (hy : y ∉ closure Ω) (θ : IsotopyTime) :
    (ambientHomeomorph he hk θ).symm y ∉ Ω := by
  let f : IsotopyTime → E := fun η => (ambientHomeomorph he hk η).symm y
  have hf : Continuous f := (inverse_path_lipschitz he hk hM y).continuous
  have hzero : f timeZero = y := inverse_timeZero he hk y
  have havoid (η : IsotopyTime) : f η ∉ frontier Ω := by
    intro hfront
    by_cases hη : (η : ℝ) = 0
    · have heq : η = timeZero := Subtype.ext hη
      rw [heq, hzero] at hfront
      exact hy (frontier_subset_closure hfront)
    · have hηpos : 0 < (η : ℝ) := lt_of_le_of_ne η.property.1 (Ne.symm hη)
      have hymem : y ∈ Ω := by
        simpa only [f, Homeomorph.apply_symm_apply] using
          hinward η hηpos (mem_image_of_mem (ambientHomeomorph he hk η) hfront)
      exact hy (subset_closure hymem)
  have hcover : range f ⊆ Ω ∪ (closure Ω)ᶜ := by
    rintro _ ⟨η, rfl⟩
    by_cases hmem : f η ∈ Ω
    · exact Or.inl hmem
    · right
      intro hcl
      apply havoid η
      rw [hΩ.frontier_eq]
      exact ⟨hcl, hmem⟩
  have hdisj : Disjoint Ω (closure Ω)ᶜ := by
    exact disjoint_left.mpr fun x hx hxc => hxc (subset_closure hx)
  letI : PreconnectedSpace IsotopyTime := Subtype.preconnectedSpace isPreconnected_Icc
  have hconn : IsPreconnected (range f) := by
    simpa only [image_univ] using isPreconnected_univ.image f hf.continuousOn
  rcases hconn.subset_or_subset hΩ isClosed_closure.isOpen_compl hdisj hcover with h | h
  · exact False.elim (hy (subset_closure (by simpa only [hzero] using h (mem_range_self timeZero))))
  · exact fun hmem => h (mem_range_self θ) (subset_closure hmem)

/-- No globally exterior point can occur in any positive-time image. -/
theorem image_subset_closure_of_boundary_inward {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ≥0}
    (hM : ∀ x, ‖e x‖ ≤ (M : ℝ)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hinward : ∀ θ : IsotopyTime, 0 < (θ : ℝ) →
      ambientHomeomorph he hk θ '' frontier Ω ⊆ Ω) (θ : IsotopyTime) :
    ambientHomeomorph he hk θ '' Ω ⊆ closure Ω := by
  rintro y ⟨x, hx, hxy⟩
  by_contra hy
  have hnot := inverse_exterior_of_boundary_inward he hk hM hΩ hinward hy θ
  apply hnot
  simpa only [← hxy, Homeomorph.symm_apply_apply] using hx

/-- For a regular open domain the image is genuinely inner, not just in its closure. -/
theorem image_subset_of_boundary_inward {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ≥0}
    (hM : ∀ x, ‖e x‖ ≤ (M : ℝ)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hregular : interior (closure Ω) = Ω)
    (hinward : ∀ θ : IsotopyTime, 0 < (θ : ℝ) →
      ambientHomeomorph he hk θ '' frontier Ω ⊆ Ω) (θ : IsotopyTime) :
    ambientHomeomorph he hk θ '' Ω ⊆ Ω := by
  have hsub : ambientHomeomorph he hk θ '' Ω ⊆ interior (closure Ω) :=
    interior_maximal (image_subset_closure_of_boundary_inward he hk hM hΩ hinward θ)
      ((ambientHomeomorph he hk θ).isOpenMap _ hΩ)
  simpa only [hregular] using hsub

/-- The whole closed image is strictly inner at positive time; compactness is
transported from the original closed domain in a separate conclusion. -/
theorem closure_image_subset_of_boundary_inward {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) {M : ℝ≥0}
    (hM : ∀ x, ‖e x‖ ≤ (M : ℝ)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hregular : interior (closure Ω) = Ω)
    (hinward : ∀ θ : IsotopyTime, 0 < (θ : ℝ) →
      ambientHomeomorph he hk θ '' frontier Ω ⊆ Ω)
    (θ : IsotopyTime) (hθ : 0 < (θ : ℝ)) :
    closure (ambientHomeomorph he hk θ '' Ω) ⊆ Ω := by
  rw [← (ambientHomeomorph he hk θ).image_closure]
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxΩ : x ∈ Ω
  · exact image_subset_of_boundary_inward he hk hM hΩ hregular hinward θ
      (mem_image_of_mem _ hxΩ)
  · exact hinward θ hθ (mem_image_of_mem _ (by
      rw [hΩ.frontier_eq]
      exact ⟨hx, hxΩ⟩))

theorem isCompact_closure_image {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) (θ : IsotopyTime) {Ω : Set E}
    (hcompact : IsCompact (closure Ω)) :
    IsCompact (closure (ambientHomeomorph he hk θ '' Ω)) := by
  rw [← (ambientHomeomorph he hk θ).image_closure]
  exact hcompact.image (ambientHomeomorph he hk θ).continuous

end RitzMain.Geometry
