import RitzPk.Polynomial.SimilarityEnergy
import RitzPk.Geometry.WordGeometry
import RitzMain.Realization.H01SmoothScalarComposition

/-!
Actual full-field and smooth-source transport by positive similarities.

The full matched polynomial tuple is transported by a linear equivalence,
not by a chosen nodal span. Every cell integral uses the arbitrary-gradient
mixed-energy theorem. The compensated dual preserves reaction against all
matched free probes, including nonzero outer traces. Smooth sources are
transported into the actual open image of the original domain.

General H01 field transport is separate from this module. Same-domain
boundary-zero membership on an actual convex interior is developed in
`Interface.BoundaryH01`. The test-function energy theorem below has actual
H01 members on both sides; it makes no assertion about unsupplied FE members.

Source-written continuation; not kernel checked in this environment.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions ENNReal ContDiff

variable {d : ℕ} {ι : Type*}

/-- Complete matched-field transport with no degree or boundary mode lost. -/
def similarityMatchedEquiv (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) (degree : ι → ℕ) (cells : ι → Set (E d)) :
    matchedLocalPk degree cells ≃ₗ[ℝ]
      matchedLocalPk degree (fun i => similarityMap e c r '' cells i) where
  toFun p :=
    ⟨fun i => similarityPolynomialEquiv e c hr (degree i) (p.val i),by
      intro i j x hi hj
      exact p.property i j (similarityInv e c r x)
        ((similarityInv_mem_image e c hr).mp hi)
        ((similarityInv_mem_image e c hr).mp hj)⟩
  invFun p :=
    ⟨fun i => (similarityPolynomialEquiv e c hr (degree i)).symm (p.val i),by
      intro i j x hi hj
      exact p.property i j (similarityMap e c r x)
        (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    change (p.val i).val (similarityInv e c r (similarityMap e c r x)) = _
    rw [similarityInv_map e c hr]
  right_inv p := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    change (p.val i).val (similarityMap e c r (similarityInv e c r x)) = _
    rw [similarityMap_inv e c hr]
  map_add' p q := by ext i x; rfl
  map_smul' a p := by ext i x; rfl

@[simp] theorem similarityMatchedEquiv_apply (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) (degree : ι → ℕ) (cells : ι → Set (E d))
    (p : matchedLocalPk degree cells) (i : ι) (x : E d) :
    ((similarityMatchedEquiv e c hr degree cells p).val i).val x =
      (p.val i).val (similarityInv e c r x) := rfl

@[simp] theorem similarityMatchedEquiv_apply_at_map
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : r ≠ 0)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (p : matchedLocalPk degree cells) (i : ι) (x : E d) :
    ((similarityMatchedEquiv e c hr degree cells p).val i).val (similarityMap e c r x) =
      (p.val i).val x := by
  rw [similarityMatchedEquiv_apply, similarityInv_map e c hr]

@[simp] theorem similarityMatchedEquiv_symm_apply
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : r ≠ 0)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (p : matchedLocalPk degree (fun i => similarityMap e c r '' cells i))
    (i : ι) (x : E d) :
    (((similarityMatchedEquiv e c hr degree cells).symm p).val i).val x =
      (p.val i).val (similarityMap e c r x) := rfl

theorem similarityMatched_bound_iff (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) (degree : ι → ℕ) (cells : ι → Set (E d))
    (p : matchedLocalPk degree cells) (M : ℝ) :
    (∀ i x, x ∈ similarityMap e c r '' cells i →
      |((similarityMatchedEquiv e c hr degree cells p).val i).val x| ≤ M) ↔
    (∀ i x, x ∈ cells i → |(p.val i).val x| ≤ M) := by
  constructor
  · intro h i x hx
    simpa only [similarityMatchedEquiv_apply_at_map] using
      h i (similarityMap e c r x) (mem_image_of_mem _ hx)
  · intro h i x hx
    rw [similarityMatchedEquiv_apply]
    exact h i _ ((similarityInv_mem_image e c hr).mp hx)

section Energy
variable [Fintype ι]

theorem similarityMatched_energy (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (hc : ∀ i, IsCompact (cells i)) (p q : matchedLocalPk degree cells) :
    matchedEnergy (similarityMatchedEquiv e c hr.ne' degree cells p)
      (similarityMatchedEquiv e c hr.ne' degree cells q) =
      r^(d-2) * matchedEnergy p q := by
  unfold matchedEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change physicalCellEnergy (similarityMap e c r '' cells i)
    (similarityTransport e c r (p.val i).val) (similarityTransport e c r (q.val i).val) =
      r^(d-2) * physicalCellEnergy (cells i) (p.val i).val (q.val i).val
  exact polynomial_similarity_cell_energy hd e c hr (hc i) (p.val i).property (q.val i).property

theorem similarityMatched_compensated_pairing (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (hc : ∀ i, IsCompact (cells i)) (p z : matchedLocalPk degree cells) :
    matchedEnergy (similarityMatchedEquiv e c hr.ne' degree cells p)
      ((r^(d-2))⁻¹ • similarityMatchedEquiv e c hr.ne' degree cells z) =
      matchedEnergy p z := by
  rw [matchedEnergy_symm, matchedEnergy_smul_left, matchedEnergy_symm,
    similarityMatched_energy hd e c hr degree cells hc,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- Quantification over the target's entire matched space is essential.
The inverse equivalence reads arbitrary free outer traces as well. -/
theorem similarityMatched_compensated_reaction (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (hc : ∀ i, IsCompact (cells i)) (z : matchedLocalPk degree cells) (C : ℝ)
    (hreact : ∀ p : matchedLocalPk degree cells, ∀ M : ℝ, 0 ≤ M →
      (∀ i x, x ∈ cells i → |(p.val i).val x| ≤ M) → |matchedEnergy p z| ≤ C*M) :
    ∀ p : matchedLocalPk degree (fun i => similarityMap e c r '' cells i),
      ∀ M : ℝ, 0 ≤ M →
      (∀ i x, x ∈ similarityMap e c r '' cells i → |(p.val i).val x| ≤ M) →
      |matchedEnergy p ((r^(d-2))⁻¹ • similarityMatchedEquiv e c hr.ne' degree cells z)| ≤ C*M := by
  intro p M hM hbound
  obtain ⟨q,rfl⟩ := (similarityMatchedEquiv e c hr.ne' degree cells).surjective p
  rw [similarityMatched_compensated_pairing hd e c hr degree cells hc]
  exact hreact q M hM ((similarityMatched_bound_iff e c hr.ne' degree cells q M).mp hbound)

end Energy

/-- Actual image of the open domain, rather than its closed carrier. -/
def similarityImageOpen (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ}
    (hr : r ≠ 0) (Ω : TopologicalSpace.Opens (E d)) : TopologicalSpace.Opens (E d) :=
  ⟨similarityMap e c r '' (Ω : Set (E d)),
    (similarityHomeomorph e c hr).isOpenMap _ Ω.isOpen⟩

theorem similarityTransport_hasCompactSupport (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) {r : ℝ} (hr : r ≠ 0) {f : E d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (similarityTransport e c r f) :=
  hf.comp_homeomorph (similarityHomeomorph e c hr).symm

theorem similarityTransport_tsupport_subset (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) {r : ℝ} (hr : r ≠ 0) {f : E d → ℝ} (hf : HasCompactSupport f) :
    tsupport (similarityTransport e c r f) ⊆ similarityMap e c r '' tsupport f := by
  apply closure_minimal _ (hf.image (similarityMap_continuous e c r)).isClosed
  intro x hx
  refine ⟨similarityInv e c r x, ?_, similarityMap_inv e c hr x⟩
  apply subset_tsupport f
  exact hx

def similarityTestFunction (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) : TestFunction (similarityImageOpen e c hr Ω) ℝ ⊤ :=
  ⟨similarityTransport e c r (φ : E d → ℝ),
    similarityTransport_contDiff e c r φ.contDiff,
    similarityTransport_hasCompactSupport e c hr φ.hasCompactSupport,
    (similarityTransport_tsupport_subset e c hr φ.hasCompactSupport).trans
      (image_mono φ.tsupport_subset)⟩

@[simp] theorem similarityTestFunction_apply (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) {r : ℝ} (hr : r ≠ 0) (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (x : E d) :
    similarityTestFunction e c hr Ω φ x = φ (similarityInv e c r x) := rfl

def similarityTestLinear (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) (Ω : TopologicalSpace.Opens (E d)) :
    TestFunction Ω ℝ ⊤ →ₗ[ℝ] TestFunction (similarityImageOpen e c hr Ω) ℝ ⊤ where
  toFun := similarityTestFunction e c hr Ω
  map_add' φ ψ := by ext x; rfl
  map_smul' a φ := by ext x; rfl

theorem similarityTestFunction_nonnegative (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) {r : ℝ} (hr : r ≠ 0) (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (hφ : ∀ x, 0 ≤ φ x) :
    ∀ x, 0 ≤ similarityTestFunction e c hr Ω φ x := fun x => hφ _

theorem similarityTestFunction_at_map (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) {r : ℝ} (hr : r ≠ 0) (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (x : E d) :
    similarityTestFunction e c hr Ω φ (similarityMap e c r x) = φ x := by
  rw [similarityTestFunction_apply, similarityInv_map e c hr]

theorem similarityTestFunction_pointwise_bound_iff (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) {r : ℝ} (hr : r ≠ 0) (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (M : ℝ) :
    (∀ x, |similarityTestFunction e c hr Ω φ x| ≤ M) ↔ ∀ x, |φ x| ≤ M := by
  constructor
  · intro h x
    simpa only [similarityTestFunction_at_map] using h (similarityMap e c r x)
  · intro h x
    exact h (similarityInv e c r x)

theorem similarityTestFunction_gradient_bound (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) {r : ℝ} (hr : 0 < r) (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (M : ℝ)
    (hφ : ∀ x, ‖gradient (φ : E d → ℝ) x‖ ≤ M) :
    ∀ x, ‖gradient (similarityTestFunction e c hr.ne' Ω φ : E d → ℝ) x‖ ≤ r⁻¹*M := by
  intro x
  change ‖gradient (similarityTransport e c r (φ : E d → ℝ)) x‖ ≤ _
  rw [similarityTransport_gradient_norm e c hr (φ.contDiff.differentiable (by simp))]
  exact mul_le_mul_of_nonneg_left (hφ _) (inv_nonneg.mpr hr.le)

private theorem H01_test_mixed_integral (Ω : TopologicalSpace.Opens (E d))
    (φ ψ : TestFunction Ω ℝ ⊤) :
    H01_dirichlet Ω (H01_test Ω φ) (H01_test Ω ψ) =
      ∫ x : E d, inner ℝ (gradient (φ : E d → ℝ) x) (gradient (ψ : E d → ℝ) x) := by
  rw [H01_dirichlet_eq_integral]
  apply integral_congr_ae
  filter_upwards [testPairLinear_gradient_ae Ω φ, testPairLinear_gradient_ae Ω ψ] with x hx hy
  change inner ℝ ((testPairLinear Ω φ).2 x) ((testPairLinear Ω ψ).2 x) = _
  rw [hx,hy]

/-- Genuine Sobolev energy of the actual transported smooth tests. -/
theorem similarityTestFunction_dirichlet (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    (Ω : TopologicalSpace.Opens (E d)) (φ ψ : TestFunction Ω ℝ ⊤) :
    H01_dirichlet (similarityImageOpen e c hr.ne' Ω)
      (H01_test _ (similarityTestFunction e c hr.ne' Ω φ))
      (H01_test _ (similarityTestFunction e c hr.ne' Ω ψ)) =
      r^(d-2) * H01_dirichlet Ω (H01_test Ω φ) (H01_test Ω ψ) := by
  rw [H01_test_mixed_integral, H01_test_mixed_integral]
  exact similarityTransport_integral_energy hd e c hr
    (φ.contDiff.of_le (by simp)) (ψ.contDiff.of_le (by simp))

theorem similarityTestFunction_gradient_norm_sq (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) :
    ‖H01_gradient (similarityImageOpen e c hr.ne' Ω)
      (H01_test _ (similarityTestFunction e c hr.ne' Ω φ))‖^2 =
      r^(d-2) * ‖H01_gradient Ω (H01_test Ω φ)‖^2 := by
  rw [← H01_dirichlet_self_eq_norm_gradient_sq,
    similarityTestFunction_dirichlet hd e c hr,
    H01_dirichlet_self_eq_norm_gradient_sq]

section Words
variable [Fintype ι]

/-- Inverse words undo the outer letter first. Their order is forced by
the actual geometric composition, independently of transfer matrices. -/
def wordInvMap (F : ι → ChildSimilarity d) : (n : ℕ) → Word ι n → E d → E d
  | 0, _, x => x
  | n+1, w, x => wordInvMap F n (fun j => w j.succ) ((F (w 0)).inv x)

def wordTransport (F : ι → ChildSimilarity d) (n : ℕ) (w : Word ι n)
    (f : E d → ℝ) : E d → ℝ := fun x => f (wordInvMap F n w x)

@[simp] theorem wordInvMap_wordMap (F : ι → ChildSimilarity d)
    (n : ℕ) (w : Word ι n) (x : E d) :
    wordInvMap F n w (wordMap F n w x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change wordInvMap F n (fun j => w j.succ)
      ((F (w 0)).inv ((F (w 0)).apply (wordMap F n (fun j => w j.succ) x))) = x
    rw [ChildSimilarity.inv_apply, ih]

@[simp] theorem wordMap_wordInvMap (F : ι → ChildSimilarity d)
    (n : ℕ) (w : Word ι n) (x : E d) :
    wordMap F n w (wordInvMap F n w x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (F (w 0)).apply (wordMap F n (fun j => w j.succ)
      (wordInvMap F n (fun j => w j.succ) ((F (w 0)).inv x))) = x
    rw [ih, ChildSimilarity.apply_inv]

theorem wordMap_continuous (F : ι → ChildSimilarity d)
    (n : ℕ) (w : Word ι n) : Continuous (wordMap F n w) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    exact (similarityMap_continuous (F (w 0)).rotation (F (w 0)).translation
      (F (w 0)).ratio).comp (ih (fun j => w j.succ))

@[simp] theorem wordTransport_at_wordMap (F : ι → ChildSimilarity d)
    (n : ℕ) (w : Word ι n) (f : E d → ℝ) (x : E d) :
    wordTransport F n w f (wordMap F n w x) = f x := by
  simp only [wordTransport, wordInvMap_wordMap]

theorem wordTransport_succ (F : ι → ChildSimilarity d) (n : ℕ)
    (w : Word ι (n+1)) (f : E d → ℝ) :
    wordTransport F (n+1) w f =
      similarityTransport (F (w 0)).rotation (F (w 0)).translation (F (w 0)).ratio
        (wordTransport F n (fun j => w j.succ) f) := rfl

theorem wordTransport_contDiff (F : ι → ChildSimilarity d) (n : ℕ)
    (w : Word ι n) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (wordTransport F n w f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [wordTransport_succ]
    exact similarityTransport_contDiff _ _ _ (ih (fun j => w j.succ))

theorem wordTransport_contDiff_one (F : ι → ChildSimilarity d) (n : ℕ)
    (w : Word ι n) {f : E d → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (wordTransport F n w f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [wordTransport_succ]
    exact similarityTransport_contDiff_one _ _ _ (ih (fun j => w j.succ))

theorem wordTransport_totalDegree (F : ι → ChildSimilarity d) (n : ℕ)
    (w : Word ι n) {k : ℕ} {f : E d → ℝ} (hf : f ∈ totalDegreeSpace d k) :
    wordTransport F n w f ∈ totalDegreeSpace d k := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [wordTransport_succ]
    exact totalDegree_similarityTransport _ _ _ (ih (fun j => w j.succ))

theorem wordTransport_tsupport_subset (F : ι → ChildSimilarity d)
    (n : ℕ) (w : Word ι n) {f : E d → ℝ} (hf : HasCompactSupport f) :
    tsupport (wordTransport F n w f) ⊆ wordMap F n w '' tsupport f := by
  apply closure_minimal _ (hf.image (wordMap_continuous F n w)).isClosed
  intro x hx
  exact ⟨wordInvMap F n w x, subset_tsupport f hx, wordMap_wordInvMap F n w x⟩

theorem wordTransport_hasCompactSupport (F : ι → ChildSimilarity d)
    (n : ℕ) (w : Word ι n) {f : E d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (wordTransport F n w f) :=
  (hf.image (wordMap_continuous F n w)).of_isClosed_subset isClosed_closure
    (wordTransport_tsupport_subset F n w hf)

theorem wordTransport_cell_energy (hd : 2 ≤ d)
    (F : ι → ChildSimilarity d) (n : ℕ) (w : Word ι n)
    {S : Set (E d)} (hS : IsCompact S) {f g : E d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    physicalCellEnergy (wordMap F n w '' S) (wordTransport F n w f) (wordTransport F n w g) =
      wordWeight (fun i => (F i).ratio^(d-2)) w * physicalCellEnergy S f g := by
  induction n with
  | zero => simp [wordMap, wordTransport, wordInvMap, wordWeight] <;> rfl
  | succ n ih =>
    have himage : wordMap F (n+1) w '' S =
        similarityMap (F (w 0)).rotation (F (w 0)).translation (F (w 0)).ratio ''
          (wordMap F n (fun j => w j.succ) '' S) := by
      rw [Set.image_image]
      rfl
    rw [himage, wordTransport_succ, wordTransport_succ,
      similarityTransport_cell_energy hd _ _ (F (w 0)).ratioPos
        (hS.image (wordMap_continuous F n (fun j => w j.succ)))
        (wordTransport_contDiff_one F n _ hf) (wordTransport_contDiff_one F n _ hg),
      ih, wordWeight_cons, mul_assoc]

theorem wordTransport_gradient_norm (F : ι → ChildSimilarity d)
    (n : ℕ) (w : Word ι n) {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (x : E d) :
    ‖gradient (wordTransport F n w f) x‖ =
      (wordWeight (fun i => (F i).ratio) w)⁻¹ * ‖gradient f (wordInvMap F n w x)‖ := by
  induction n generalizing x with
  | zero => simp [wordTransport, wordInvMap, wordWeight] <;> rfl
  | succ n ih =>
    rw [wordTransport_succ,
      similarityTransport_gradient_norm _ _ (F (w 0)).ratioPos
        ((wordTransport_contDiff_one F n _ hf).differentiable (by norm_num)),
      ih, wordWeight_cons]
    simp only [wordInvMap, similarityInv, ChildSimilarity.inv, mul_inv_rev]
    ring

end Words

namespace ChildSimilarity

def polynomialEquiv (F : ChildSimilarity d) (k : ℕ) :
    totalDegreeSpace d k ≃ₗ[ℝ] totalDegreeSpace d k :=
  similarityPolynomialEquiv F.rotation F.translation F.ratioPos.ne' k

def matchedEquiv (F : ChildSimilarity d) (degree : ι → ℕ) (cells : ι → Set (E d)) :
    matchedLocalPk degree cells ≃ₗ[ℝ] matchedLocalPk degree (fun i => F.apply '' cells i) :=
  similarityMatchedEquiv F.rotation F.translation F.ratioPos.ne' degree cells

@[simp] theorem matchedEquiv_apply (F : ChildSimilarity d)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (p : matchedLocalPk degree cells) (i : ι) (x : E d) :
    ((F.matchedEquiv degree cells p).val i).val x = (p.val i).val (F.inv x) := rfl

theorem matched_energy [Fintype ι] (hd : 2 ≤ d) (F : ChildSimilarity d)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (hc : ∀ i, IsCompact (cells i)) (p q : matchedLocalPk degree cells) :
    matchedEnergy (F.matchedEquiv degree cells p) (F.matchedEquiv degree cells q) =
      F.ratio^(d-2) * matchedEnergy p q :=
  similarityMatched_energy hd F.rotation F.translation F.ratioPos degree cells hc p q

end ChildSimilarity
end RitzPk
