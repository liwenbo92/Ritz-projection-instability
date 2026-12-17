import RitzPk.Seeds.PhysicalFrame
import RitzMain.Realization.PhysicalSupportedCellEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology

variable {d : ℕ} {ι : Type*}

/-- Equality on a cell is equality on a neighbourhood at its interior
points. No derivative is assigned on the cell interfaces. -/
theorem gluedPk_gradient_on_interior
    {degree : ι → ℕ} {cells : ι → Set (E d)}
    (u : matchedLocalPk degree cells) (i : ι) {x : E d}
    (hx : x ∈ interior (cells i)) :
    gradient (gluedPk u) x = gradient (u.val i).val x := by
  have heq : gluedPk u =ᶠ[𝓝 x] (u.val i).val := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact gluedPk_on_cell u i (interior_subset hy)
  unfold gradient
  rw [heq.fderiv_eq]

variable [Fintype ι]

/-- A finite convex cell cover which fits the actual open domain covers
that domain almost everywhere by cell interiors. Internal cracks remain
part of the domain's complement; no regular-open replacement is used. -/
theorem fitted_cell_interiors_ae_eq_open
    (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (hc : ∀ i, IsCompact (cells i)) (hv : ∀ i, Convex ℝ (cells i))
    (hcover : (Ω : Set (E d)) ⊆ ⋃ i, cells i)
    (hfit : ∀ i, interior (cells i) ⊆ (Ω : Set (E d))) :
    (Ω : Set (E d)) =ᵐ[volume] ⋃ i, interior (cells i) := by
  have hi (i : ι) : ∀ᵐ x ∂volume,
      x ∈ cells i → x ∈ interior (cells i) := by
    apply (ae_restrict_iff' (hc i).measurableSet).mp
    rw [convex_restrictVolume_eq_interior (cells i) (hv i)]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hall : ∀ᵐ x ∂volume, ∀ i,
      x ∈ cells i → x ∈ interior (cells i) := ae_all_iff.mpr hi
  apply Filter.eventuallyEq_set.mpr
  filter_upwards [hall] with x hx
  constructor
  · intro hxΩ
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hxΩ)
    exact mem_iUnion.mpr ⟨i, hx i hxi⟩
  · intro hxI
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxI
    exact hfit i hxi

/-- The full bilinear energy, with every polynomial mode retained, is
the actual integral of the two assembled gradients on the original Ω. -/
theorem matchedEnergy_eq_glued_integral_on_open
    (Ω : TopologicalSpace.Opens (E d))
    {degree : ι → ℕ} {cells : ι → Set (E d)}
    (hc : ∀ i, IsCompact (cells i)) (hv : ∀ i, Convex ℝ (cells i))
    (hcover : (Ω : Set (E d)) ⊆ ⋃ i, cells i)
    (hfit : ∀ i, interior (cells i) ⊆ (Ω : Set (E d)))
    (hdis : Pairwise (fun i j =>
      Disjoint (interior (cells i)) (interior (cells j))))
    (u v : matchedLocalPk degree cells) :
    matchedEnergy u v = ∫ x in (Ω : Set (E d)),
      inner ℝ (gradient (gluedPk u) x) (gradient (gluedPk v) x) := by
  let f : E d → ℝ := fun x =>
    inner ℝ (gradient (gluedPk u) x) (gradient (gluedPk v) x)
  have hlocal (i : ι) : EqOn f
      (fun x => inner ℝ (gradient (u.val i).val x)
        (gradient (v.val i).val x)) (interior (cells i)) := by
    intro x hx
    dsimp [f]
    rw [gluedPk_gradient_on_interior u i hx,
      gluedPk_gradient_on_interior v i hx]
  have hint (i : ι) : IntegrableOn f (interior (cells i)) := by
    apply ((matchedEnergy_cell_integrable hc u v i).mono_set interior_subset).congr
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    exact (hlocal i hx).symm
  have heq := fitted_cell_interiors_ae_eq_open Ω cells hc hv hcover hfit
  calc
    matchedEnergy u v = ∑ i, ∫ x in interior (cells i),
        inner ℝ (gradient (u.val i).val x) (gradient (v.val i).val x) := by
      unfold matchedEnergy
      apply Finset.sum_congr rfl
      intro i _
      rw [convex_restrictVolume_eq_interior (cells i) (hv i)]
    _ = ∑ i, ∫ x in interior (cells i), f x := by
      apply Finset.sum_congr rfl
      intro i _
      exact (setIntegral_congr_fun isOpen_interior.measurableSet (hlocal i)).symm
    _ = ∫ x in ⋃ i, interior (cells i), f x :=
      (integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet)
        hdis hint).symm
    _ = ∫ x in (Ω : Set (E d)), f x :=
      (setIntegral_congr_set heq).symm

/-- The response frame's actual gauge energy is the full matched-field
energy. The gauge removes only one common constant, not child modes. -/
theorem physicalFrame_bare_eq_glued_integral
    (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ)
    (hc : ∀ i : G.Cell, IsCompact (G.cells i))
    (gate : G.FullTraceGate g k) (u v : G.Gauge g k) :
    (G.responseFrame g k hc gate).bare u v =
      ∫ x in (G.frame : Set (E d)),
        inner ℝ (gradient (gluedPk u.val) x) (gradient (gluedPk v.val) x) := by
  change matchedEnergy u.val v.val = _
  exact matchedEnergy_eq_glued_integral_on_open G.frame hc
    (fun _ => convex_convexHull ℝ _)
    (simplicialTopCellHull_cover G.frame G.frameMesh.complex
      G.frameMesh.finite_faces G.frameMesh.carrier_eq)
    G.frameMesh.interior_fit
    (physicalTopCellInteriors_pairwise_disjoint G.frameMesh.complex) u.val v.val

/-- Equality on the same actual open frame preserves the complete
bilinear energy, even when the two finite cell partitions differ. -/
theorem physicalFrame_bare_eq_of_glued_eqOn
    (G₁ G₂ : PhysicalFrameGeometry d)
    (g₁ : G₁.TraceGeometry) (g₂ : G₂.TraceGeometry) (k₁ k₂ : ℕ)
    (hc₁ : ∀ i : G₁.Cell, IsCompact (G₁.cells i))
    (hc₂ : ∀ i : G₂.Cell, IsCompact (G₂.cells i))
    (gate₁ : G₁.FullTraceGate g₁ k₁) (gate₂ : G₂.FullTraceGate g₂ k₂)
    (hframe : G₁.frame = G₂.frame)
    (u₁ v₁ : G₁.Gauge g₁ k₁) (u₂ v₂ : G₂.Gauge g₂ k₂)
    (hu : EqOn (gluedPk u₁.val) (gluedPk u₂.val) (G₁.frame : Set (E d)))
    (hv : EqOn (gluedPk v₁.val) (gluedPk v₂.val) (G₁.frame : Set (E d))) :
    (G₁.responseFrame g₁ k₁ hc₁ gate₁).bare u₁ v₁ =
      (G₂.responseFrame g₂ k₂ hc₂ gate₂).bare u₂ v₂ := by
  rw [physicalFrame_bare_eq_glued_integral,
    physicalFrame_bare_eq_glued_integral]
  have hgrad {a b : E d → ℝ} (hab : EqOn a b (G₁.frame : Set (E d)))
      {x : E d} (hx : x ∈ (G₁.frame : Set (E d))) :
      gradient a x = gradient b x := by
    have heq : a =ᶠ[𝓝 x] b := by
      filter_upwards [G₁.frame.isOpen.mem_nhds hx] with y hy
      exact hab hy
    unfold gradient
    rw [heq.fderiv_eq]
  calc
    (∫ x in (G₁.frame : Set (E d)),
        inner ℝ (gradient (gluedPk u₁.val) x) (gradient (gluedPk v₁.val) x)) =
      ∫ x in (G₁.frame : Set (E d)),
        inner ℝ (gradient (gluedPk u₂.val) x) (gradient (gluedPk v₂.val) x) := by
      apply setIntegral_congr_fun G₁.frame.isOpen.measurableSet
      intro x hx
      dsimp only
      rw [hgrad hu hx, hgrad hv hx]
    _ = _ := by rw [hframe]

end RitzPk.Completion
