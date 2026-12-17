import RitzPk.Completion.Geometry.PrismTile
import RitzMain.Geometry.BoundedExtension

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Prism.Tile
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open scoped NNReal Classical

variable {d : ℕ}

private def chosenInverse (S : Set (E d)) (f : E d → E d) (y : E d) : E d :=
  if h : ∃ x ∈ S, f x = y then h.choose else 0

private theorem chosen_spec {S : Set (E d)} {f : E d → E d}
    {y : E d} (hy : y ∈ f '' S) :
    chosenInverse S f y ∈ S ∧ f (chosenInverse S f y) = y := by
  change ∃ x ∈ S, f x = y at hy
  simp only [chosenInverse, dif_pos hy]
  exact hy.choose_spec

private theorem chosen_off {S : Set (E d)} {f : E d → E d}
    {y : E d} (hy : y ∉ f '' S) : chosenInverse S f y = 0 := by
  change ¬∃ x ∈ S, f x = y at hy
  simp only [chosenInverse, dif_neg hy]

private theorem inverse_bound {S : Set (E d)} {f : E d → E d}
    {k : ℝ} (hk : 0 < k)
    (hlower : ∀ x ∈ S, ∀ y ∈ S, k * dist x y ≤ dist (f x) (f y))
    {x y : E d} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ (1/k) * dist (f x) (f y) := by
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hk, mul_comm]
  exact hlower x hx y hy

private theorem chosen_lipschitz {S : Set (E d)} {f : E d → E d}
    {k : ℝ} (hk : 0 < k)
    (hlower : ∀ x ∈ S, ∀ y ∈ S, k * dist x y ≤ dist (f x) (f y)) :
    LipschitzOnWith ⟨1/k, (div_pos one_pos hk).le⟩ (chosenInverse S f) (f '' S) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h := inverse_bound hk hlower (chosen_spec hx).1 (chosen_spec hy).1
  rw [(chosen_spec hx).2, (chosen_spec hy).2] at h
  exact h

private theorem chosen_left {S : Set (E d)} {f : E d → E d}
    {k : ℝ} (hk : 0 < k)
    (hlower : ∀ x ∈ S, ∀ y ∈ S, k * dist x y ≤ dist (f x) (f y)) :
    LeftInvOn (chosenInverse S f) f S := by
  intro x hx
  have hpre := chosen_spec (mem_image_of_mem f hx)
  have h := inverse_bound hk hlower hpre.1 hx
  rw [hpre.2, dist_self, mul_zero] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

/-- The off-cell convention can introduce a jump. The compact image
is measurable, and the inverse equals a continuous extension there. -/
private theorem chosen_measurable {S : Set (E d)} {f : E d → E d}
    {J : ℝ≥0} (hS : IsCompact S) (hT : IsCompact (f '' S))
    (hJ : LipschitzOnWith J (chosenInverse S f) (f '' S)) :
    Measurable (chosenInverse S f) := by
  obtain ⟨R, hR, hbound⟩ := hS.isBounded.exists_pos_norm_le
  obtain ⟨_, _, hext⟩ := exists_bounded_lipschitz_extension_constant (E := E d)
  obtain ⟨g, heq, hg, _⟩ := hext (f '' S) (chosenInverse S f) J ⟨R, hR.le⟩ hJ
    (fun y hy => hbound _ (chosen_spec hy).1)
  have he : chosenInverse S f = (f '' S).indicator g := by
    funext y
    by_cases hy : y ∈ f '' S
    · rw [Set.indicator_of_mem hy, heq hy]
    · rw [Set.indicator_of_notMem hy, chosen_off hy]
  rw [he]
  exact hg.continuous.measurable.indicator hT.measurableSet

/-- A literal mapped tile for any two-sided metric parametrization of
the reference hull. No extension or regularity off the hull is assumed. -/
def parametric (b : AffineBasis (Fin (d+1)) ℝ (E d)) (f : E d → E d)
    {K : ℝ≥0} {k : ℝ} (hK : LipschitzOnWith K f (convexHull ℝ (range b)))
    (hk : 0 < k) (hlower : ∀ x ∈ convexHull ℝ (range b),
      ∀ y ∈ convexHull ℝ (range b), k * dist x y ≤ dist (f x) (f y)) :
    Tile d := by
  let S := convexHull ℝ (range b)
  have hS : IsCompact S := affineBasisHull_isCompact b
  have hT : IsCompact (f '' S) := hS.image_of_continuousOn hK.continuousOn
  have hJ := chosen_lipschitz hk hlower
  exact
    { T :=
        { cell := f '' S
          compactCell := hT
          refCell := S
          boundedRef := hS.isBounded
          forward := f
          inverse := chosenInverse S f
          mapsForward := fun _ hx => mem_image_of_mem f hx
          mapsInverse := fun _ hy => (chosen_spec hy).1
          leftInverse := chosen_left hk hlower
          rightInverse := fun _ hy => (chosen_spec hy).2
          forwardCont := hK.continuousOn
          inverseCont := hJ.continuousOn
          inverseMeasurable := chosen_measurable hS hT hJ }
      basis := b
      hull := rfl
      lip := ⟨K, hK⟩ }

variable (b : AffineBasis (Fin (d+1)) ℝ (E d)) (f : E d → E d) {K : ℝ≥0} {k : ℝ}
  (hK : LipschitzOnWith K f (convexHull ℝ (range b))) (hk : 0 < k)
  (hlower : ∀ x ∈ convexHull ℝ (range b),
    ∀ y ∈ convexHull ℝ (range b), k * dist x y ≤ dist (f x) (f y))

@[simp] theorem parametric_cell :
    (parametric b f hK hk hlower).T.cell = f '' convexHull ℝ (range b) := rfl

@[simp] theorem parametric_refCell :
    (parametric b f hK hk hlower).T.refCell = convexHull ℝ (range b) := rfl

@[simp] theorem parametric_forward :
    (parametric b f hK hk hlower).T.forward = f := rfl

@[simp] theorem parametric_basis :
    (parametric b f hK hk hlower).basis = b := rfl

theorem parametric_inverse_lipschitz :
    LipschitzOnWith ⟨1/k, (div_pos one_pos hk).le⟩
      (parametric b f hK hk hlower).T.inverse (parametric b f hK hk hlower).T.cell :=
  chosen_lipschitz hk hlower

theorem parametric_inverse_zero {y : E d} (hy : y ∉ f '' convexHull ℝ (range b)) :
    (parametric b f hK hk hlower).T.inverse y = 0 := chosen_off hy

theorem parametric_face (s : Finset (Fin (d+1))) :
    (parametric b f hK hk hlower).face s =
      f '' convexHull ℝ (b '' (s : Set (Fin (d+1)))) := rfl

end RitzPk.Completion.Geometry.Prism.Tile
