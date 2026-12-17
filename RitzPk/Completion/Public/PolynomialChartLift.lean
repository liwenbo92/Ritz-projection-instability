import RitzPk.Completion.Public.StagewiseLinks
import RitzPk.Completion.Public.PersistentHistoryData
import RitzPk.Completion.Geometry.FaithfulLiftH01

/-! A matched chart gives an isomorphism of the full spaces over
different domains. It does not identify two isotropic Ritz operators. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev Set MeasureTheory Geometry.FaithfulLift
open scoped NNReal ENNReal Classical

variable {d : ℕ} {Ω D : TopologicalSpace.Opens (E d)}
  {U : MappedMesh Ω} {V : MappedMesh D} {K : ℝ≥0}

structure ChartLift (U : MappedMesh Ω) (V : MappedMesh D)
    (f : Fin U.n ≃ Fin V.n) (K : ℝ≥0) where
  home : E d ≃ₜ E d
  image : home '' (Ω : Set (E d)) = (D : Set (E d))
  lip : LipschitzWith K home
  invLip : LipschitzWith K home.symm
  image_cell : ∀ i, home '' (U.T i).cell = (V.T (f i)).cell
  -- The physical chart may normalize a shrinking raw reference simplex.
  changeRef : Fin U.n → E d ≃ᵃ[ℝ] E d
  coordinate : ∀ i x, x ∈ (U.T i).cell →
    changeRef i ((U.T i).inverse x) = (V.T (f i)).inverse (home x)

namespace ChartLift
variable {f : Fin U.n ≃ Fin V.n} (Z : ChartLift U V f K)

theorem coordinates (i : Fin U.n) {y : E d} (hy : y ∈ (V.T (f i)).cell) :
    Z.home.symm y ∈ (U.T i).cell ∧
      (U.T i).inverse (Z.home.symm y) =
        (Z.changeRef i).symm ((V.T (f i)).inverse y) := by
  rw [← Z.image_cell] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [Z.home.symm_apply_apply, ← Z.coordinate i x hx, AffineEquiv.symm_apply_apply]
  exact ⟨hx, rfl⟩

def reverse : ChartLift V U f.symm K where
  home := Z.home.symm
  image := image_symm Z.home Z.image
  lip := Z.invLip
  invLip := Z.lip
  image_cell j := by
    obtain ⟨i, rfl⟩ := f.surjective j
    rw [f.symm_apply_apply, ← Z.image_cell, Set.image_image]
    ext x
    simp [Set.mem_image, Function.comp_apply]
  changeRef j := (Z.changeRef (f.symm j)).symm
  coordinate j x hx := by
    obtain ⟨i, rfl⟩ := f.surjective j
    simp only [f.symm_apply_apply]
    exact (Z.coordinates i hx).2.symm

/-- The general moving-space substitution lemma is used twice, with
inverse affine maps. This is valid in unscaled or normalized coordinates. -/
def link : PolynomialStagewise.Link U V where
  e := Z.home
  image := Z.image
  L := K
  lip := Z.lip
  invLip := Z.invLip
  parent := f.symm
  chart j := (Z.changeRef (f.symm j)).symm.toAffineMap
  coordinates j x hx := by
    obtain ⟨i, rfl⟩ := f.surjective j
    simp only [f.symm_apply_apply]
    exact Z.coordinates i hx

def transport (k : ℕ) : FullSpaceTransport U V k := Z.link.transport k

theorem norm_bound (k : ℕ) (u : H01 Ω) :
    ‖(Z.transport k).map u‖ ≤ graphCost d K * ‖u‖ :=
  (push_exists Z.home Z.image Z.lip Z.invLip u).choose_spec.2

def full (k : ℕ) : FullSpaceEquivalence U V k where
  forward := Z.transport k
  backward := Z.reverse.transport k
  leftInverse := by
    apply ContinuousLinearMap.ext
    intro u
    exact push_inverse Z.home Z.image Z.lip Z.invLip Z.reverse.image u
  rightInverse := by
    apply ContinuousLinearMap.ext
    intro u
    exact push_inverse Z.home.symm Z.reverse.image Z.invLip Z.lip Z.image u
  physicalInverse := rfl
  physicalForward := rfl

end ChartLift
end RitzPk.Completion.Public.PolynomialHistory
