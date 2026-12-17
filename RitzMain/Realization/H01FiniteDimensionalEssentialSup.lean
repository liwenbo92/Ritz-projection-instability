import RitzMain.Analysis.H01DomainNorms
import RitzMain.Analysis.SimplicialRitz

/-!
A fixed finite-dimensional Sobolev range with essentially bounded values
has a continuous inclusion into the actual restricted L∞ space. The
linear map uses the same almost-everywhere function classes.
-/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

private theorem H01_value_memLp_top (Ω : TopologicalSpace.Opens (E d))
    (u : H01 Ω)
    (h : eLpNorm (H01_value Ω u) ∞ (volume.restrict (Ω : Set (E d))) ≠ ⊤) :
    MemLp (H01_value Ω u) ∞ (volume.restrict (Ω : Set (E d))) :=
  ⟨(Lp.aestronglyMeasurable (H01_value Ω u)).mono_measure Measure.restrict_le_self,
    lt_top_iff_ne_top.mpr h⟩

def H01_finiteDimensionalLpTop
    (Ω : TopologicalSpace.Opens (E d)) (V : Submodule ℝ (H01 Ω))
    [FiniteDimensional ℝ V]
    (hV : ∀ v : V, eLpNorm (H01_value Ω (v : H01 Ω)) ∞
      (volume.restrict (Ω : Set (E d))) ≠ ⊤) :
    V →L[ℝ] Lp ℝ ∞ (volume.restrict (Ω : Set (E d))) := by
  let ν := (volume : Measure (E d)).restrict (Ω : Set (E d))
  let F (v : V) := H01_value_memLp_top Ω (v : H01 Ω) (hV v)
  let L : V →ₗ[ℝ] Lp ℝ ∞ ν :=
    { toFun := fun v => (F v).toLp (H01_value Ω (v : H01 Ω))
      map_add' := by
        intro a b
        apply Lp.ext
        have h := Lp.coeFn_add (H01_value Ω (a : H01 Ω)) (H01_value Ω (b : H01 Ω))
        rw [← (H01_value Ω).map_add] at h
        have hr := h.filter_mono (ae_mono (Measure.restrict_le_self (s := (Ω : Set (E d)))))
        filter_upwards [(F (a + b)).coeFn_toLp, (F a).coeFn_toLp, (F b).coeFn_toLp,
          Lp.coeFn_add ((F a).toLp _) ((F b).toLp _), hr] with x hsum ha hb hc hd
        change _ = _ at hsum ha hb
        rw [hsum, hc, Pi.add_apply, ha, hb]
        exact hd
      map_smul' := by
        intro r a
        apply Lp.ext
        have h := Lp.coeFn_smul r (H01_value Ω (a : H01 Ω))
        rw [← (H01_value Ω).map_smul] at h
        have hr := h.filter_mono (ae_mono (Measure.restrict_le_self (s := (Ω : Set (E d)))))
        filter_upwards [(F (r • a)).coeFn_toLp, (F a).coeFn_toLp,
          Lp.coeFn_smul r ((F a).toLp _), hr] with x hs ha hc hd
        simp only [RingHom.id_apply]
        rw [hs, hc, Pi.smul_apply, ha]
        exact hd }
  have hL : Continuous (L : V → Lp ℝ ∞ ν) :=
    LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := V) (F' := Lp ℝ ∞ ν) L
  exact ⟨L, hL⟩

theorem H01_finiteDimensionalLpTop_ae
    (Ω : TopologicalSpace.Opens (E d)) (V : Submodule ℝ (H01 Ω)) [FiniteDimensional ℝ V]
    (hV : ∀ v : V, eLpNorm (H01_value Ω (v : H01 Ω)) ∞
      (volume.restrict (Ω : Set (E d))) ≠ ⊤) (v : V) :
    H01_finiteDimensionalLpTop Ω V hV v =ᵐ[volume.restrict (Ω : Set (E d))]
      H01_value Ω (v : H01 Ω) :=
  (H01_value_memLp_top Ω (v : H01 Ω) (hV v)).coeFn_toLp

theorem H01_finiteDimensionalLpTop_norm
    (Ω : TopologicalSpace.Opens (E d)) (V : Submodule ℝ (H01 Ω)) [FiniteDimensional ℝ V]
    (hV : ∀ v : V, eLpNorm (H01_value Ω (v : H01 Ω)) ∞
      (volume.restrict (Ω : Set (E d))) ≠ ⊤) (v : V) :
    ‖H01_finiteDimensionalLpTop Ω V hV v‖ =
      (eLpNorm (H01_value Ω (v : H01 Ω)) ∞ (volume.restrict (Ω : Set (E d)))).toReal :=
  Lp.norm_toLp _ (H01_value_memLp_top Ω (v : H01 Ω) (hV v))

end RitzMain.Analysis.Sobolev
