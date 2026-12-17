import RitzMain.Realization.H01FiniteDimensionalEssentialSup

/-! True essential-supremum continuity on each fixed physical mesh. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

theorem simplicialFullP1_essentialSup_ne_top
    (Ω : TopologicalSpace.Opens (E d))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (u : simplicialFullP1 Ω R) :
    eLpNorm (H01_value Ω (u : H01 Ω)) ∞ (volume.restrict (Ω : Set (E d))) ≠ ⊤ := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  have hcell (s : simplicialTopCells R) :
      ∃ a : E d →ᵃ[ℝ] ℝ, H01_value Ω (u : H01 Ω) =ᵐ[volume.restrict (simplicialTopCellHull R s)] a :=
    (mem_simplicialFullP1_iff Ω R (u : H01 Ω)).mp u.property s.val s.property.1 s.property.2
  choose a ha using hcell
  have hb (s : simplicialTopCells R) : ∃ C : ℝ,
      ∀ x ∈ simplicialTopCellHull R s, ‖a s x‖ ≤ C :=
    (simplicialTopCellHull_isCompact R s).exists_bound_of_continuousOn
      (a s).continuous_of_finiteDimensional.continuousOn
  choose C hC using hb
  let M := ∑ s, max 0 (C s)
  have hle (s : simplicialTopCells R) : C s ≤ M :=
    (le_max_right 0 (C s)).trans (Finset.single_le_sum (fun t _ => le_max_left 0 (C t))
      (Finset.mem_univ s))
  have hAll : ∀ᵐ x ∂(volume : Measure (E d)), ∀ s, x ∈ simplicialTopCellHull R s →
      H01_value Ω (u : H01 Ω) x = a s x :=
    ae_all_iff.mpr fun s => (ae_restrict_iff' (simplicialTopCellHull_measurableSet R s)).mp (ha s)
  have h : ∀ᵐ x ∂volume.restrict (Ω : Set (E d)), ‖H01_value Ω (u : H01 Ω) x‖ ≤ M := by
    apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    filter_upwards [hAll, simplicialTopCellHull_ae_cover Ω R hfinite hspace] with x hx hxc hxΩ
    obtain ⟨s, hs⟩ := hxc hxΩ
    rw [hx s hs]
    exact (hC s x hs).trans (hle s)
  rw [eLpNorm_exponent_top]
  exact ((eLpNormEssSup_le_of_ae_bound h).trans_lt ENNReal.ofReal_lt_top).ne

def simplicialRitzLpTop (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) :
    H01 Ω →L[ℝ] Lp ℝ ∞ (volume.restrict (Ω : Set (E d))) := by
  letI := simplicialFullP1_finiteDimensional Ω R hfinite hspace
  exact (H01_finiteDimensionalLpTop Ω (simplicialFullP1 Ω R)
    (simplicialFullP1_essentialSup_ne_top Ω R hfinite hspace)).comp
      ((simplicialRitz hd Ω hΩ R hfinite hspace).codRestrict _
        (simplicialRitz_mem hd Ω hΩ R hfinite hspace))

theorem simplicialRitzLpTop_ae (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (w : H01 Ω) :
    simplicialRitzLpTop hd Ω hΩ R hfinite hspace w =ᵐ[volume.restrict (Ω : Set (E d))]
      H01_value Ω (simplicialRitz hd Ω hΩ R hfinite hspace w) :=
  @H01_finiteDimensionalLpTop_ae d Ω (simplicialFullP1 Ω R)
    (simplicialFullP1_finiteDimensional Ω R hfinite hspace)
    (simplicialFullP1_essentialSup_ne_top Ω R hfinite hspace)
    ⟨_, simplicialRitz_mem hd Ω hΩ R hfinite hspace w⟩

theorem simplicialRitzLpTop_norm (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (w : H01 Ω) :
    ‖simplicialRitzLpTop hd Ω hΩ R hfinite hspace w‖ =
      (eLpNorm (H01_value Ω (simplicialRitz hd Ω hΩ R hfinite hspace w)) ∞
        (volume.restrict (Ω : Set (E d)))).toReal :=
  @H01_finiteDimensionalLpTop_norm d Ω (simplicialFullP1 Ω R)
    (simplicialFullP1_finiteDimensional Ω R hfinite hspace)
    (simplicialFullP1_essentialSup_ne_top Ω R hfinite hspace)
    ⟨_, simplicialRitz_mem hd Ω hΩ R hfinite hspace w⟩

theorem innerSimplicialFullP1_essentialSup_ne_top
    (Ω D : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (D : Set (E d))) (u : innerSimplicialFullP1 D Ω h R) :
    eLpNorm (H01_value Ω (u : H01 Ω)) ∞ (volume.restrict (Ω : Set (E d))) ≠ ⊤ := by
  obtain ⟨v, hv, heq⟩ := u.property
  change H01_inclusion h v = (u : H01 Ω) at heq
  rw [← heq, ← H01_value_eLpNorm_eq_restrict, H01_inclusion_value, H01_value_eLpNorm_eq_restrict]
  exact simplicialFullP1_essentialSup_ne_top D R hfinite hspace ⟨v, hv⟩

theorem innerSimplicialFullP1_finiteDimensional
    (Ω D : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (D : Set (E d))) :
    FiniteDimensional ℝ (innerSimplicialFullP1 D Ω h R) := by
  letI := simplicialFullP1_finiteDimensional D R hfinite hspace
  change FiniteDimensional ℝ ((simplicialFullP1 D R).map (H01_inclusion h).toLinearMap)
  infer_instance

def innerSimplicialRitzLpTop (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (D : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (D : Set (E d))) :
    H01 Ω →L[ℝ] Lp ℝ ∞ (volume.restrict (Ω : Set (E d))) := by
  letI := innerSimplicialFullP1_finiteDimensional Ω D h R hfinite hspace
  exact (H01_finiteDimensionalLpTop Ω (innerSimplicialFullP1 D Ω h R)
    (innerSimplicialFullP1_essentialSup_ne_top Ω D h R hfinite hspace)).comp
      ((innerSimplicialRitz hd Ω hΩ D h R hfinite hspace).codRestrict _
        (innerSimplicialRitz_mem hd Ω hΩ D h R hfinite hspace))

theorem innerSimplicialRitzLpTop_ae (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (D : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (D : Set (E d))) (w : H01 Ω) :
    innerSimplicialRitzLpTop hd Ω hΩ D h R hfinite hspace w =ᵐ[volume.restrict (Ω : Set (E d))]
      H01_value Ω (innerSimplicialRitz hd Ω hΩ D h R hfinite hspace w) :=
  @H01_finiteDimensionalLpTop_ae d Ω (innerSimplicialFullP1 D Ω h R)
    (innerSimplicialFullP1_finiteDimensional Ω D h R hfinite hspace)
    (innerSimplicialFullP1_essentialSup_ne_top Ω D h R hfinite hspace)
    ⟨_, innerSimplicialRitz_mem hd Ω hΩ D h R hfinite hspace w⟩

theorem innerSimplicialRitzLpTop_norm (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (D : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (D : Set (E d))) (w : H01 Ω) :
    ‖innerSimplicialRitzLpTop hd Ω hΩ D h R hfinite hspace w‖ =
      (eLpNorm (H01_value Ω (innerSimplicialRitz hd Ω hΩ D h R hfinite hspace w)) ∞
        (volume.restrict (Ω : Set (E d)))).toReal :=
  @H01_finiteDimensionalLpTop_norm d Ω (innerSimplicialFullP1 D Ω h R)
    (innerSimplicialFullP1_finiteDimensional Ω D h R hfinite hspace)
    (innerSimplicialFullP1_essentialSup_ne_top Ω D h R hfinite hspace)
    ⟨_, innerSimplicialRitz_mem hd Ω hΩ D h R hfinite hspace w⟩

end RitzMain.Analysis.Sobolev
