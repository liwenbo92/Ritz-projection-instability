import RitzPk.Analysis.InnerPkRitz

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

def physicalEssentialSup (Ω : TopologicalSpace.Opens (E d)) (v : H01 Ω) : ℝ≥0∞ :=
  eLpNorm (H01_value Ω v) ∞ (volume.restrict (Ω : Set (E d)))

theorem reaction_lower_bound (Ω : TopologicalSpace.Opens (E d)) (V : Submodule ℝ (H01 Ω))
    (R : H01 Ω →L[ℝ] H01 Ω)
    (hmem : ∀ w, R w ∈ V)
    (hvar : ∀ (w : H01 Ω) (v : V), H01_dirichlet Ω (R w) (v : H01 Ω) = H01_dirichlet Ω w (v : H01 Ω))
    (hfinite : ∀ v : V, physicalEssentialSup Ω (v : H01 Ω) ≠ ⊤)
    (z : V) {C A : ℝ} (hC : 0 < C)
    (hreact : ∀ v : V, |H01_dirichlet Ω (v : H01 Ω) (z : H01 Ω)| ≤
      C * (physicalEssentialSup Ω (v : H01 Ω)).toReal)
    (w : H01 Ω) (hsignal : A ≤ |H01_dirichlet Ω w (z : H01 Ω)|) :
    physicalEssentialSup Ω (R w) ≠ ⊤ ∧ A / C ≤ (physicalEssentialSup Ω (R w)).toReal := by
  refine ⟨hfinite ⟨R w,hmem w⟩, (div_le_iff₀ hC).mpr ?_⟩
  have h := hreact ⟨R w,hmem w⟩
  change |H01_dirichlet Ω (R w) (z : H01 Ω)| ≤ C * (physicalEssentialSup Ω (R w)).toReal at h
  rw [hvar w z] at h
  simpa only [mul_comm] using hsignal.trans h

section
variable {ι : Type*} [Fintype ι]

/-- Instantiate the conditional reaction implication on the actual full
physical polynomial space. No finite-dimensionality or output finiteness
is left as a hypothesis at this level. -/
theorem fullAffineP_reaction_lower_bound (hd : 2 ≤ d) (D : TopologicalSpace.Opens (E d))
    (hD : Bornology.IsBounded (D : Set (E d))) (degree : ι → ℕ) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (z : fullAffineP D degree cells hcell hbounded) {C A : ℝ} (hC : 0 < C)
    (hreact : ∀ v : fullAffineP D degree cells hcell hbounded,
      |H01_dirichlet D (v : H01 D) (z : H01 D)| ≤ C * (physicalEssentialSup D (v : H01 D)).toReal)
    (w : H01 D) (hsignal : A ≤ |H01_dirichlet D w (z : H01 D)|) :
    let R := fullAffinePRitz hd D hD degree cells hcell hbounded hcover
    physicalEssentialSup D (R w) ≠ ⊤ ∧ A / C ≤ (physicalEssentialSup D (R w)).toReal :=
  reaction_lower_bound D _ _ (fullAffinePRitz_mem hd D hD degree cells hcell hbounded hcover)
    (fullAffinePRitz_variational hd D hD degree cells hcell hbounded hcover)
    (fullAffineP_essentialSup_ne_top D degree cells hcell hbounded hcover) z hC hreact w hsignal

/-- Inner/ambient version, with no boundedness of Ω. The same complete
reaction must be proved on the entire actual extended trial space. -/
theorem innerAffineP_reaction_lower_bound (hd : 2 ≤ d) (D Ω : TopologicalSpace.Opens (E d))
    (h : D ≤ Ω) (hD : Bornology.IsBounded (D : Set (E d))) (degree : ι → ℕ)
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (z : extendedTrial D Ω h (fullAffineP D degree cells hcell hbounded)) {C A : ℝ} (hC : 0 < C)
    (hreact : ∀ v : extendedTrial D Ω h (fullAffineP D degree cells hcell hbounded),
      |H01_dirichlet Ω (v : H01 Ω) (z : H01 Ω)| ≤ C * (physicalEssentialSup Ω (v : H01 Ω)).toReal)
    (w : H01 Ω) (hsignal : A ≤ |H01_dirichlet Ω w (z : H01 Ω)|) :
    let R := innerAffinePRitz hd D Ω h hD degree cells hcell hbounded hcover
    physicalEssentialSup Ω (R w) ≠ ⊤ ∧ A / C ≤ (physicalEssentialSup Ω (R w)).toReal :=
  reaction_lower_bound Ω _ _ (innerAffinePRitz_mem hd D Ω h hD degree cells hcell hbounded hcover)
    (innerAffinePRitz_variational hd D Ω h hD degree cells hcell hbounded hcover)
    (extendedAffineP_essentialSup_ne_top D Ω h degree cells hcell hbounded hcover) z hC hreact w hsignal

end

/-- The elementary part of P35's two-candidate lemma. The two physical
candidates and their unit/smoothness/energy properties must be constructed
separately from the disjoint normalized profiles. -/
theorem two_candidate_norm_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : Y) : ‖(2 : ℝ) • a - b‖ / 3 ≤ max ‖a‖ ‖b‖ := by
  have h : ‖(2 : ℝ) • a - b‖ ≤ 2 * ‖a‖ + ‖b‖ := by
    calc
      _ ≤ ‖(2 : ℝ) • a‖ + ‖b‖ := norm_sub_le _ _
      _ = _ := by rw [norm_smul]; norm_num [Real.norm_eq_abs]
  have h2 : ‖(2 : ℝ) • a - b‖ ≤ 3 * max ‖a‖ ‖b‖ := by
    linarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
  linarith

end RitzPk
