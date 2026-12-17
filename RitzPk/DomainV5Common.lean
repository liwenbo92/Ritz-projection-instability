import RitzPk.DomainV5Layer

noncomputable section
set_option autoImplicit false
namespace RitzPk.DomainV5
open Completion Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set
open Completion.Geometry Completion.Geometry.PersistentReference
open Completion.Geometry.PersistentFixed Completion.Geometry.PersistentFrozen
open Completion.Inputs
open scoped Topology Classical ENNReal Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {R : FixedRealization Ω} {O : Order R.mesh} {N : ℕ}

theorem source_heq {D : TopologicalSpace.Opens (E d)}
    {w : TestFunction D ℝ ⊤} {v : TestFunction Ω ℝ ⊤}
    (hd : D = Ω) (he : HEq w v) : (w : E d → ℝ) = (v : E d → ℝ) := by
  subst D
  rw [eq_of_heq he]

def CommonLayer (R : FixedRealization Ω) (hd3 : 3 ≤ d) (ell ε : ℝ) : Prop :=
    ∃ U : CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
      ∃ C : StructuralConstants d Ω, tsupport U.value ⊆ C.support ∧
      ∃ V D₀ : ℝ, 0 < V ∧ 0 < D₀ ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily Ω k (by omega) .nonnegative C ell Λ ν,
          FixedInputGrowth F U.u ∧ F.Exact ∧ F.LiteralSpaceNested ∧ Sites F ∧ ∃ X : FixedFamilyExtras R k (by omega) C ell Λ ν F,
            ∃ L : BoundaryLayerGeometry X.mesh, L.constant ≤ V ∧ ∀ j, Canonical (X.mesh j) D₀

/- Keep the actual Selected row in the proof of GridAffinity.common_input. -/
set_option maxHeartbeats 3000000 in
theorem common_layer (h : GridAffinity R O N) (hd3 : 3 ≤ d)
    (hv : LinearLayerVolume Ω) (ell ε : ℝ) (hell : 0 < ell) (hε : 0 < ε) :
    CommonLayer R hd3 ell ε := by
  obtain ⟨l,I,hinit⟩ := Plateau.reservoir (by omega : 0 < d) R O N
  let hd : 2 ≤ d := by omega
  obtain ⟨G⟩ := degreeBanks_exists hd I
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀one : ε₀ ≤ 1 := min_le_right _ _
  have hsmall : ε₀ / 3 ≤ ε := by
    have hle : ε₀ ≤ ε := min_le_left _ _
    linarith
  let U := G.commonInput hd3 ε₀ ε hε₀ hε₀one hε.le hsmall
  refine ⟨U, ?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ s =>
    obtain ⟨P⟩ := familyData_exists hd (G.bank s) (G.birth s)
    obtain ⟨V,hV,hL⟩ := h.layer_on_frozen_rows hd hv l hinit P
    obtain ⟨D₀,h0,hmetrics⟩ := row_metric hd (G.bank s) (G.birth s)
    refine ⟨P.constants, G.commonInput_support hd3 ε₀ ε hε₀ hε₀one hε.le hsmall, V,D₀,hV,h0,?_⟩
    intro Λ ν hΛ hν
    obtain ⟨M,hM⟩ := rowSlopeThreshold_exists (G.bank s).frozen.rho ν
    obtain ⟨t,ht⟩ := retainedRow_unbounded (G.shifts ε₀ hε₀) s M
    let row := retainedRow (G.shifts ε₀ hε₀) s t
    have hslope : RowSlopeAdmissible (G.bank s).frozen.rho ν row := hM row ht
    have henergy : RowEnergyAdmissible (G.bank s).frozen.energy
        (G.bank s).frozen.normBase ε₀ row :=
      energyRowShift_admissible (fun i => (G.bank i).frozen.energy)
        (fun i => (G.bank i).frozen.normBase)
        (fun i => (zero_lt_one.trans (G.bank i).frozen.normBase_gt_one).le)
        ε₀ hε₀ s t
    obtain ⟨mStar,hmStar,hStar⟩ := exists_admissible_start P.b 0
    obtain ⟨Ngrade,hNgrade⟩ := tail_grading_threshold
      (a := P.a) (b := P.b) (Λ := Λ)
      (G.bank s).frozen.rho_pos (G.bank s).frozen.rho_lt_one hν
      mStar row hslope
    obtain ⟨Ngrowth,hNgrowth⟩ :=
      G.row_fixedInput_growth_tail hd3 ε₀ ε hε₀ hε₀one hε.le hsmall s t
    let N := max Ngrade Ngrowth
    obtain ⟨S⟩ := P.selected_exists row N mStar ell Λ ν ε₀ hell hΛ hν
      hε₀.le hε₀one henergy hStar (hNgrade N (le_max_left _ _))
    have hgap (i j : ℕ) (hij : i < j) :
        (tailClock row N).level i + 2 ≤ (tailClock row N).level j := by
      rw [tailClock_level,tailClock_level]
      have hp : 0 < 2^(row+1) := by positivity
      have hh : 2*(2*i+N)+1+2 ≤ 2*(2*j+N)+1 := by omega
      have ha := Nat.mul_le_mul_left (2^(row+1)) hh
      rw [Nat.mul_add] at ha
      omega
    obtain ⟨L,hl⟩ := hL (tailClock row N)
    refine ⟨S.family, ?_, (S.extras hk).exactDomain, ?_, ?_, S.extras hk, L,hl,hmetrics (tailClock row N)⟩
    case refine_2 =>
      intro i j hij
      simp only [S.ambientSpace_eq]
      exact fullSpace_monotone hd (G.bank s) (G.birth s) (tailClock row N) (s+1) hij
    case refine_3 =>
      apply row_sites (G := G.bank s) (A := G.birth s) (tailClock row N) hgap _ rfl
      intro j
      exact source_heq (show (S.family.stage j).trial.D = Ω from
        (S.extras hk).exactDomain j) (S.source_eq j)
    intro J hJ
    have hstage : S.family.stage J = G.rowStage ε₀ hε₀ s t N J := S.stage_eq J
    change ((G.bank s).frozen.signal / (G.bank s).frozen.reaction) *
      (G.bank s).frozen.gamma ^ J ≤ _
    -- The domain inclusion depends on the stage. Transport both
    -- together before evaluating the common input.
    have hop (A B : PhysicalStage d (s+1)) (he : A = B)
        (hA : A.trial.D ≤ Ω) (hB : B.trial.D ≤ Ω) :
        A.ambientOperator Ω hA hd = B.ambientOperator Ω hB hd := by
      cases he
      rfl
    rw [hop _ _ hstage (S.family.inner J) (le_refl Ω)]
    exact hNgrowth N (le_max_right _ _) J

theorem lipschitzLayer (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ R : FixedRealization Ω, Situated R hd ∧
    ∀ hd3 : 3 ≤ d, SeriesLayer R hd ∧
      ∀ ell ε : ℝ, 0 < ell → 0 < ε → CommonLayer R hd3 ell ε := by
  have hFrame := Annular.raw_frames hd hΩ hne hLip
  obtain ⟨R,O,hann⟩ := Annular.from_layouts hd (Annular.HasRawFrames.layouts hd hFrame)
  exact ⟨R,situated hd hann.grid,fun hd3 =>
    ⟨seriesLayer hd3 hann.grid,common_layer hann.grid hd3 (RegularBoundaryVolume.linear R)⟩⟩

end RitzPk.DomainV5
