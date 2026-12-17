import RitzPk.Completion.Public.SuppliedScheduleAsymptotics

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open RitzMain.Analysis.ScaleSelection Geometry.FixedGrid
open scoped Classical ENNReal Distributions Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Enlargement retains the same entire preparation hierarchy and all
later approximation, rather than choosing one favorable prepared level. -/
def enlarge_refinementTests (B : MappedCatalogue Ω) (k : ℕ)
    (tests : DenseTests Ω) (q q' : ℕ→ℕ) (hq : ∀ i,q i≤q' i)
    (A : AllLaterRefinementTests B k tests q) : AllLaterRefinementTests B k tests q' where
  mesh := A.mesh
  original := A.original
  inclusion := A.inclusion
  allLater i m hm := A.allLater i m ((hq i).trans hm)

/-- Source-level M09 producer retaining the same actual selected mesh,
full physical source, and full-H01 approximation/convergence. -/
theorem selected_completion_from_seed
    (S : EnclosedSeed d k) (hd : 2≤d) (hk : 1≤k)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized)
    (hne : (Ω:Set (E d)).Nonempty) (ell : ℝ) (hell : 0<ell)
    (sizeBound : ∀ i,(B.realization i).mesh.maxDiameter≤ell) :
    ∃ C : StructuralConstants d Ω, ∀ requested : ℕ→ℕ,
      ∀ Λ ν : ℝ, 0<Λ → 1<ν →
      ∃ F : StrongFamily Ω k hd .real C ell Λ ν,
        Nonempty (SelectedRefiningCompletion B F requested) := by
  obtain ⟨C,a,b,α,ρ,β,ha,hb,hα,hα1,hρ,hρ1,hβ,tests,hproduce⟩ :=
    supplied_prepared_sources_from_seed S hk hd B normalized hne ell hell sizeBound
  refine ⟨C,?_⟩
  intro requested Λ ν hΛ hν
  obtain ⟨q,hrequested,A,hA,hprepared⟩ := hproduce requested
  let q' := catalogueObligation ell (fun i => (B.realization i).mesh.minDiameter) q
  have hqq' (i : ℕ) : q i≤q' i := catalogueObligation_requested ell _ q i
  let A' := enlarge_refinementTests B k tests q q' hqq' A
  let index := slowIndex q'
  have hindex : Tendsto index atTop atTop := slowIndex_cofinal q'
  let barrier := cumulativeBarrier q' 0
  let α' : ℝ := α*Real.exp (-(barrier : ℝ))
  let τ : ℝ := ρ/Real.exp 1
  have hα' : 0<α' := mul_pos hα (Real.exp_pos _)
  have hexp1 : Real.exp (-(barrier : ℝ))≤1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg barrier))
  have hα'1 : α'≤1 := by
    simpa only [one_mul] using mul_le_mul hα1 hexp1 (Real.exp_pos _).le zero_le_one
  have hτ : 0<τ := div_pos hρ (Real.exp_pos 1)
  have hτ1 : τ<1 := (div_lt_one (Real.exp_pos 1)).mpr
    (hρ1.trans (Real.one_lt_exp_iff.mpr zero_lt_one))
  obtain ⟨start,hstart,hsmall⟩ := exists_admissible_start b barrier
  obtain ⟨offset,slope,hoffset,hslope,hselected,henergy⟩ :=
    linearLevel_exists (a:=α'*ell) (b:=b*ell) (ρ:=τ) (B:=β)
      (mul_pos hα' hell) (mul_pos hb hell) hτ hτ1 (zero_lt_one.trans hβ).le hΛ hν start
  have hslope1 : 1≤ slope := by omega
  let level := linearLevel offset slope
  have hready' (J : ℕ) : q' (index J)≤level J :=
    selected_level_ready q' offset slope (hstart.trans hoffset) hslope1 J
  have hready (J : ℕ) : q (index J)≤level J := (hqq' _).trans (hready' J)
  let P (J : ℕ) := Classical.choice (hprepared (index J) (level J) J (hready J))
  have hmin (J : ℕ) : (α'*ell)*dyadic (level J)*τ^J≤
      (P J).completion.finalMesh.minDiameter := by
    have hp := preparedSource_selected_minimum hd C B ell hell q J (level J)
      a b α ρ β hα hρ (P J)
    convert hp using 1 <;> dsimp only [α',barrier,q',τ] <;> ring
  have hmax (J : ℕ) : (P J).completion.finalMesh.maxDiameter≤(b*ell)*dyadic (level J) := by
    have hh := (preparedSource_maximum hd C _ _ _ k a b α ρ β (P J)).trans
      (mul_le_mul_of_nonneg_left (sizeBound (index J)) (mul_pos hb (dyadic_pos _)).le)
    exact hh.trans_eq (by ring)
  have hμsmall (J : ℕ) : (P J).completion.finalMesh.minDiameter≤ell := by
    have hlev : start≤level J := hoffset.trans (Nat.le_add_right _ _)
    have hsmall' : b*dyadic (level J)≤1 :=
      ((mul_le_mul_of_nonneg_left (dyadic_le_of_le hlev) hb.le).trans hsmall).trans (by norm_num)
    have hu := (P J).completion.finalMesh.minDiameter_le_maxDiameter.trans (hmax J)
    exact hu.trans (by
      have hh := mul_le_mul_of_nonneg_right hsmall' hell.le
      convert hh using 1 <;> ring)
  obtain ⟨L,hL,hlogBound⟩ := exists_linear_actual_log_bound hα' hα'1 hτ hτ1 offset slope
  have hlog (J : ℕ) : logScale ell (P J).completion.finalMesh.minDiameter≤L*(1+(J : ℝ)) :=
    hlogBound J ell _ hell (hμsmall J) (hmin J)
  have hgrade (J : ℕ) : Λ*((P J).completion.finalMesh.maxDiameter)^ν≤
      (P J).completion.finalMesh.minDiameter :=
    grading_of_later_selected_scale (mul_pos hα' hell) (mul_pos hb hell) hτ hΛ hν
      start (level J) J (hselected J)
      (P J).completion.finalMesh.minDiameter_le_maxDiameter (hmin J) (hmax J)
  have hmaximum : Tendsto (fun J => (P J).completion.finalMesh.maxDiameter) atTop (𝓝 0) :=
    preparedSource_maximum_tends hd C B index level id tendsto_id
      (fun J => depth_le_linearLevel offset slope J hslope1)
      a b α ρ β ell hb hell sizeBound P
  have hlogs := log_powers_of_linear_depth (n:=id) tendsto_id hL C.signal_pos C.growth_gt_one
    (fun J => logScale_ge_one ell (P J).completion.finalMesh.minDiameter) hlog
    (fun J => (P J).growth)
  let F : StrongFamily Ω k hd .real C ell Λ ν := {
    stage J := .mapped Ω (P J).completion.finalMesh
    inner _ := le_refl Ω
    source J := (P J).source
    sourceSupport J := (P J).support
    supportInside _ := C.inside
    sourceSign := by intro hfalse; cases hfalse
    sourceUnit J := (P J).unit
    shape J := (P J).shape
    minimumPos J _ := preparedSource_minimum_pos hd C _ _ _ k a b α ρ β (P J)
    grading J _ := hgrade J
    maximumTendsToZero := hmaximum
    logConstant := L
    logConstant_pos := hL
    linearLog J _ := hlog J
    growth J _ := (P J).growth
    energy hd3 J _ := preparedSource_energy_norm hd C _ _ _ a b α ρ β (P J) (henergy J) hd3
    allLogPowers := hlogs }
  have happ : F.H01Approximation := by
    intro u ε hε
    filter_upwards [preparedSource_allLater_approximation hd C B tests q A hA index level id
      hindex hready a b α ρ β P u ε hε] with J hJ
    obtain ⟨v,hv⟩ := hJ
    exact ⟨⟨v.val,mapped_mem_ambientSpace_self _ k v⟩,hv⟩
  refine ⟨F,⟨{
    index := index
    monotone := slowIndex_monotone q'
    cofinal := hindex
    tests := tests
    obligation := q'
    requested_le := fun i => (hrequested i).trans (hqq' i)
    refinementTests := A'
    offset := offset
    slope := slope
    slope_pos := hslope1
    refLower := a
    refUpper := b
    refLower_pos := ha
    refUpper_pos := hb
    requested_met := fun J => (hrequested _).trans (hready J)
    obligation_met := hready'
    completion := fun J => (P J).completion
    prepared_eq := fun J => (P J).prepared_eq.trans (hA (index J) (level J)).symm
    stage_eq := fun _ => rfl
    approximation := happ
    convergence := Geometry.H01Converges_of_H01Approximation F
      (B.realization 0).mesh.bounded happ }⟩⟩

end RitzPk.Completion.Public.SuppliedFamily
