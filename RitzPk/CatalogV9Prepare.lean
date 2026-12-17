import RitzPk.Completion.Public.SuppliedFamilyConstructionData
import RitzPk.Completion.Geometry.SuppliedChildBounds

/- Preserve normalized affine reparametrizations and the actual dyadic grid
   in the prepared-source construction of SuppliedFamilyConstructionData. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Metric
open RitzMain.Analysis.ScaleSelection Geometry.FixedGrid
open scoped Classical ENNReal Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
open Geometry.FixedHostNormalized

theorem prepared_v09
    (S : EnclosedSeed d k) (hk : 1≤ k) (hd : 2≤ d)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized)
    (hne : (Ω:Set (E d)).Nonempty) (ell : ℝ) (hell : 0<ell)
    (sizeBound : ∀ i,(B.realization i).mesh.maxDiameter≤ ell) :
    ∃ C : StructuralConstants d Ω, ∃ a b α ρ β : ℝ,
      0<a ∧ 0<b ∧ 0<α ∧ α≤1 ∧ 0<ρ ∧ ρ<1 ∧ 1<β ∧
      ∃ K : ℝ, 0 < K ∧ ∃ tests : DenseTests Ω, ∀ requested : ℕ→ℕ,
        ∃ obligation : ℕ→ℕ, (∀ i,requested i≤ obligation i) ∧
          ∃ A : AllLaterRefinementTests B k tests obligation,
            (∀ i m,A.mesh i m=dyadicMesh (B.realization i) m) ∧
            ∀ i m n, obligation i ≤ m →
              ∃ P : PreparedSource hd C (B.realization i) m n k a b α ρ β,
                P.completion.finalMesh.MetricBounds K := by
  obtain ⟨I⟩ := S.canonicalInputs (by omega : 0<k) hd
  obtain ⟨a,b,κp,Lp,ha,hb,hκp,hLp,tests,hprepare⟩ :=
    SuppliedDyadic.uniform_preparation_exists (by omega : 0<d) B normalized k hk
  obtain ⟨L,hL,hmetric⟩ := normalized
  obtain ⟨Lhost,hLhost,hhosts⟩ := Geometry.SuppliedFamily.uniform_canonical_localized_signed_hosts
    (by omega : 0<d) S L B.shape hL B.shape_pos
  obtain ⟨Aref,ρ,E₀,Benergy,Creact,κref,hAref,hρ,hρ1,hE₀,hBenergy,hCreact,hκref,
      hρeq,hBeq,hinsert⟩ := Geometry.SuppliedFamily.uniform_placed_canonical_certificates
    S (by omega) I hd Lhost hLhost
  obtain ⟨K,_,hK,_,hmetricFinal⟩ := Geometry.FixedHostNormalized.exists_uniform_normalization
    (by omega : 0 < d) Lp κref hLp hκref 1
  obtain ⟨x,hx⟩ := hne
  obtain ⟨radius,hradius,hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  let W := ball x radius
  have hW : W.Nonempty := ⟨x,mem_ball_self hradius⟩
  have hWΩ : W⊆(Ω:Set (E d)) := ball_subset_closedBall.trans hball
  have hexHost (i : ℕ) := hhosts Ω (B.realization i) (hmetric i) (B.shapes i)
    W isOpen_ball hW hWΩ
  choose localization hlocal using hexHost
  let α : ℝ := min 1 (a*min 1 (Aref/Lp))
  let β : ℝ := Benergy^2
  have hα : 0<α := lt_min zero_lt_one (mul_pos ha (lt_min zero_lt_one (div_pos hAref hLp)))
  have hβ : 1<β := by dsimp only [β]; nlinarith [sq_nonneg (Benergy-1)]
  let C : StructuralConstants d Ω := {
    support := closedBall x radius
    compact := isCompact_closedBall x radius
    inside := hball
    signal := I.signal/(2*Creact)
    growth := I.growth
    shape := max κp (2*Lp^2*κref)
    sourceEnergy := Real.sqrt ((b*ell)^(d-2)*E₀^2)
    signal_pos := div_pos I.signal_pos (mul_pos (by norm_num) hCreact)
    growth_gt_one := I.growth_gt_one
    shape_pos := hκp.trans_le (le_max_left _ _)
    sourceEnergy_nonneg := Real.sqrt_nonneg _ }
  refine ⟨C,a,b,α,ρ,β,ha,hb,hα,min_le_left _ _,hρ,hρ1,hβ,K,hK,tests,?_⟩
  intro requested
  obtain ⟨obligation,hrequested,A,hA,hprepared⟩ :=
    hprepare (fun i => max (requested i) (localization i))
  refine ⟨obligation,(fun i => (le_max_left _ _).trans (hrequested i)),A,hA,?_⟩
  intro i m n hm
  have hready : localization i ≤ m := (le_max_right _ _).trans ((hrequested i).trans hm)
  obtain ⟨host,center,H,hcenter,hhostW,hchart,hphysical⟩ := hlocal i m hready
  have hprepared' := hprepared i m
  rw [hA i m] at hprepared'
  obtain ⟨hshape,hmetric',hmin,hmax⟩ := hprepared'
  let R := Geometry.SuppliedFamily.dyadicRealization (by omega : 0<d) (B.realization i) m
  obtain ⟨N,hNboundary,hNmin,hNshape,Z,hZenergy,hZreact⟩ :=
    hinsert Ω R host H center hchart hphysical n
  let P : RefiningCompletion (B.realization i) m a b := {
    prepared := dyadicMesh (B.realization i) m
    restriction := dyadicFixedRefinement (B.realization i) m
    maximum := hmax
    minimum := hmin
    replace := replacement R host N hd hNboundary }
  have hmetricP : P.finalMesh.MetricBounds K :=
    (hmetricFinal Ω R host N hmetric' hNshape).1
  have hshapeFinal : P.finalMesh.ShapeBound C.shape :=
    shape R host N <| Geometry.SuppliedFamily.replacement_shape R host N (by omega) hmetric' hshape hκref hNshape
  have hminFinal : α*dyadic m*(B.realization i).mesh.minDiameter*ρ^n≤ P.finalMesh.minDiameter :=
    (prepared_replacement_minimum hd (B.realization i) m host N ha hLp hAref hρ hρ1
      n hmetric' hmin hNmin).trans_eq (extrema R host N).1.symm
  have hsupport : tsupport (Z.input:E d→ℝ)⊆C.support :=
    Z.support.trans (hhostW.trans ball_subset_closedBall)
  have hgrowth : C.signal*C.growth^n≤
      ((PhysicalStage.mapped Ω P.finalMesh : PhysicalStage d k).output hd Z.input).toReal := by
    have hout := ((certificate R host N Z).output_bound hd hCreact).2
    unfold SignedStageCertificate.output at hout
    rw [certificate_input] at hout
    calc
      _ = (I.signal*I.growth^n/2)/Creact := by
        change I.signal/(2*Creact)*I.growth^n = _
        rw [div_mul_eq_mul_div,div_div]
      _ ≤ _ := hout
  refine ⟨{
    completion := P
    prepared_eq := rfl
    source := Z.input
    support := hsupport
    unit := Z.unit
    shape := hshapeFinal
    minimum := hminFinal
    growth := hgrowth
    energy := ?_ },hmetricP⟩
  intro hd3
  have hhostUpper : diam (R.mesh.T host).cell≤ b*dyadic m*ell :=
    ((Geometry.FixedChart.cell_diameter_bounds R.mesh host).2.trans hmax).trans
      (mul_le_mul_of_nonneg_left (sizeBound i) (mul_pos hb (dyadic_pos m)).le)
  exact prepared_host_energy_bound hd3 b ell E₀ Benergy _ _ hb.le hell.le hE₀.le
    (zero_lt_one.trans hBenergy).le diam_nonneg m n hhostUpper hZenergy

end RitzPk.Completion.Public.SuppliedFamily
