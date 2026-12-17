import RitzPk.Completion.Geometry.HostHighGeometryFirst
import RitzPk.Completion.Geometry.HostLowMeshCompletion

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Metric
open scoped Classical ENNReal Distributions

variable {d : ℕ}

/-- Keep every physical object and only weaken its four quantitative
bounds. In particular the free reaction remains on the same complete
mapped mesh and the same entire H01 dual. -/
def weaken_hostCompletion
    (H : NormalizedHost d) (k : ℕ) (h s c C κref κphys c' C' κref' κphys' : ℝ)
    (hh : 0<h) (hs : 0<s) (hc : c'≤c) (hC : C≤C')
    (href : κref≤κref') (hphys : κphys≤κphys')
    (D : HostCompletion H k h s c C κref κphys) :
    HostCompletion H k h s c' C' κref' κphys' where
  sub := D.sub
  shapeRef := by
    intro t
    exact ⟨(D.shapeRef t).1,(D.shapeRef t).2.trans href⟩
  shapePhys := by
    intro i
    exact ⟨(D.shapePhys i).1,(D.shapePhys i).2.trans hphys⟩
  w := D.w
  z := D.z
  unit := D.unit
  signal := D.signal
  sourceEnergy := D.sourceEnergy.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hs.le) hh.le)
  minReference := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (pow_nonneg hh.le 3)) hs.le).trans D.minReference
  reaction := by
    intro v hv
    exact (D.reaction v hv).trans
      (mul_le_mul_of_nonneg_right hC ENNReal.toReal_nonneg)

/-- A complete two-branch producer on the fixed original reference
simplex. The arbitrary outer B is retained by each actual branch. -/
theorem exists_signed_host_completion_on_reference
    (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q : Set (E d))=interior (affineBasisHull b))
    (s₀ Cm Cz Cw Cr κ L : ℝ)
    (hs₀ : 0<s₀) (hCm : 0<Cm) (hCz : 0<Cz) (hCw : 0<Cw)
    (hCr : 0<Cr) (hκ : 0<κ) (hL : 1≤L) :
    ∃ c C κref κphys : ℝ,
      0<c ∧ 0<C ∧ 0<κref ∧ 0<κphys ∧
      ∀ H : NormalizedHost d, H.refDomain=Q → HEq H.referenceMesh B →
      (Q : Set (E d))=interior H.chart.refCell →
      (H.U : Set (E d))=interior H.chart.cell →
      MapsTo H.chart.forward (Q : Set (E d)) (H.U : Set (E d)) →
      MapsTo H.chart.inverse (H.U : Set (E d)) (Q : Set (E d)) →
      H.L≤L → ∀ h s : ℝ, ∀ I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ,
      I.boundaryTemplate=B → Nonempty (HostCompletion H k h s c C κref κphys) := by
  have hLpos : 0<L := zero_lt_one.trans_le hL
  -- This first choice has no epsilon, canonical input, varying host or scale.
  obtain ⟨p,Rphys,hp,hRphys,hball,hhighAfterThreshold⟩ :=
    exists_highCompletion_geometryFirst hd k hk Q B b hQ L hLpos
  have hclosure := reference_closure_eq_basis_hull b hQ
  have hcompact : IsCompact (closure (Q : Set (E d))) := by
    rw [hclosure]
    exact affineBasisHull_isCompact b
  obtain ⟨Rbound,hRbound⟩ := (isBounded_iff_subset_ball (0 : E d)).mp hcompact.isBounded
  let RQ : ℝ := max Rbound 1
  have hRQ : 0<RQ := zero_lt_one.trans_le (le_max_right _ _)
  have hQball : closure (Q : Set (E d))⊆ball (0 : E d) RQ :=
    hRbound.trans (ball_subset_ball (le_max_left _ _))
  let C₀ : ℝ := max (L^2*RQ) Rphys
  have hC₀ : 0<C₀ := hRphys.trans_le (le_max_right _ _)
  -- The low threshold uses the already fixed shared physical radius.
  obtain ⟨ε,crLow,cScale,CLow,κrefLow,κphysLow,
      hε,hcrLow,hcScale,hCLow,hκrefLow,hκphysLow,hlow⟩ :=
    exists_lowCompletion_uniform_radius_band hd k hk Q B b hQ p hp
      L Rphys RQ C₀ s₀ Cm Cz Cw Cr κ hL hRphys hRQ hC₀
      hs₀ hCm hCz.le hCw.le hCr hκ hQball (le_max_left _ _) (le_max_right _ _)
  -- Only now are epsilon-dependent high constants selected.
  obtain ⟨crHigh,cHigh,CHigh,κrefHigh,κphysHigh,
      hcrHigh,hcHigh,hCHigh,hκrefHigh,hκphysHigh,hhigh⟩ :=
    hhighAfterThreshold ε s₀ hε hs₀
  let cr : ℝ := min crLow (min crHigh (Rphys*s₀))
  have hcr : 0<cr := lt_min hcrLow (lt_min hcrHigh (mul_pos hRphys hs₀))
  have hcrLowBound : cr≤crLow := min_le_left _ _
  have hcrHighBound : cr≤crHigh := (min_le_right _ _).trans (min_le_left _ _)
  have hcrRadius : cr≤Rphys*s₀ := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := cr/(2*crHigh)
  have ha : 0<a := div_pos hcr (mul_pos (by norm_num) hcrHigh)
  let c : ℝ := min (cScale*cr) (cHigh*a^3)
  let C : ℝ := max CLow (CHigh/a)
  let κref : ℝ := max κrefLow κrefHigh
  let κphys : ℝ := max κphysLow κphysHigh
  have hc : 0<c := lt_min (mul_pos hcScale hcr) (mul_pos hcHigh (pow_pos ha 3))
  have hC : 0<C := hCLow.trans_le (le_max_left _ _)
  have hκref : 0<κref := hκrefLow.trans_le (le_max_left _ _)
  have hκphys : 0<κphys := hκphysLow.trans_le (le_max_left _ _)
  refine ⟨c,C,κref,κphys,hc,hC,hκref,hκphys,?_⟩
  intro H hRef hMesh hRefInterior hU hF hG hHL h s I hI
  have hF' : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell) := by
    rw [← hRefInterior,← hU]
    exact hF
  have hG' : MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell) := by
    rw [← hRefInterior,← hU]
    exact hG
  have hs : 0<s := hs₀.trans_le I.signalLower
  -- This is the unique selection step, before examining the oscillation.
  obtain ⟨N,hr,hrlo,hrhi,hrcap,hrlargest⟩ :=
    exists_host_dyadic_radius Rphys cr s₀ hRphys hcr hs₀ hcrRadius
      h s I.hPos I.hLeOne I.signalLower
  let ractual : ℝ := Rphys*RitzMain.Analysis.ScaleSelection.dyadic N
  by_cases hosc : rawInverseOscillation H.chart (H.chart.forward p) Rphys ractual≤(ε*h)^2
  · obtain ⟨D⟩ := hlow cr hcr hcrLowBound H hRef hMesh hU hF' hG' hHL
      (H.chart.forward p) (hball H hRef hU hF' hHL) h s I hI ractual hrlo.le hrhi hosc
    exact ⟨weaken_hostCompletion H k h s (cScale*cr) CLow κrefLow κphysLow
      c C κref κphys I.hPos hs (min_le_left _ _) (le_max_left _ _)
      (le_max_left _ _) (le_max_left _ _) D⟩
  · have hoscHigh : (ε*h)^2<rawInverseOscillation H.chart (H.chart.forward p) Rphys ractual :=
      lt_of_not_ge hosc
    obtain ⟨D⟩ := hhigh cr hcr hcrHighBound H hRef hMesh hU hF' hG' hHL
      h s I.hPos I.hLeOne I.signalLower ractual hrlo.le hrhi hoscHigh
    exact ⟨weaken_hostCompletion H k h s (cHigh*a^3) (CHigh/a) κrefHigh κphysHigh
      c C κref κphys I.hPos hs (min_le_right _ _) (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _) D⟩

/-- The exact original uniform contract with its two public records
expanded into ordinary data. There is no extra fixed-simplex premise:
if any host can occur, its existing reference vertices supply that basis;
if none can occur, the quantified output is vacuous. -/
theorem exists_signed_host_completion_raw
    (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (s₀ Cm Cz Cw Cr κ L : ℝ)
    (hs₀ : 0<s₀) (hCm : 0<Cm) (hCz : 0<Cz) (hCw : 0<Cw)
    (hCr : 0<Cr) (hκ : 0<κ) (hL : 1≤L) :
    ∃ c C κref κphys : ℝ,
      0<c ∧ 0<C ∧ 0<κref ∧ 0<κphys ∧
      ∀ H : NormalizedHost d, H.refDomain=Q → HEq H.referenceMesh B →
      (Q : Set (E d))=interior H.chart.refCell →
      (H.U : Set (E d))=interior H.chart.cell →
      MapsTo H.chart.forward (Q : Set (E d)) (H.U : Set (E d)) →
      MapsTo H.chart.inverse (H.U : Set (E d)) (Q : Set (E d)) →
      H.L≤L → ∀ h s : ℝ, ∀ I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ,
      I.boundaryTemplate=B → Nonempty (HostCompletion H k h s c C κref κphys) := by
  by_cases hHost : ∃ H : NormalizedHost d,
      H.refDomain=Q ∧ (Q : Set (E d))=interior H.chart.refCell
  · obtain ⟨H₀,hRef₀,hInterior₀⟩ := hHost
    let b := normalizedReferenceBasis H₀
    have hQ : (Q : Set (E d))=interior (affineBasisHull b) := by
      rw [hInterior₀,H₀.refSimplex]
      rfl
    exact exists_signed_host_completion_on_reference hd k hk Q B b hQ
      s₀ Cm Cz Cw Cr κ L hs₀ hCm hCz hCw hCr hκ hL
  · refine ⟨1,1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,zero_lt_one,?_⟩
    intro H hRef hMesh hRefInterior hU hF hG hHL h s I hI
    exact (hHost ⟨H,hRef,hRefInterior⟩).elim

end RitzPk.Completion.Geometry.Host
