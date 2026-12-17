import RitzPk.Completion.Geometry.SuppliedFamilyPlacedConstruction
import RitzPk.Completion.Public.SuppliedFamilyAssemblyClocks
import RitzPk.Completion.Core.AffineInsertionScales

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Metric
open RitzMain.Analysis.ScaleSelection Geometry.FixedGrid
open scoped Classical ENNReal Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Physical source data on a concrete completion of the named original
member, at the named preparation level and canonical source depth. -/
structure PreparedSource (hd : 2≤ d) (C : StructuralConstants d Ω)
    (R : FixedRealization Ω) (m n : ℕ) (k : ℕ) (a b α ρ β : ℝ) where
  completion : RefiningCompletion R m a b
  prepared_eq : completion.prepared=dyadicMesh R m
  source : TestFunction Ω ℝ ⊤
  support : tsupport (source:E d→ℝ)⊆C.support
  unit : eLpNorm (source:E d→ℝ) ∞ (volume.restrict (Ω:Set (E d)))=1
  shape : completion.finalMesh.ShapeBound C.shape
  minimum : α*dyadic m*R.mesh.minDiameter*ρ^n≤ completion.finalMesh.minDiameter
  growth : C.signal*C.growth^n≤
    ((PhysicalStage.mapped Ω completion.finalMesh : PhysicalStage d k).output hd source).toReal
  energy : 3≤ d → ‖H01_gradient Ω (H01_test Ω source)‖^2≤
    C.sourceEnergy^2*dyadic m*β^n

theorem preparedSource_maximum (hd : 2≤ d) (C : StructuralConstants d Ω)
    (R : FixedRealization Ω) (m n : ℕ) (k : ℕ) (a b α ρ β : ℝ)
    (P : PreparedSource hd C R m n k a b α ρ β) :
    P.completion.finalMesh.maxDiameter≤ b*dyadic m*R.mesh.maxDiameter :=
  P.completion.replace.maximumUpper.trans P.completion.maximum

theorem preparedSource_minimum_pos (hd : 2≤ d) (C : StructuralConstants d Ω)
    (R : FixedRealization Ω) (m n : ℕ) (k : ℕ) (a b α ρ β : ℝ)
    (P : PreparedSource hd C R m n k a b α ρ β) :
    0<P.completion.finalMesh.minDiameter :=
  (Geometry.FixedChart.diameters_pos (by omega) P.completion.finalMesh).1

/-- Only the actual host upper bound is used. No assumption that the
chosen host has the original maximum size or has diameter at most one
is needed. The exponent d-2 remains an integer until the final norm step. -/
theorem prepared_host_energy_bound (hd : 3≤ d)
    (b ell E₀ Benergy r Eactual : ℝ) (hb : 0≤ b) (hell : 0≤ ell)
    (hE₀ : 0≤ E₀) (hB : 0≤ Benergy) (hr : 0≤ r)
    (m n : ℕ) (hupper : r≤ b*dyadic m*ell)
    (henergy : Eactual^2≤ r^(d-2)*(E₀*Benergy^n)^2) :
    Eactual^2≤(Real.sqrt ((b*ell)^(d-2)*E₀^2))^2*dyadic m*(Benergy^2)^n := by
  have hscale : 0≤(b*ell)^(d-2)*E₀^2 := mul_nonneg (pow_nonneg (mul_nonneg hb hell) _) (sq_nonneg _)
  have heq : ((b*dyadic m*ell)^(d-2))*(E₀*Benergy^n)^2=
      ((b*ell)^(d-2)*E₀^2)*(dyadic m)^(d-2)*(Benergy^2)^n := by
    have hp : (Benergy^n)^2=(Benergy^2)^n := by
      rw [← pow_mul,← pow_mul]
      congr 1
      omega
    rw [show b*dyadic m*ell=(b*ell)*dyadic m by ring]
    simp only [mul_pow,hp]
    ring
  calc
    Eactual^2≤ r^(d-2)*(E₀*Benergy^n)^2 := henergy
    _≤(b*dyadic m*ell)^(d-2)*(E₀*Benergy^n)^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hupper _) (sq_nonneg _)
    _=((b*ell)^(d-2)*E₀^2)*(dyadic m)^(d-2)*(Benergy^2)^n := heq
    _≤((b*ell)^(d-2)*E₀^2)*dyadic m*(Benergy^2)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (AffineInsertionScale.dyadic_high_dim_power d m hd) hscale)
        (pow_nonneg (sq_nonneg _) n)
    _=_ := by rw [Real.sq_sqrt hscale]

/-- The actual minimum on one concrete prepared replacement, before
any enumeration clock absorbs the possibly tiny original minimum. -/
theorem prepared_replacement_minimum (hd : 2≤ d)
    (R : FixedRealization Ω) (m : ℕ) (host : Fin (dyadicMesh R m).n)
    (N : BoundaryFittedMesh (Geometry.FixedHost.referenceOpen (dyadicMesh R m) host))
    {a L A ρ : ℝ} (ha : 0<a) (hL : 0<L) (hA : 0<A)
    (hρ : 0<ρ) (hρ1 : ρ<1) (n : ℕ)
    (hmetric : (dyadicMesh R m).MetricBounds L)
    (hprep : a*dyadic m*R.mesh.minDiameter≤(dyadicMesh R m).minDiameter)
    (hN : A*ρ^n≤ N.minDiameter) :
    min 1 (a*min 1 (A/L))*dyadic m*R.mesh.minDiameter*ρ^n≤
      (Geometry.FixedHost.mesh (Geometry.SuppliedFamily.dyadicRealization (by omega) R m)
        host N).minDiameter := by
  let D := min 1 (A/L)
  have hD : 0≤ D := le_min (by norm_num) (div_pos hA hL).le
  have hμ : 0≤ R.mesh.minDiameter := (Geometry.FixedChart.diameters_pos (by omega) R.mesh).1.le
  have hp : 0≤ρ^n := (pow_pos hρ n).le
  have hfactor := reference_power_factor hA.le hL hρ.le hρ1.le n
  have hfinal := Geometry.SuppliedFamily.replacement_minimum_of_reference_budget
    (Geometry.SuppliedFamily.dyadicRealization (by omega) R m) host N (by omega)
    hmetric (mul_pos hA (pow_pos hρ n)).le hN
  calc
    _≤(a*D)*dyadic m*R.mesh.minDiameter*ρ^n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (dyadic_pos m).le) hμ) hp
    _=(a*dyadic m*R.mesh.minDiameter)*(D*ρ^n) := by ring
    _≤(dyadicMesh R m).minDiameter*(D*ρ^n) :=
      mul_le_mul_of_nonneg_right hprep (mul_nonneg hD hp)
    _≤(dyadicMesh R m).minDiameter*min 1 (A*ρ^n/L) :=
      mul_le_mul_of_nonneg_left hfactor
        (Geometry.FixedChart.diameters_pos (by omega) (dyadicMesh R m)).1.le
    _≤_ := hfinal

/-- Every sufficiently prepared ORIGINAL catalogue member has an actual
source on its own completion. Constants and the support are fixed before
the requested thresholds. The later clock consumer must still prove
grading, approximation and the advertised literal index formula. -/
theorem supplied_prepared_sources_from_seed
    (S : EnclosedSeed d k) (hk : 1≤ k) (hd : 2≤ d)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized)
    (hne : (Ω:Set (E d)).Nonempty) (ell : ℝ) (hell : 0<ell)
    (sizeBound : ∀ i,(B.realization i).mesh.maxDiameter≤ ell) :
    ∃ C : StructuralConstants d Ω, ∃ a b α ρ β : ℝ,
      0<a ∧ 0<b ∧ 0<α ∧ α≤1 ∧ 0<ρ ∧ ρ<1 ∧ 1<β ∧
      ∃ tests : DenseTests Ω, ∀ requested : ℕ→ℕ,
        ∃ obligation : ℕ→ℕ, (∀ i,requested i≤ obligation i) ∧
          ∃ A : AllLaterRefinementTests B k tests obligation,
            (∀ i m,A.mesh i m=dyadicMesh (B.realization i) m) ∧
            ∀ i m n, obligation i ≤ m →
              Nonempty (PreparedSource hd C (B.realization i) m n k a b α ρ β) := by
  obtain ⟨I⟩ := S.canonicalInputs (by omega : 0<k) hd
  obtain ⟨a,b,κp,Lp,ha,hb,hκp,hLp,tests,hprepare⟩ :=
    SuppliedDyadic.uniform_preparation_exists (by omega : 0<d) B normalized k hk
  obtain ⟨L,hL,hmetric⟩ := normalized
  obtain ⟨Lhost,hLhost,hhosts⟩ := Geometry.SuppliedFamily.uniform_canonical_localized_signed_hosts
    (by omega : 0<d) S L B.shape hL B.shape_pos
  obtain ⟨Aref,ρ,E₀,Benergy,Creact,κref,hAref,hρ,hρ1,hE₀,hBenergy,hCreact,hκref,
      hρeq,hBeq,hinsert⟩ := Geometry.SuppliedFamily.uniform_placed_canonical_certificates
    S (by omega) I hd Lhost hLhost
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
  refine ⟨C,a,b,α,ρ,β,ha,hb,hα,min_le_left _ _,hρ,hρ1,hβ,tests,?_⟩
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
  let P := completion hd (B.realization i) m host N hNboundary hmin hmax
  have hshapeFinal : P.finalMesh.ShapeBound C.shape :=
    Geometry.SuppliedFamily.replacement_shape R host N (by omega) hmetric' hshape hκref hNshape
  have hminFinal : α*dyadic m*(B.realization i).mesh.minDiameter*ρ^n≤ P.finalMesh.minDiameter :=
    prepared_replacement_minimum hd (B.realization i) m host N ha hLp hAref hρ hρ1
      n hmetric' hmin hNmin
  have hsupport : tsupport (Z.input:E d→ℝ)⊆C.support :=
    Z.support.trans (hhostW.trans ball_subset_closedBall)
  have hgrowth : C.signal*C.growth^n≤
      ((PhysicalStage.mapped Ω P.finalMesh : PhysicalStage d k).output hd Z.input).toReal := by
    have hout := (Z.output_bound hd hCreact).2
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
    energy := ?_ }⟩
  intro hd3
  have hhostUpper : diam (R.mesh.T host).cell≤ b*dyadic m*ell :=
    ((Geometry.FixedChart.cell_diameter_bounds R.mesh host).2.trans hmax).trans
      (mul_le_mul_of_nonneg_left (sizeBound i) (mul_pos hb (dyadic_pos m)).le)
  exact prepared_host_energy_bound hd3 b ell E₀ Benergy _ _ hb.le hell.le hE₀.le
    (zero_lt_one.trans hBenergy).le diam_nonneg m n hhostUpper hZenergy

end RitzPk.Completion.Public.SuppliedFamily
