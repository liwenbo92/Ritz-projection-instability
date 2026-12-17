import RitzPk.Analysis.InnerPkRitz

/-! Genuine physical mapped Pk ranges. Only measurable bounded inverse
coordinates on each cell are used here; all Sobolev chain rule, geometric
compatibility and shape assertions are separate. This also covers intrinsic
incompatible-face spaces without asserting nodal assembly. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped ENNReal
variable {d : ℕ} {ι : Type*}

structure MappedCell (d : ℕ) where
  cell : Set (E d)
  compactCell : IsCompact cell
  refCell : Set (E d)
  boundedRef : Bornology.IsBounded refCell
  forward : E d → E d
  inverse : E d → E d
  mapsForward : MapsTo forward refCell cell
  mapsInverse : MapsTo inverse cell refCell
  leftInverse : LeftInvOn inverse forward refCell
  rightInverse : RightInvOn inverse forward cell
  forwardCont : ContinuousOn forward refCell
  inverseCont : ContinuousOn inverse cell
  inverseMeasurable : Measurable inverse

namespace MappedCell
variable (T : MappedCell d)

def physicalPolynomial {k : ℕ} (c : Coefficients d k) : E d → ℝ := evalPolynomial c ∘ T.inverse

theorem physicalPolynomial_bound {k : ℕ} (c : Coefficients d k) :
    ∃ C : ℝ, ∀ x ∈ T.cell, ‖T.physicalPolynomial c x‖ ≤ C := by
  obtain ⟨C,hC⟩ := cellPolynomial_bound k T.refCell T.boundedRef c
  exact ⟨C,fun x hx => hC _ (T.mapsInverse hx)⟩

theorem physicalPolynomial_memLp {k : ℕ} (c : Coefficients d k) :
    MemLp (T.physicalPolynomial c) 2 (volume.restrict T.cell) := by
  letI : IsFiniteMeasure (volume.restrict T.cell) :=
    isFiniteMeasure_restrict.mpr T.compactCell.isBounded.measure_lt_top.ne
  obtain ⟨C,hC⟩ := T.physicalPolynomial_bound c
  apply MemLp.of_bound (((evalPolynomial_contDiff c).continuous.measurable.comp T.inverseMeasurable).aestronglyMeasurable) C
  filter_upwards [ae_restrict_mem T.compactCell.isClosed.measurableSet] with x hx
  exact hC x hx

def polynomialLinear (k : ℕ) : Coefficients d k →ₗ[ℝ] CellFunctionL2 T.cell where
  toFun c := (T.physicalPolynomial_memLp c).toLp (T.physicalPolynomial c)
  map_add' c b := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (T.physicalPolynomial_memLp (c+b)),
      Lp.coeFn_add ((T.physicalPolynomial_memLp c).toLp _) ((T.physicalPolynomial_memLp b).toLp _),
      MemLp.coeFn_toLp (T.physicalPolynomial_memLp c), MemLp.coeFn_toLp (T.physicalPolynomial_memLp b)]
      with x hx hsum hc hb
    rw [hx,hsum,Pi.add_apply,hc,hb]
    exact congrFun ((polynomialEvalLinear d k).map_add c b) (T.inverse x)
  map_smul' r c := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (T.physicalPolynomial_memLp (r • c)),
      Lp.coeFn_smul r ((T.physicalPolynomial_memLp c).toLp _), MemLp.coeFn_toLp (T.physicalPolynomial_memLp c)]
      with x hx hr hc
    simp only [RingHom.id_apply]
    rw [hx,hr,Pi.smul_apply,hc]
    exact congrFun ((polynomialEvalLinear d k).map_smul r c) (T.inverse x)

def polynomialRange (k : ℕ) : Submodule ℝ (CellFunctionL2 T.cell) := (T.polynomialLinear k).range

theorem polynomialRange_finite (k : ℕ) : FiniteDimensional ℝ (T.polynomialRange k) := by
  unfold polynomialRange
  infer_instance

theorem polynomialLinear_ae {k : ℕ} (c : Coefficients d k) :
    (T.polynomialLinear k c : E d → ℝ) =ᵐ[volume.restrict T.cell] T.physicalPolynomial c :=
  MemLp.coeFn_toLp (T.physicalPolynomial_memLp c)

theorem mem_polynomialRange_iff {k : ℕ} (u : CellFunctionL2 T.cell) :
    u ∈ T.polynomialRange k ↔ ∃ c : Coefficients d k,
      u =ᵐ[volume.restrict T.cell] T.physicalPolynomial c := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c,T.polynomialLinear_ae c⟩
  · rintro ⟨c,hc⟩; exact ⟨c,Lp.ext ((T.polynomialLinear_ae c).trans hc.symm)⟩

/-- Literal physical representative pulls back to its entire reference
polynomial; the equivalence of AE classes under the maps needs the later
null-set transport theorem. -/
theorem physicalPolynomial_forward {k : ℕ} (c : Coefficients d k) :
    EqOn (T.physicalPolynomial c ∘ T.forward) (evalPolynomial c) T.refCell := by
  intro x hx
  simp [physicalPolynomial,Function.comp_def,T.leftInverse hx]
end MappedCell

def fullMappedP (D : TopologicalSpace.Opens (E d)) (degree : ι → ℕ) (T : ι → MappedCell d) :
    Submodule ℝ (H01 D) := fullLocalRange D (fun i => (T i).cell) (fun i => (T i).polynomialRange (degree i))

theorem mem_fullMappedP_iff (D : TopologicalSpace.Opens (E d)) (degree : ι → ℕ) (T : ι → MappedCell d)
    (u : H01 D) : u ∈ fullMappedP D degree T ↔ ∀ i, ∃ c : Coefficients d (degree i),
      H01_value D u =ᵐ[volume.restrict (T i).cell] (T i).physicalPolynomial c := by
  rw [fullMappedP,mem_fullLocalRange_iff]
  constructor
  · intro hu i
    obtain ⟨c,hc⟩ := ((T i).mem_polynomialRange_iff _).mp (hu i)
    exact ⟨c,(cellRestriction_ae D (T i).cell u).symm.trans hc⟩
  · intro hu i
    obtain ⟨c,hc⟩ := hu i
    exact ((T i).mem_polynomialRange_iff _).mpr ⟨c,(cellRestriction_ae D (T i).cell u).trans hc⟩

variable [Fintype ι]
variable (D : TopologicalSpace.Opens (E d)) (degree : ι → ℕ) (T : ι → MappedCell d)
  (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ (T i).cell)

include hcover in
theorem fullMappedP_finite : FiniteDimensional ℝ (fullMappedP D degree T) :=
  fullLocalRange_finiteDimensional D _ _ (fun i => (T i).polynomialRange_finite _)
    (fun i => (T i).compactCell.isClosed.measurableSet) hcover

include hcover in
theorem fullMappedP_sup_ne_top (u : fullMappedP D degree T) :
    eLpNorm (H01_value D (u : H01 D)) ∞ (volume.restrict (D : Set (E d))) ≠ ⊤ := by
  classical
  have hp := (mem_fullMappedP_iff D degree T (u : H01 D)).mp u.property
  choose c hc using hp
  have hb (i : ι) := (T i).physicalPolynomial_bound (c i)
  choose C hC using hb
  apply essentialSup_ne_top_of_finite_local_bounds D (fun i => (T i).cell)
    (fun i => (T i).compactCell.isClosed.measurableSet) hcover (u : H01 D) C
  intro i
  filter_upwards [hc i, ae_restrict_mem (T i).compactCell.isClosed.measurableSet] with x hx hxcell
  rw [hx]
  exact hC i x hxcell

def fullMappedPRitz (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d))) : H01 D →L[ℝ] H01 D := by
  letI := fullMappedP_finite D degree T hcover
  exact finiteTrialRitz D (fullMappedP D degree T) hd hD

theorem fullMappedPRitz_mem (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d))) (w : H01 D) :
    fullMappedPRitz D degree T hcover hd hD w ∈ fullMappedP D degree T := by
  letI := fullMappedP_finite D degree T hcover
  exact finiteTrialRitz_mem D _ hd hD w

theorem fullMappedPRitz_variational (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))
    (w : H01 D) (v : fullMappedP D degree T) :
    H01_dirichlet D (fullMappedPRitz D degree T hcover hd hD w) v = H01_dirichlet D w v := by
  letI := fullMappedP_finite D degree T hcover
  exact finiteTrialRitz_variational D _ hd hD w v

def innerFullMappedPRitz (Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d))) : H01 Ω →L[ℝ] H01 Ω := by
  letI := fullMappedP_finite D degree T hcover
  exact innerFiniteTrialRitz D Ω h (fullMappedP D degree T) hd hD

theorem innerFullMappedPRitz_mem (Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d))) (w : H01 Ω) :
    innerFullMappedPRitz D degree T hcover Ω h hd hD w ∈ extendedTrial D Ω h (fullMappedP D degree T) := by
  letI := fullMappedP_finite D degree T hcover
  exact innerFiniteTrialRitz_mem D Ω h _ hd hD w

theorem innerFullMappedPRitz_variational (Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d))) (w : H01 Ω)
    (v : extendedTrial D Ω h (fullMappedP D degree T)) :
    H01_dirichlet Ω (innerFullMappedPRitz D degree T hcover Ω h hd hD w) v = H01_dirichlet Ω w v := by
  letI := fullMappedP_finite D degree T hcover
  exact innerFiniteTrialRitz_variational D Ω h _ hd hD w v

include hcover in
theorem extendedFullMappedP_sup_ne_top (Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (v : extendedTrial D Ω h (fullMappedP D degree T)) :
    eLpNorm (H01_value Ω (v : H01 Ω)) ∞ (volume.restrict (Ω : Set (E d))) ≠ ⊤ := by
  obtain ⟨u,hu,he⟩ := v.property
  change H01_inclusion h u = (v : H01 Ω) at he
  rw [← he,inclusion_eLpNorm]
  exact fullMappedP_sup_ne_top D degree T hcover ⟨u,hu⟩
end RitzPk
