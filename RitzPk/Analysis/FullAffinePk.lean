import RitzPk.Analysis.FullLocalRange
import RitzPk.Polynomial.AffineSubstitution

/-! Full physical polynomial ranges, including null or degenerate cells.
The global space is the whole genuine Sobolev intersection, with a separate
proof of finite dimensionality. Degree may vary with the physical cell. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {ι : Type*}

theorem cellPolynomial_bound (k : ℕ) (S : Set (E d)) (hbounded : Bornology.IsBounded S)
    (c : Coefficients d k) : ∃ C : ℝ, ∀ x ∈ S, ‖evalPolynomial c x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hbounded.isCompact_closure.exists_bound_of_continuousOn
    (evalPolynomial_contDiff c).continuous.continuousOn
  exact ⟨C, fun x hx => hC x (subset_closure hx)⟩

theorem cellPolynomial_memLp (k : ℕ) (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) (c : Coefficients d k) :
    MemLp (evalPolynomial c) 2 (volume.restrict S) := by
  have hfinite : volume S ≠ ∞ := hbounded.measure_lt_top.ne
  letI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hfinite
  obtain ⟨C,hC⟩ := cellPolynomial_bound k S hbounded c
  apply MemLp.of_bound (evalPolynomial_contDiff c).continuous.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hS] with x hx
  exact hC x hx

def cellPolynomialLinear (k : ℕ) (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) : Coefficients d k →ₗ[ℝ] CellFunctionL2 S where
  toFun c := (cellPolynomial_memLp k S hS hbounded c).toLp (evalPolynomial c)
  map_add' c b := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (cellPolynomial_memLp k S hS hbounded (c+b)),
      Lp.coeFn_add ((cellPolynomial_memLp k S hS hbounded c).toLp _)
        ((cellPolynomial_memLp k S hS hbounded b).toLp _),
      MemLp.coeFn_toLp (cellPolynomial_memLp k S hS hbounded c),
      MemLp.coeFn_toLp (cellPolynomial_memLp k S hS hbounded b)] with x hsum hadd hc hb
    rw [hsum, hadd, Pi.add_apply, hc, hb]
    exact congrFun ((polynomialEvalLinear d k).map_add c b) x
  map_smul' r c := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (cellPolynomial_memLp k S hS hbounded (r • c)),
      Lp.coeFn_smul r ((cellPolynomial_memLp k S hS hbounded c).toLp _),
      MemLp.coeFn_toLp (cellPolynomial_memLp k S hS hbounded c)] with x hsum hsmul hc
    simp only [RingHom.id_apply]
    rw [hsum, hsmul, Pi.smul_apply, hc]
    exact congrFun ((polynomialEvalLinear d k).map_smul r c) x

theorem cellPolynomialLinear_ae (k : ℕ) (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) (c : Coefficients d k) :
    (cellPolynomialLinear k S hS hbounded c : E d → ℝ) =ᵐ[volume.restrict S] evalPolynomial c :=
  MemLp.coeFn_toLp (cellPolynomial_memLp k S hS hbounded c)

def cellPolynomialSpace (k : ℕ) (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) : Submodule ℝ (CellFunctionL2 S) :=
  LinearMap.range (cellPolynomialLinear k S hS hbounded)

theorem mem_cellPolynomialSpace_iff (k : ℕ) (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) (u : CellFunctionL2 S) :
    u ∈ cellPolynomialSpace k S hS hbounded ↔
      ∃ c : Coefficients d k, u =ᵐ[volume.restrict S] evalPolynomial c := by
  constructor
  · rintro ⟨c, heq⟩
    refine ⟨c, ?_⟩
    rw [← heq]
    exact cellPolynomialLinear_ae k S hS hbounded c
  · rintro ⟨c,hc⟩
    exact ⟨c, Lp.ext ((cellPolynomialLinear_ae k S hS hbounded c).trans hc.symm)⟩

theorem mem_cellPolynomialSpace_iff_function (k : ℕ) (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) (u : CellFunctionL2 S) :
    u ∈ cellPolynomialSpace k S hS hbounded ↔
      ∃ f : E d → ℝ, f ∈ totalDegreeSpace d k ∧ u =ᵐ[volume.restrict S] f := by
  rw [mem_cellPolynomialSpace_iff]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨evalPolynomial c, ⟨c,rfl⟩, hc⟩
  · rintro ⟨f,hf,h⟩
    obtain ⟨c,rfl⟩ := (mem_totalDegreeSpace_iff f).mp hf
    exact ⟨c,h⟩

theorem cellPolynomialSpace_finiteDimensional (k : ℕ) (S : Set (E d)) (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) : FiniteDimensional ℝ (cellPolynomialSpace k S hS hbounded) := by
  unfold cellPolynomialSpace
  infer_instance

theorem cellPolynomialSpace_mono {k l : ℕ} (hkl : k ≤ l) (S : Set (E d))
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S) :
    cellPolynomialSpace k S hS hb ≤ cellPolynomialSpace l S hS hb := by
  intro u hu
  obtain ⟨f,hf,he⟩ := (mem_cellPolynomialSpace_iff_function k S hS hb u).mp hu
  exact (mem_cellPolynomialSpace_iff_function l S hS hb u).mpr
    ⟨f,totalDegreeSpace_mono hkl hf,he⟩

/-- The whole cellwise-degree polynomial intersection. The uniform-degree
version below is a specialization, not a different assembly rule. -/
def fullAffineP (Ω : TopologicalSpace.Opens (E d)) (degree : ι → ℕ) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i)) :
    Submodule ℝ (H01 Ω) :=
  fullLocalRange Ω cells (fun i => cellPolynomialSpace (degree i) (cells i) (hcell i) (hbounded i))

abbrev fullAffinePk (Ω : TopologicalSpace.Opens (E d)) (k : ℕ) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i)) :
    Submodule ℝ (H01 Ω) := fullAffineP Ω (fun _ => k) cells hcell hbounded

theorem mem_fullAffineP_iff (Ω : TopologicalSpace.Opens (E d)) (degree : ι → ℕ)
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i)) (u : H01 Ω) :
    u ∈ fullAffineP Ω degree cells hcell hbounded ↔
      ∀ i, ∃ c : Coefficients d (degree i), H01_value Ω u =ᵐ[volume.restrict (cells i)] evalPolynomial c := by
  rw [fullAffineP, mem_fullLocalRange_iff]
  constructor
  · intro hu i
    obtain ⟨c,hc⟩ := (mem_cellPolynomialSpace_iff _ _ (hcell i) (hbounded i) _).mp (hu i)
    exact ⟨c,(cellRestriction_ae Ω (cells i) u).symm.trans hc⟩
  · intro hu i
    obtain ⟨c,hc⟩ := hu i
    exact (mem_cellPolynomialSpace_iff _ _ (hcell i) (hbounded i) _).mpr
      ⟨c,(cellRestriction_ae Ω (cells i) u).trans hc⟩

theorem fullAffineP_mono (Ω : TopologicalSpace.Opens (E d)) {degree degree' : ι → ℕ}
    (hle : ∀ i, degree i ≤ degree' i) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i)) :
    fullAffineP Ω degree cells hcell hbounded ≤ fullAffineP Ω degree' cells hcell hbounded := by
  apply fullLocalRange_mono
  intro i
  exact cellPolynomialSpace_mono (hle i) (cells i) (hcell i) (hbounded i)

variable [Fintype ι]

theorem fullAffineP_finiteDimensional (Ω : TopologicalSpace.Opens (E d)) (degree : ι → ℕ)
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i) :
    FiniteDimensional ℝ (fullAffineP Ω degree cells hcell hbounded) :=
  fullLocalRange_finiteDimensional Ω cells _
    (fun i => cellPolynomialSpace_finiteDimensional (degree i) (cells i) (hcell i) (hbounded i))
    hcell hcover

theorem fullAffinePk_finiteDimensional (Ω : TopologicalSpace.Opens (E d)) (k : ℕ)
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i) :
    FiniteDimensional ℝ (fullAffinePk Ω k cells hcell hbounded) :=
  fullAffineP_finiteDimensional Ω (fun _ => k) cells hcell hbounded hcover

end RitzPk
