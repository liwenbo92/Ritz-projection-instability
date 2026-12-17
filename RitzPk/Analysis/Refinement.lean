import RitzPk.Analysis.FullAffinePk

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set

variable {d : ℕ} {ι κ ν : Type*}

/-- A geometric subdivision witness. Every whole fine cell is contained
in its designated coarse cell; the local polynomial degree may increase.
No space inclusion or approximation conclusion is a field of this record. -/
structure AffineSubdivision (coarseDegree : ι → ℕ) (coarseCells : ι → Set (E d))
    (fineDegree : κ → ℕ) (fineCells : κ → Set (E d)) where
  parent : κ → ι
  subset : ∀ j, fineCells j ⊆ coarseCells (parent j)
  degree : ∀ j, coarseDegree (parent j) ≤ fineDegree j

namespace AffineSubdivision

def refl (degree : ι → ℕ) (cells : ι → Set (E d)) :
    AffineSubdivision degree cells degree cells :=
  ⟨id,fun _ => Subset.rfl,fun _ => le_rfl⟩

def trans {degree₀ : ι → ℕ} {cells₀ : ι → Set (E d)}
    {degree₁ : κ → ℕ} {cells₁ : κ → Set (E d)}
    {degree₂ : ν → ℕ} {cells₂ : ν → Set (E d)}
    (S : AffineSubdivision degree₀ cells₀ degree₁ cells₁)
    (T : AffineSubdivision degree₁ cells₁ degree₂ cells₂) :
    AffineSubdivision degree₀ cells₀ degree₂ cells₂ :=
  ⟨S.parent ∘ T.parent,fun j => (T.subset j).trans (S.subset (T.parent j)),
    fun j => (S.degree (T.parent j)).trans (T.degree j)⟩

/-- Restriction of actual a.e. polynomial representatives proves full
space nesting. No selected nodal span is substituted for the intersection. -/
theorem fullSpace_le (D : TopologicalSpace.Opens (E d))
    {coarseDegree : ι → ℕ} {coarseCells : ι → Set (E d)}
    {fineDegree : κ → ℕ} {fineCells : κ → Set (E d)}
    (S : AffineSubdivision coarseDegree coarseCells fineDegree fineCells)
    (hc : ∀ i, MeasurableSet (coarseCells i))
    (hcb : ∀ i, Bornology.IsBounded (coarseCells i))
    (hf : ∀ j, MeasurableSet (fineCells j))
    (hfb : ∀ j, Bornology.IsBounded (fineCells j)) :
    fullAffineP D coarseDegree coarseCells hc hcb ≤
      fullAffineP D fineDegree fineCells hf hfb := by
  intro u hu
  apply (mem_fullAffineP_iff D fineDegree fineCells hf hfb u).mpr
  intro j
  obtain ⟨c,hc'⟩ :=
    (mem_fullAffineP_iff D coarseDegree coarseCells hc hcb u).mp hu (S.parent j)
  have hp : evalPolynomial c ∈ totalDegreeSpace d (fineDegree j) :=
    totalDegreeSpace_mono (S.degree j) ⟨c,rfl⟩
  obtain ⟨b,hb⟩ := (mem_totalDegreeSpace_iff (evalPolynomial c)).mp hp
  refine ⟨b,?_⟩
  rw [hb]
  exact hc'.filter_mono (ae_mono (Measure.restrict_mono_set volume (S.subset j)))

/-- Iterated geometric refinement yields the corresponding transitive
inclusion, without a separate nodal-basis or coefficient-surjectivity gate. -/
theorem fullSpace_trans (D : TopologicalSpace.Opens (E d))
    {degree₀ : ι → ℕ} {cells₀ : ι → Set (E d)}
    {degree₁ : κ → ℕ} {cells₁ : κ → Set (E d)}
    {degree₂ : ν → ℕ} {cells₂ : ν → Set (E d)}
    (S : AffineSubdivision degree₀ cells₀ degree₁ cells₁)
    (T : AffineSubdivision degree₁ cells₁ degree₂ cells₂)
    (hc₀ : ∀ i, MeasurableSet (cells₀ i))
    (hb₀ : ∀ i, Bornology.IsBounded (cells₀ i))
    (hc₂ : ∀ i, MeasurableSet (cells₂ i))
    (hb₂ : ∀ i, Bornology.IsBounded (cells₂ i)) :
    fullAffineP D degree₀ cells₀ hc₀ hb₀ ≤ fullAffineP D degree₂ cells₂ hc₂ hb₂ :=
  (S.trans T).fullSpace_le D hc₀ hb₀ hc₂ hb₂

end AffineSubdivision

/-- A family-level nesting theorem with the exact refinement witness
required at each consecutive stage. Stage indices may change cell types. -/
theorem fullAffineP_monotone_of_subdivision
    (D : TopologicalSpace.Opens (E d)) (Index : ℕ → Type*)
    (degree : ∀ n, Index n → ℕ) (cells : ∀ n, Index n → Set (E d))
    (hc : ∀ n i, MeasurableSet (cells n i))
    (hb : ∀ n i, Bornology.IsBounded (cells n i))
    (S : ∀ n, AffineSubdivision (degree n) (cells n) (degree (n+1)) (cells (n+1))) :
    Monotone (fun n => fullAffineP D (degree n) (cells n) (hc n) (hb n)) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (S n).fullSpace_le D (hc n) (hb n) (hc (n+1)) (hb (n+1))

end RitzPk
