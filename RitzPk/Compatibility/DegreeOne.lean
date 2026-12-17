import RitzPk.Analysis.InnerPkRitz
import RitzMain.Analysis.FullAffineRitz

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set

variable {d : ℕ} {ι : Type*}

theorem cellPolynomialSpace_one_eq (S : Set (E d)) (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) :
    cellPolynomialSpace 1 S hS hb = cellAffineSpace S hS hb := by
  ext u
  rw [mem_cellPolynomialSpace_iff_function, mem_cellAffineSpace_iff, totalDegree_one_eq_affine]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨a,L,he⟩ := (mem_affineFunctions_iff f).mp hf
    rw [← he] at h
    exact ⟨a,L,h⟩
  · rintro ⟨a,L,h⟩
    exact ⟨fun x => a+L x, (mem_affineFunctions_iff _).mpr ⟨a,L,rfl⟩, h⟩

/-- Even for null cells the local ranges agree. No regularity or nondegeneracy
premise is used for this degree-one equality. -/
theorem fullAffinePk_one_eq (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i)) :
    fullAffinePk Ω 1 cells hcell hbounded = fullP1 Ω cells hcell hbounded := by
  simp only [fullAffinePk, fullAffineP, fullLocalRange, fullP1, cellPolynomialSpace_one_eq]

theorem extendedAffineP_one_eq (D Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i)) :
    extendedTrial D Ω h (fullAffinePk D 1 cells hcell hbounded) =
      extendedFullP1 D Ω h cells hcell hbounded := by
  unfold extendedTrial extendedFullP1
  rw [fullAffinePk_one_eq]

variable [Fintype ι]

theorem fullAffinePkRitz_one_eq (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i) :
    fullAffinePkRitz hd Ω hΩ 1 cells hcell hbounded hcover =
      fullP1Ritz hd Ω hΩ cells hcell hbounded hcover := by
  apply ContinuousLinearMap.ext
  intro w
  apply fullP1Ritz_unique hd Ω hΩ cells hcell hbounded hcover w
  · rw [← fullAffinePk_one_eq]
    exact fullAffinePRitz_mem hd Ω hΩ (fun _ => 1) cells hcell hbounded hcover w
  · intro v
    let v' : fullAffinePk Ω 1 cells hcell hbounded :=
      ⟨v, by rw [fullAffinePk_one_eq]; exact v.property⟩
    exact fullAffinePRitz_variational hd Ω hΩ (fun _ => 1) cells hcell hbounded hcover w v'

theorem innerAffinePRitz_one_eq (hd : 2 ≤ d) (Ω D : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (h : D ≤ Ω)
    (hD : Bornology.IsBounded (D : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i) :
    innerAffinePRitz hd D Ω h hD (fun _ => 1) cells hcell hbounded hcover =
      innerAffineRitz hd Ω hΩ D h cells hcell hbounded hcover := by
  apply ContinuousLinearMap.ext
  intro w
  apply innerAffineRitz_unique hd Ω hΩ D h cells hcell hbounded hcover w
  · rw [← extendedAffineP_one_eq]
    exact innerAffinePRitz_mem hd D Ω h hD (fun _ => 1) cells hcell hbounded hcover w
  · intro v
    let v' : extendedTrial D Ω h (fullAffinePk D 1 cells hcell hbounded) :=
      ⟨v, by rw [extendedAffineP_one_eq]; exact v.property⟩
    exact innerAffinePRitz_variational hd D Ω h hD (fun _ => 1) cells hcell hbounded hcover w v'

/-- On a physical affine cell, the full polynomial range has the same
pointwise polynomial representative convention as pulling back by the
inverse affine map. This is an AE statement on the PHYSICAL cell. It does
not claim arbitrary coordinate maps preserve Lebesgue measure. -/
theorem mem_cellPolynomialSpace_iff_affine_inverse (k : ℕ) (S : Set (E d))
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (u : CellFunctionL2 S)
    (A B : E d →ᵃ[ℝ] E d) (hAB : ∀ x, A (B x) = x) :
    u ∈ cellPolynomialSpace k S hS hb ↔
      ∃ p : E d → ℝ, p ∈ totalDegreeSpace d k ∧
        u =ᵐ[volume.restrict S] (fun x => p (B x)) := by
  rw [mem_cellPolynomialSpace_iff_function]
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨fun x => f (A x), totalDegree_comp_affine hf A, ?_⟩
    simpa only [hAB] using he
  · rintro ⟨p,hp,he⟩
    exact ⟨fun x => p (B x), totalDegree_comp_affine hp B, he⟩

end RitzPk
