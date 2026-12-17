import RitzPk.PreselectV9Main
import RitzPk.FitV8Paper
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.V09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry Set MeasureTheory Filter Metric
open NodalImage RawSupply
open scoped Classical ENNReal Distributions Topology NNReal

variable {d q : ℕ} {D O : TopologicalSpace.Opens (E d)} {M : MappedMesh D}

def boundaryCells (N : MappedMesh D) : Set (MappedCell d) :=
  {T | (∃ i, N.T i = T) ∧ (T.cell ∩ frontier (D : Set (E d))).Nonempty}

structure Inheritance (R : OneHostReplacement M) : Prop where
  exactCells : boundaryCells R.mesh = boundaryCells M
  nodes : ∀ (A : TopologicalSpace.Opens (E d)) (p : ℕ), 1 ≤ p →
    OnBoundary A M p → OnBoundary A R.mesh p
  laws : ∀ L : Set (MappedCell d) → ℝ → Prop,
    (∀ S x y, 0 ≤ y → y ≤ x → x ≤ 2*y → L S x → L S y) →
    L (boundaryCells M) M.maxDiameter → L (boundaryCells R.mesh) R.mesh.maxDiameter
  rate : ∀ (f : Set (MappedCell d) → ℝ) (w : ℝ → ℝ) (A C : ℝ), 0 ≤ C →
    (∀ x y, 0 ≤ y → y ≤ x → x ≤ 2*y → w x ≤ A*w y) →
    f (boundaryCells M) ≤ C*w M.maxDiameter →
    f (boundaryCells R.mesh) ≤ C*A*w R.mesh.maxDiameter

theorem boundary_law (R : OneHostReplacement M) (hi : (M.T R.host).cell ⊆ (D : Set (E d))) :
    Inheritance R := by
  have he : boundaryCells R.mesh = boundaryCells M := by
    ext T
    constructor
    · rintro ⟨⟨i,rfl⟩,x,hx,hf⟩
      have hn : R.parent i ≠ R.host := by
        intro h
        have hp := cell_subset_of_unchanged_map (M.T (R.parent i)) (R.mesh.T i)
          (R.reference i) (R.referenceInto i) (R.unchanged i) hx
        rw [h] at hp
        exact hf.2 (D.isOpen.interior_eq.symm ▸ hi hp)
      exact ⟨⟨_,(R.noExtraExterior i hn).symm⟩,x,hx,hf⟩
    · rintro ⟨⟨i,rfl⟩,x,hx,hf⟩
      have hn : i ≠ R.host := by
        rintro rfl
        exact hf.2 (D.isOpen.interior_eq.symm ▸ hi hx)
      exact ⟨R.everyExterior i hn,x,hx,hf⟩
  have hu := R.maximumUpper
  have hl : M.maxDiameter ≤ 2*R.mesh.maxDiameter := by linarith [R.maximumLower]
  have h0 : 0 ≤ R.mesh.maxDiameter := by linarith
  refine ⟨he,fun _ _ hp h => preserve_nodes R hp h hi,?_,?_⟩
  · intro L hL h
    rw [he]
    exact hL _ _ _ h0 hu hl h
  · intro f w A C hc hw h
    rw [he,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (hw _ _ h0 hu hl) hc)

theorem Inheritance.power {R : OneHostReplacement M} (h : Inheritance R)
    (f : Set (MappedCell d) → ℝ) {p C : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ C)
    (he : f (boundaryCells M) ≤ C*M.maxDiameter^p) :
    f (boundaryCells R.mesh) ≤ C*2^p*R.mesh.maxDiameter^p := by
  apply h.rate f (fun t => t^p) _ _ hc _ he
  intro x y hy hxy h
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy]
  exact Real.rpow_le_rpow (hy.trans hxy) h hp

end RitzPk.Completion.Public.PolynomialHistory.V09
end
