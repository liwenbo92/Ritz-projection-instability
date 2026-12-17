import RitzPk.FitV8Paper
noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Completion Completion.Public Set Metric Filter
open scoped Topology Classical

variable {N d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}
  {P : BoundaryPresentation Ω q}

namespace Data
variable (B)

def oscSet (t : ℝ) : Set ℝ := insert 0
  {v | ∃ σ, ∃ h : σ ∈ B.facets, ∃ x ∈ face σ, ∃ y ∈ face σ, dist x y ≤ |t| ∧
    v = ‖iteratedFDeriv ℝ q (B.patch σ h).map x - iteratedFDeriv ℝ q (B.patch σ h).map y‖}

def modulus (t : ℝ) : ℝ := |t| + sSup (B.oscSet t)

theorem osc_bounded (t : ℝ) : BddAbove (B.oscSet t) := by
  have piece (a : ↥B.facets) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ face a.val,
      ‖iteratedFDeriv ℝ q (B.patch a.val a.property).map x‖ ≤ C := by
    let f := B.patch a.val a.property
    have hc : ContinuousOn (iteratedFDeriv ℝ q f.map) f.neighborhood :=
      (f.regular.continuousOn_iteratedFDerivWithin le_rfl f.isOpen.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f.map) q f.isOpen).symm
    obtain ⟨C,h⟩ := (face_compact a.val).exists_bound_of_continuousOn (hc.mono f.contains)
    exact ⟨max 0 C,le_max_left _ _,fun x hx => (h x hx).trans (le_max_right _ _)⟩
  choose C hC hc using piece
  refine ⟨2 * ∑ a, C a,?_⟩
  rintro v (rfl | ⟨σ,h,x,hx,y,hy,_,rfl⟩)
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => hC a)
  let a : ↥B.facets := ⟨σ,h⟩
  have hi : C a ≤ ∑ i, C i := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ a)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((hc a x hx).trans hi) ((hc a y hy).trans hi))

theorem le_modulus (t : ℝ) : |t| ≤ B.modulus t :=
  le_add_of_nonneg_right (le_csSup (B.osc_bounded t) (mem_insert _ _))

theorem modulus_mono : MonotoneOn B.modulus (Ici 0) := by
  intro x hx y hy hxy
  have h : |x| ≤ |y| := by rwa [abs_of_nonneg hx,abs_of_nonneg hy]
  apply add_le_add h
  apply csSup_le_csSup (B.osc_bounded y) ⟨0,mem_insert _ _⟩
  rintro v (rfl | ⟨σ,hσ,u,hu,w,hw,huw,rfl⟩)
  · exact mem_insert _ _
  · exact Or.inr ⟨σ,hσ,u,hu,w,hw,huw.trans h,rfl⟩

end Data
end RitzPk.Presentation
