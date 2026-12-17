import RitzPk.Completion.Geometry.PersistentFixedHistory

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Plateau
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Metric PersistentReference
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem macro_product (b : AffineBasis (Fin (d+1)) ℝ (E d))
    {n m : ℕ} {hn : 0<n} {hm : 0<m}
    (q : OrderedGridCellLabel d n hn) (r : OrderedGridCellLabel d m hm) :
    ∃ t : OrderedGridCellLabel d (n*m) (Nat.mul_pos hn hm),
      macroGridBases (macroGridBases b n hn q) m hm r =
        macroGridBases b (n*m) (Nat.mul_pos hn hm) t := by
  rcases q with ⟨⟨v,σ⟩,hv⟩
  rcases r with ⟨⟨w,τ⟩,hw⟩
  let u : Fin d → Fin (n*m) := fun i =>
    ⟨(v i).val*m+(w (σ.symm i)).val, by
      have h := Nat.mul_le_mul_right m (v i).isLt
      rw [Nat.succ_mul] at h
      exact (Nat.add_lt_add_left (w (σ.symm i)).isLt _).trans_le h⟩
  let hp := Nat.mul_pos hn hm
  have hgrid : (CoordinateSimilarity.grid (n*m) hp u (τ.trans σ)).affine =
      (CoordinateSimilarity.grid n hn v σ).affine.comp
        (CoordinateSimilarity.grid m hm w τ).affine := by
    ext x i
    change (↑((v i).val*m+(w (σ.symm i)).val) : ℝ) / ↑(n*m) +
        (↑(n*m) : ℝ)⁻¹*x (τ.symm (σ.symm i)) =
      ((v i).val : ℝ) / n + (n : ℝ)⁻¹ *
        (((w (σ.symm i)).val : ℝ) / m + (m : ℝ)⁻¹*x (τ.symm (σ.symm i)))
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hm' : (m : ℝ) ≠ 0 := by positivity
    field_simp [hn',hm'] <;> ring
  have he : macroGridCellBasis (macroGridCellBasis b n hn v σ) m hm w τ =
      macroGridCellBasis b (n*m) hp u (τ.trans σ) := by
    apply DFunLike.coe_injective
    funext a
    rw [macroGridCellBasis_apply,macro_grid_chart,macroGridCellBasis_apply,
      ← CoordinateSimilarity.grid_chain (n*m) hp u (τ.trans σ),hgrid,
      AffineMap.comp_apply,AffineMap.comp_apply,CoordinateSimilarity.grid_chain]
  have ha : orderedCellAdmissible (n*m) hp u (τ.trans σ) := by
    intro i
    have hi := (macroGridCellBasis_carrier_subset_macro b n hn v σ hv)
      (macroGridCellBasis_vertices_subset_macro (macroGridCellBasis b n hn v σ)
        m hm w τ hw (mem_range_self i))
    rw [he,macroGridCellBasis_apply,← macroReferenceMap_image_orderedUnitSimplex] at hi
    obtain ⟨x,hx,heq⟩ := hi
    exact (macroReferenceMap_injective b heq) ▸ hx
  exact ⟨⟨⟨u,τ.trans σ⟩,ha⟩,he⟩

def Exterior (R : FixedRealization D) (O : Order R.mesh)
    (M : MappedMesh D) (U : Order M) (level : ℕ) : Prop :=
  ∀ i, ¬ M.WholeMapAffine i →
    ∃ (p : Fin R.mesh.n) (t : OrderedGridCellLabel d (2^level) (pow_pos (by norm_num) level)),
      (M.T i).forward = (R.mesh.T p).forward ∧
      orderedReferenceBasis M U i = macroGridBases (orderedReferenceBasis R.mesh O p)
        (2^level) (pow_pos (by norm_num) level) t

namespace Exterior
open PersistentReference.Grid

variable (R : FixedRealization D) (O : Order R.mesh)

theorem start (level : ℕ) :
    Exterior R O (rawMesh R O (2^level) (pow_pos (by norm_num) level))
      (inheritedOrder R O (2^level) (pow_pos (by norm_num) level)) level := by
  intro i _
  let hN : 0 < 2^level := pow_pos (by norm_num) level
  let a := (enumeration R.mesh O (2^level) hN).symm i
  refine ⟨a.1,chainLabel R.mesh O (2^level) hN a,rfl,?_⟩
  simpa only [a,Equiv.apply_symm_apply] using!
    inherited_orderedReferenceBasis R O (2^level) hN a

theorem nonaffine_parent {V : FixedRealization D} (S : PersistentFixed.RawSubdivision V)
    (i : Fin S.mesh.n) (hi : ¬ S.mesh.WholeMapAffine i) :
    ¬ V.mesh.WholeMapAffine (S.parent i) := by
  rintro ⟨A,hA⟩
  apply hi
  exact ⟨A,fun x hx => (congrFun (S.forward_eq i) x).trans (hA (S.referenceInto i hx))⟩

variable {R O}
theorem grid {V : FixedRealization D} {U : Order V.mesh} {level : ℕ}
    (H : Exterior R O V.mesh U level) (q : ℕ) :
    Exterior R O (rawMesh V U (2^q) (pow_pos (by norm_num) q))
      (inheritedOrder V U (2^q) (pow_pos (by norm_num) q)) (level+q) := by
  intro i hi
  let hN : 0 < 2^q := pow_pos (by norm_num) q
  let a := (enumeration V.mesh U (2^q) hN).symm i
  let r := chainLabel V.mesh U (2^q) hN a
  have hn : ¬ V.mesh.WholeMapAffine a.1 :=
    nonaffine_parent (rawFixedSubdivision V U (2^q) hN) i hi
  obtain ⟨p,t,hf,he⟩ := H a.1 hn
  have hb : orderedReferenceBasis (rawMesh V U (2^q) hN) (inheritedOrder V U (2^q) hN) i =
      macroGridBases (orderedReferenceBasis V.mesh U a.1) (2^q) hN r := by
    simpa only [a,r,Equiv.apply_symm_apply] using! inherited_orderedReferenceBasis V U (2^q) hN a
  rw [he] at hb
  refine ⟨p,?_⟩
  suffices h : ∀ N (hpos : 0 < N), N = 2^level*2^q →
      ∃ s : OrderedGridCellLabel d N hpos,
        ((rawMesh V U (2^q) (pow_pos (by norm_num) q)).T i).forward = (R.mesh.T p).forward ∧
        orderedReferenceBasis (rawMesh V U (2^q) hN) (inheritedOrder V U (2^q) hN) i =
          macroGridBases (orderedReferenceBasis R.mesh O p) N hpos s by
    exact h (2^(level+q)) (pow_pos (by norm_num) (level+q)) (pow_add _ _ _)
  rintro N hpos rfl
  obtain ⟨s,hs⟩ := macro_product (orderedReferenceBasis R.mesh O p) t r
  exact ⟨s,hf,hb.trans hs⟩

theorem replace {V : FixedRealization D} {U : Order V.mesh} {level : ℕ}
    (H : Exterior R O V.mesh U level) (host : Fin V.mesh.n)
    (N : BoundaryFittedMesh (FixedHost.referenceOpen V.mesh host))
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis V.mesh host) ≤ N.complex)
    (ha : V.mesh.WholeMapAffine host) :
    Exterior R O (FixedHost.mesh V host N) (wholeBoundaryOrder V U host N) level := by
  intro i hi
  have hn : ¬ V.mesh.WholeMapAffine (FixedHost.parent V host N i) :=
    nonaffine_parent (replacementRawSubdivision V host N hboundary) i hi
  rcases FixedHost.index_cases V host N i with ⟨j,hj,rfl⟩ | ⟨s,rfl⟩
  · rw [FixedHost.parent_exterior] at hn
    obtain ⟨p,t,hf,he⟩ := H j hn
    refine ⟨p,t,?_,(wholeBoundaryOrder_orderedBasis_exterior V U host N j hj).trans he⟩
    rw [FixedHost.exterior_cell]
    exact hf
  · rw [FixedHost.parent_inserted] at hn
    exact (hn ha).elim

end Exterior
end RitzPk.Completion.Geometry.Plateau
