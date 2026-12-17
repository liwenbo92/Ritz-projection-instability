import RitzPk.PreselectV9Data
import RitzPk.RadialHostV5Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.V09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry Set MeasureTheory Filter Metric
open NodalImage RawSupply
open scoped Classical ENNReal Distributions Topology NNReal
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {P : BoundaryPresentation Ω q} {J : P.MixedJoins q}
  {ω : ℝ → ℝ}

variable {d : ℕ} {O D : TopologicalSpace.Opens (E d)} {M N : MappedMesh D}

def OnBoundary (O : TopologicalSpace.Opens (E d)) (M : MappedMesh D) (q : ℕ) : Prop :=
  ∀ i s, M.physicalFace i s ⊆ frontier (D : Set (E d)) →
    ∀ a : Fin (d+1) → ℕ, (∑ t, a t) = q → (∀ t, t ∉ s → a t = 0) →
      (M.T i).forward ((q : ℝ)⁻¹ • ∑ t, (a t : ℝ) • M.vertices i t) ∈
        frontier (O : Set (E d))

/-- The vertices are stored separately from the chart. Recover the permutation. -/
theorem labels {i : Fin M.n} {j : Fin N.n} (he : M.T i = N.T j) :
    ∃ e : Equiv.Perm (Fin (d+1)), ∀ t, N.vertices j (e t) = M.vertices i t := by
  have hv (a : Fin (d+1)) : ∃ b, N.vertices j b = M.vertices i a := by
    have h : M.vertices i a ∈ Set.extremePoints ℝ (convexHull ℝ (range (N.vertices j))) := by
      rw [← N.refSimplex j,← he,M.refSimplex i]
      have hx := AvailableHost.basis_vertex_extreme_in_face (FixedChart.referenceBasis M i)
        Finset.univ a (Finset.mem_univ a)
      rw [Finset.coe_univ,image_univ] at hx
      exact hx
    obtain ⟨b,hb⟩ := extremePoints_convexHull_subset h
    exact ⟨b,hb⟩
  choose e h using hv
  have hi : Function.Injective e := by
    intro a b hab
    apply (M.independent i).injective
    rw [← h,← h,hab]
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hi),h⟩

theorem preserve_nodes (R : OneHostReplacement M) (hq : 1 ≤ q)
    (h : OnBoundary O M q) (hi : (M.T R.host).cell ⊆ (D : Set (E d))) :
    OnBoundary O R.mesh q := by
  intro i s hs a ha hz
  have hn : R.parent i ≠ R.host := by
    intro he
    have hne : s.Nonempty := by
      by_contra hc
      have he' : ∀ t, a t = 0 := fun t => hz t (fun ht => hc ⟨t,ht⟩)
      simp only [he',Finset.sum_const_zero] at ha
      omega
    obtain ⟨t,ht⟩ := hne
    have hm : (R.mesh.T i).forward (R.mesh.vertices i t) ∈ R.mesh.physicalFace i s :=
      ⟨_,subset_convexHull ℝ _ (mem_image_of_mem _ (show t ∈ (s : Set _) from ht)),rfl⟩
    have hp := cell_subset_of_unchanged_map (M.T (R.parent i)) (R.mesh.T i)
      (R.reference i) (R.referenceInto i) (R.unchanged i) (mappedPhysicalFace_subset _ _ _ hm)
    rw [he] at hp
    exact (hs hm).2 (D.isOpen.interior_eq.symm ▸ hi hp)
  have he := R.noExtraExterior i hn
  obtain ⟨e,hv⟩ := labels he
  have hs' : M.physicalFace (R.parent i) (s.image e) = R.mesh.physicalFace i s := by
    unfold MappedMesh.physicalFace MappedMesh.referenceFace
    rw [he,Finset.coe_image,image_image,show (fun t => M.vertices (R.parent i) (e t)) =
      R.mesh.vertices i from funext hv]
  have hb := h (R.parent i) (s.image e) (hs' ▸ hs) (a ∘ e.symm)
    ((e.symm.sum_comp a).trans ha) (fun t ht => hz _ (fun hm =>
      ht (Finset.mem_image.mpr ⟨_,hm,e.apply_symm_apply t⟩)))
  rw [← Equiv.sum_comp e (fun t => ((a ∘ e.symm) t : ℝ) • M.vertices (R.parent i) t)] at hb
  rw [he]
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,hv] using hb
end RitzPk.Completion.Public.PolynomialHistory.V09
