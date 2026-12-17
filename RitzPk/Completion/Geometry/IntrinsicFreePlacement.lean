import RitzPk.Completion.Core.SignedCertificates
import RitzPk.Completion.Geometry.HostProbeRestriction
import RitzPk.Completion.Geometry.HostTransport

/-!
# Placement by literal retention of mapped cells

The global mesh contains every actual local mapped cell, with both
charts unchanged. Pairwise almost-everywhere disjointness and the local
cover imply the needed exterior condition. No pointwise separation at
common faces or compatibility of adjacent parametrizations is used.
The local bound is required for free probes, including arbitrary boundary
trace. An estimate for local Dirichlet trials alone would be insufficient.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.IntrinsicFreePlacement
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Distributions BigOperators

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

/-- Every free probe has finite actual essential supremum. Polynomial
representatives are used only on their intersections with the open set.
The bound in this proof may depend on the probe and the mesh. -/
theorem freeSup_ne_top {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) : freeMappedSup v ≠ ⊤ := by
  classical
  choose c hc using v.polynomial
  choose C hC using fun i => (M.T i).physicalPolynomial_bound (c i)
  let L := ∑ i, max 0 (C i)
  have hle (i : Fin M.n) : C i ≤ L :=
    (le_max_right 0 (C i)).trans (Finset.single_le_sum
      (fun j _ => le_max_left 0 (C j)) (Finset.mem_univ i))
  have hpoly : ∀ᵐ x ∂volume, ∀ i : Fin M.n,
      x ∈ (M.T i).cell ∩ (D : Set (E d)) →
        v.value x = (M.T i).physicalPolynomial (c i) x :=
    ae_all_iff.mpr (fun i => (ae_restrict_iff'
      ((M.T i).compactCell.measurableSet.inter D.isOpen.measurableSet)).mp (hc i))
  have hbound : ∀ᵐ x ∂volume.restrict (D : Set (E d)), ‖v.value x‖ ≤ L := by
    apply (ae_restrict_iff' D.isOpen.measurableSet).mpr
    filter_upwards [hpoly,M.ae_cover] with x hx hcover hxD
    obtain ⟨i,hi⟩ := hcover hxD
    rw [hx i ⟨hi,hxD⟩]
    exact (hC i x hi).trans (hle i)
  rw [freeMappedSup,eLpNorm_exponent_top]
  exact ((eLpNormEssSup_le_of_ae_bound hbound).trans_lt ENNReal.ofReal_lt_top).ne

/-- Every unretained outer cell misses D almost everywhere. This is a
consequence of the two actual meshes and the exact retention equations. -/
theorem exterior_ae (M : MappedMesh D) (N : MappedMesh Ω)
    (parent : Fin M.n → Fin N.n) (hsame : ∀ j, M.T j = N.T (parent j))
    (i : Fin N.n) (hi : i ∉ range parent) :
    ∀ᵐ x ∂volume.restrict (N.T i).cell, x ∉ (D : Set (E d)) := by
  have hmiss : ∀ᵐ x ∂volume, ∀ j : Fin M.n,
      x ∉ (N.T i).cell ∩ (M.T j).cell := by
    apply ae_all_iff.mpr
    intro j
    have hij : i ≠ parent j := fun h => hi ⟨j,h.symm⟩
    rw [hsame j]
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using (N.aeDisjoint hij).eq
  apply (ae_restrict_iff' (N.T i).compactCell.measurableSet).mpr
  filter_upwards [hmiss,M.ae_cover] with x hx hcover hxi hxD
  obtain ⟨j,hj⟩ := hcover hxD
  exact hx j ⟨hxi,hj⟩

/-- No trace identification is required. Membership concerns the same
entire polynomial pieces on retained cells and zero on all others. -/
theorem dual_mem (h : D ≤ Ω) (M : MappedMesh D) (N : MappedMesh Ω)
    (parent : Fin M.n → Fin N.n) (hsame : ∀ j, M.T j = N.T (parent j))
    (k : ℕ) (z : (M.pkStage k).V) :
    H01_inclusion h (z.val : H01 D) ∈ (N.pkStage k).V := by
  classical
  apply (mem_fullMappedP_iff Ω (fun _ => k) N.T _).mpr
  intro i
  by_cases hi : i ∈ range parent
  · obtain ⟨j,rfl⟩ := hi
    rw [← hsame j]
    exact (mem_fullMappedP_iff D (fun _ => k) M.T (z.val : H01 D)).mp z.property j
  · refine ⟨0,?_⟩
    have hz : ∀ᵐ x ∂volume, x ∉ (D : Set (E d)) → H01_value D (z.val : H01 D) x = 0 :=
      (H01_zero_outside D (z.val : H01 D).property).1
    filter_upwards [ae_restrict_of_ae hz,exterior_ae M N parent hsame i hi] with x hx hmiss
    change H01_value D (z.val : H01 D) x = (N.T i).physicalPolynomial (0 : Coefficients d k) x
    rw [hx hmiss]
    simp [MappedCell.physicalPolynomial,evalPolynomial]

/-- The entire global free reaction is preserved. Finiteness is proved
before converting either essential supremum to a real value. -/
theorem free_reaction (h : D ≤ Ω) (M : MappedMesh D) (N : MappedMesh Ω)
    (parent : Fin M.n → Fin N.n) (hsame : ∀ j, M.T j = N.T (parent j))
    (k : ℕ) (z : H01 D) {C : ℝ} (hC : 0 ≤ C)
    (hreact : ∀ v : FreeMappedProbe M (fun _ => k), freeMappedSup v ≠ ⊤ →
      |freeMappedPair v z| ≤ C*(freeMappedSup v).toReal) :
    ∀ v : FreeMappedProbe N (fun _ => k),
      |freeMappedPair v (H01_inclusion h z)| ≤ C*(freeMappedSup v).toReal := by
  intro v
  let w := Host.restrictFreeProbe h N M parent hsame k v
  have hs : freeMappedSup w ≤ freeMappedSup v :=
    Host.restrictFreeProbe_sup_le h N M parent hsame k v
  have he : freeMappedPair w z = freeMappedPair v (H01_inclusion h z) :=
    Host.restrictFreeProbe_pair h N M parent hsame k v z
  rw [← he]
  exact (hreact w (freeSup_ne_top w)).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (freeSup_ne_top v) hs) hC)

/-- The same support, literal extended test, full dual, signal, source
gradient and reaction survive placement. No target mesh is constructed
here. Geometry supplies the host and the retention equations. -/
theorem place (h : D ≤ Ω) (M : MappedMesh D) (N : MappedMesh Ω)
    (parent : Fin M.n → Fin N.n) (hsame : ∀ j, M.T j = N.T (parent j))
    (k : ℕ) {K : Set (E d)} {s C : ℝ} (hC : 0 ≤ C)
    (P : SignedStageCertificate (M.pkStage k) K s C)
    (hreact : ∀ v : FreeMappedProbe M (fun _ => k), freeMappedSup v ≠ ⊤ →
      |freeMappedPair v (P.dual.val : H01 D)| ≤ C*(freeMappedSup v).toReal) :
    ∃ Q : SignedStageCertificate (N.pkStage k) K s C,
      Q.input = affineExtendTest h P.input ∧
      (Q.dual.val : H01 Ω) = H01_inclusion h (P.dual.val : H01 D) ∧
      H01_gradient Ω (H01_test Ω Q.input) = H01_gradient D (H01_test D P.input) ∧
      ∀ v : FreeMappedProbe N (fun _ => k),
        |freeMappedPair v (Q.dual.val : H01 Ω)| ≤ C*(freeMappedSup v).toReal := by
  have hfree := free_reaction h M N parent hsame k (P.dual.val : H01 D) hC hreact
  let Q : SignedStageCertificate (N.pkStage k) K s C := {
    input := affineExtendTest h P.input
    support := P.support
    unit := (affineExtendTest_eLpNorm h P.input ∞).trans P.unit
    dual := ⟨H01_inclusion h (P.dual.val : H01 D), dual_mem h M N parent hsame k P.dual⟩
    signal_bound := by
      rw [affineExtendTest_H01]
      exact P.signal_bound
    allProbe := by
      obtain ⟨free⟩ := mappedTrial_freeRepresentation N k
      intro v
      have hb := hfree (free.probe v)
      rw [free.pair_eq,free.sup_eq] at hb
      exact hb }
  exact ⟨Q,rfl,rfl,affineExtendTest_gradient h P.input,hfree⟩

end RitzPk.Completion.Geometry.IntrinsicFreePlacement
