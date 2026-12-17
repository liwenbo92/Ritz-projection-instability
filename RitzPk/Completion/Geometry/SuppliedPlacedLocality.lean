import RitzPk.Completion.Geometry.SuppliedNormalizedPlacement
import RitzPk.Completion.Geometry.PersistentCommonInputLocality
import RitzPk.Completion.Geometry.HostCutoff
import RitzPk.Completion.Inputs.OpenHostSeriesEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedNormalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set MeasureTheory Metric SuppliedFamily PersistentCommonInput
open RitzPk.Completion.Inputs
open scoped Classical ENNReal Distributions Topology

variable {d k : ℕ} {D O A U Q : TopologicalSpace.Opens (E d)}
  {K : Set (E d)} {s C : ℝ} {N : MappedMesh D}

/-- A witness attached to a specified physical certificate. The degree,
mesh, input, and restricted dual are those of Z. -/
structure PlacedLocality (Z : SignedStageCertificate (N.pkStage k) K s C)
    (U : TopologicalSpace.Opens (E d)) where
  inside : U ≤ D
  profile : TestFunction U ℝ ⊤
  localDual : H01 U
  input_eq : Z.input = affineExtendTest inside profile
  dual_eq : (Z.dual.val : H01 D) = H01_inclusion inside localDual
  positive : ∀ x, 0 ≤ profile x

namespace PlacedLocality

variable {Z : SignedStageCertificate (N.pkStage k) K s C} (W : PlacedLocality Z U)

theorem input_H01 :
    H01_test D Z.input = H01_inclusion W.inside (H01_test U W.profile) := by
  rw [W.input_eq,affineExtendTest_H01]

include W in
theorem input_support : tsupport (Z.input : E d → ℝ) ⊆ (U : Set (E d)) := by
  rw [W.input_eq]
  exact extendedTest_support W.inside W.profile

include W in
theorem source_supported :
    SupportedDual D (H01_test D Z.input) (U : Set (E d)) := by
  rw [W.input_H01]
  exact inclusion_supported W.inside _

include W in
theorem dual_supported :
    SupportedDual D (Z.dual.val : H01 D) (U : Set (E d)) := by
  rw [W.dual_eq]
  exact inclusion_supported W.inside _

theorem profile_unit :
    eLpNorm (W.profile : E d → ℝ) ∞ (volume.restrict (U : Set (E d))) = 1 := by
  rw [← affineExtendTest_eLpNorm W.inside W.profile ∞,← W.input_eq]
  exact Z.unit

theorem profile_range (x : E d) : 0 ≤ W.profile x ∧ W.profile x ≤ 1 := by
  have h := (Host.smoothTest_unit_bounds_peak U W.profile W.profile_unit).1 x
  exact ⟨W.positive x,by simpa only [abs_of_nonneg (W.positive x)] using h⟩

theorem profile_peak : ∃ x, W.profile x = 1 := by
  obtain ⟨_,σ,hσ,x,hx⟩ := Host.smoothTest_unit_bounds_peak U W.profile W.profile_unit
  have h := congrArg abs hx
  rw [abs_mul,hσ,one_mul,abs_of_nonneg (W.positive x),abs_one] at h
  exact ⟨x,h⟩

theorem profile_energy :
    ‖H01_gradient U (H01_test U W.profile)‖ =
      ‖H01_gradient D (H01_test D Z.input)‖ := by
  rw [W.input_H01,H01_inclusion_gradient]

/-- The bank construction may repack the certificate with larger support
and different numerical labels. Equality of both physical objects suffices
to carry locality across this step. The target certificate already owns
its own full-space membership and all-probe estimate. -/
def repack {N' : MappedMesh D} {k' : ℕ} {K' : Set (E d)} {s' C' : ℝ}
    (Z' : SignedStageCertificate (N'.pkStage k') K' s' C')
    (hi : Z'.input = Z.input) (hz : (Z'.dual.val : H01 D) = (Z.dual.val : H01 D)) :
    PlacedLocality Z' U where
  inside := W.inside
  profile := W.profile
  localDual := W.localDual
  input_eq := hi.trans W.input_eq
  dual_eq := hz.trans W.dual_eq
  positive := W.positive

/-- The same physical open host can be indexed by its image description
or by the interior of its original closed cell. -/
def reindex {V : TopologicalSpace.Opens (E d)} (he : U = V) :
    PlacedLocality Z V := by
  subst V
  exact W

section Series

variable (G : OpenHostSources O) (j : ℕ) (L : PlacedLocality Z (G.host j))
  (hprofile : L.profile = G.profile j) (hO : O ≤ A) (hD : D ≤ A)

include L hprofile in
/-- No assumption D ≤ O or O ≤ D enters the identification. -/
theorem selected_input_ambient :
    H01_inclusion hD (H01_test D Z.input) =
      H01_inclusion hO (H01_test O (G.source j)) := by
  rw [L.input_H01,hprofile,G.source_inclusion] <;> rfl

theorem selected_dual_ambient :
    H01_inclusion hD (Z.dual.val : H01 D) =
      H01_inclusion hO (H01_inclusion (G.inside j) L.localDual) := by
  rw [L.dual_eq] <;> rfl

include L hprofile in
/-- No common ambient set is needed merely to transfer the local
gradient budget from the physical stage to the original source. -/
theorem selected_source_gradient :
    H01_gradient O (H01_test O (G.source j)) =
      H01_gradient D (H01_test D Z.input) := by
  rw [G.source_inclusion,L.input_H01,hprofile] <;> simp only [H01_inclusion_gradient]

include L in
/-- Cross terms vanish for every other open-host profile, independently
of its degree and even if the two closed cells touch. -/
theorem inactive_pairing_zero (i : ℕ) (hij : i ≠ j) :
    H01_dirichlet A (H01_inclusion hO (H01_test O (G.source i)))
      (H01_inclusion hD (Z.dual.val : H01 D)) = 0 := by
  rw [selected_dual_ambient (G := G) (j := j) (L := L) (hO := hO) (hD := hD)]
  simpa only [H01_dirichlet,H01_inclusion_gradient] using
    G.cross_local_dual i j hij L.localDual

include L hprofile in
/-- Only the selected term contributes to the physical pairing. -/
theorem selected_series_pairing (a : ℕ → ℝ)
    (hs : Summable (fun i => a i • H01_test O (G.source i))) :
    H01_dirichlet A (H01_inclusion hO (G.input a))
        (H01_inclusion hD (Z.dual.val : H01 D)) =
      a j * H01_dirichlet D (H01_test D Z.input) (Z.dual.val : H01 D) := by
  have h := G.input_pairing_local a hs j L.localDual
  rw [G.source_inclusion j] at h
  rw [L.input_H01,hprofile,L.dual_eq]
  simpa only [H01_dirichlet,H01_inclusion_gradient] using h

include L hprofile in
/-- The actual ambient solve on the final mapped mesh. Finiteness,
membership, all probes and the surviving signal are derived from Z.
The inactive catalogue entries need no trial-space or reaction fields. -/
theorem selected_series_growth (hd : 2 ≤ d) (hC : 0 < C) (a : ℕ → ℝ)
    (hs : Summable (fun i => a i • H01_test O (G.source i))) (ha : 0 ≤ a j) :
    physicalEssentialSup A
        ((N.pkStage k).ambientRitz A hD hd (H01_inclusion hO (G.input a))) ≠ ⊤ ∧
      (a j * s)/C ≤ (physicalEssentialSup A
        ((N.pkStage k).ambientRitz A hD hd (H01_inclusion hO (G.input a)))).toReal := by
  let z : extendedTrial D A hD (N.pkStage k).V :=
    ⟨H01_inclusion hD Z.dual.val,⟨Z.dual.val,Z.dual.property,rfl⟩⟩
  apply reaction_lower_bound A _ _
    ((N.pkStage k).ambientRitz_mem A hD hd)
    ((N.pkStage k).ambientRitz_variational A hD hd)
    ((N.pkStage k).ambientSupFinite A hD) z hC
  · intro v
    obtain ⟨u,hu,he⟩ := v.property
    change H01_inclusion hD u = (v : H01 A) at he
    rw [← he]
    change |H01_dirichlet A (H01_inclusion hD u) (H01_inclusion hD Z.dual.val)| ≤ _
    simp only [H01_dirichlet,H01_inclusion_gradient]
    unfold physicalEssentialSup
    rw [inclusion_eLpNorm]
    exact Z.allProbe ⟨u,hu⟩
  · change a j * s ≤ |H01_dirichlet A (H01_inclusion hO (G.input a))
      (H01_inclusion hD (Z.dual.val : H01 D))|
    rw [selected_series_pairing (G := G) (j := j) (L := L)
      (hprofile := hprofile) (hO := hO) (hD := hD) a hs,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left Z.signal_bound ha

include L hprofile in
/-- A summable gradient budget supplies the only series convergence
needed for the common datum. No bound on norms of the duals is used. -/
theorem selected_growth_of_budget (hd : 2 ≤ d) (hC : 0 < C) (a b : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : Summable b)
    (henergy : ∀ i, ‖H01_gradient O (H01_test O (G.source i))‖ ≤ b i) :
    physicalEssentialSup A
        ((N.pkStage k).ambientRitz A hD hd (H01_inclusion hO (G.input a))) ≠ ⊤ ∧
      (a j * s)/C ≤ (physicalEssentialSup A
        ((N.pkStage k).ambientRitz A hD hd (H01_inclusion hO (G.input a)))).toReal := by
  have hs := G.summable hd a b
    (fun i => by rw [abs_of_nonneg (ha i).1]; exact (ha i).2) hb henergy
  exact selected_series_growth (G := G) (j := j) (L := L)
    (hprofile := hprofile) (hO := hO) (hD := hD) hd hC a hs (ha j).1

end Series
end PlacedLocality

section Direct

variable {B : BoundaryFittedMesh Q} {L : ℝ}
  (R : FixedRealization D) (host : Fin R.mesh.n)
  (H : OuterHostClass Q B L) (F : BoundaryFittedMesh H.host.refDomain)
  (e : E d ≃ᵃ[ℝ] E d) (href : e '' H.host.chart.refCell = (R.mesh.T host).refCell)
  (hd : 2 ≤ d)
  (hmap : ∀ x, (R.mesh.T host).forward (e x) =
    SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) (H.host.chart.forward x))
  (hphysical : SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) ''
    (H.host.U : Set (E d)) = interior (R.mesh.T host).cell)
  (hC : 0 ≤ C)
  (P : PositiveStageCertificate
    ((Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior).pkStage k)
    K s C)
  (hreact : ∀ v : FreeMappedProbe
    (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
    (fun _ => k), freeMappedSup v ≠ ⊤ →
      |freeMappedPair v (P.dual.val : H01 H.host.U)| ≤ C*(freeMappedSup v).toReal)

/-- Directly usable with the arguments to directPlacedCertificate.
The physical profile and the compensated local dual are both explicit. -/
def directPlacedCertificate_locality :
    PlacedLocality
      (directPlacedCertificate R host H F e href hd hmap hphysical hC P hreact)
      (SuppliedSimilarity.imageOpen 0 (FixedChart.cell_diameter_pos (by omega) R.mesh host)
        H.host.U) where
  inside := placedHost_inside R host H.host 0
    (FixedChart.cell_diameter_pos (by omega) R.mesh host) hphysical
  profile := SuppliedSimilarity.test 0 (FixedChart.cell_diameter_pos (by omega) R.mesh host)
    H.host.U P.input
  localDual := SuppliedSimilarity.compensated 0
    (FixedChart.cell_diameter_pos (by omega) R.mesh host) H.host.U (P.dual.val : H01 H.host.U)
  input_eq := rfl
  dual_eq := rfl
  positive := fun x => P.nonnegative (SuppliedSimilarity.inv 0 (diam (R.mesh.T host).cell) x)

/-- The stronger certificate over the literal open interior of the
original physical host. No chart-surjectivity premise was added. -/
def directPlacedCertificate_interior :
    PlacedLocality
      (directPlacedCertificate R host H F e href hd hmap hphysical hC P hreact)
      ⟨interior (R.mesh.T host).cell,isOpen_interior⟩ := by
  apply (directPlacedCertificate_locality R host H F e href hd hmap hphysical hC P hreact).reindex
  apply TopologicalSpace.Opens.ext
  exact hphysical

/-- The two literal extension identities and physical locality, with
no placement witness required of the caller. The whole compensated
dual occurs in both the H01 identity and the zero-outside assertion. -/
theorem directPlacedCertificate_open_extensions :
    let hr := FixedChart.cell_diameter_pos (by omega) R.mesh host
    let V := SuppliedSimilarity.imageOpen 0 hr H.host.U
    let hV := placedHost_inside R host H.host 0 hr hphysical
    let Z := directPlacedCertificate R host H F e href hd hmap hphysical hC P hreact
    let φ := SuppliedSimilarity.test 0 hr H.host.U P.input
    let z := SuppliedSimilarity.compensated 0 hr H.host.U (P.dual.val : H01 H.host.U)
    (V : Set (E d)) = interior (R.mesh.T host).cell ∧
    Z.input = affineExtendTest hV φ ∧
    H01_test D Z.input = H01_inclusion hV (H01_test V φ) ∧
    (Z.dual.val : H01 D) = H01_inclusion hV z ∧
    tsupport (Z.input : E d → ℝ) ⊆ interior (R.mesh.T host).cell ∧
    SupportedDual D (H01_test D Z.input) (interior (R.mesh.T host).cell) ∧
    SupportedDual D (Z.dual.val : H01 D) (interior (R.mesh.T host).cell) := by
  let W := directPlacedCertificate_locality R host H F e href hd hmap hphysical hC P hreact
  let I := directPlacedCertificate_interior R host H F e href hd hmap hphysical hC P hreact
  exact ⟨hphysical,W.input_eq,W.input_H01,W.dual_eq,
    I.input_support,I.source_supported,I.dual_supported⟩

end Direct
end RitzPk.Completion.Geometry.SuppliedNormalized
