import RitzPk.Completion.Geometry.PersistentFixedCertificate
import RitzPk.Completion.Geometry.SupportedPositiveLift
import RitzPk.Inputs.FixedInput

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentCommonInput
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical Topology ENNReal Distributions

variable {d : ℕ} {U V Ω : TopologicalSpace.Opens (E d)}

/-- The ambient element is explicitly an inclusion from the actual open
host. Its ambient value and gradient retain the local zero-outside facts. -/
theorem inclusion_supported (hU : U≤Ω) (z : H01 U) :
    SupportedDual Ω (H01_inclusion hU z) (U:Set (E d)) := by
  obtain ⟨hv,hg⟩ := H01_zero_outside U z.property
  exact ⟨hv,hg⟩

theorem extendedTest_supported (hU : U≤Ω) (φ : TestFunction U ℝ ⊤) :
    SupportedDual Ω (H01_test Ω (affineExtendTest hU φ)) (U:Set (E d)) := by
  rw [affineExtendTest_H01]
  exact inclusion_supported hU (H01_test U φ)

/-- The actual smooth input has compact support strictly inside its open
host even when the named signed certificate only advertised a closed cell. -/
theorem extendedTest_support (hU : U≤Ω) (φ : TestFunction U ℝ ⊤) :
    tsupport (affineExtendTest hU φ:E d→ℝ)⊆(U:Set (E d)) :=
  φ.tsupport_subset

theorem similarityPlace_supported {D : TopologicalSpace.Opens (E d)}
    (c : E d) {r : ℝ} (hr : 0<r)
    (hU : SuppliedSimilarity.imageOpen c hr D≤Ω) (z : H01 D) :
    SupportedDual Ω (SuppliedSimilarity.place c hr hU z)
      (SuppliedSimilarity.imageOpen c hr D:Set (E d)) :=
  inclusion_supported hU (SuppliedSimilarity.compensated c hr D z)

/-- Only the actual open hosts are disjoint. Boundary contacts between
their closures need not be removed or assigned a positive separation. -/
theorem open_hosts_cross_zero (hU : U≤Ω) (hV : V≤Ω)
    (hdisjoint : Disjoint (U:Set (E d)) (V:Set (E d)))
    (u : H01 U) (z : H01 V) :
    H01_dirichlet Ω (H01_inclusion hU u) (H01_inclusion hV z)=0 :=
  dirichlet_cross_zero Ω _ _ (U:Set (E d)) (V:Set (E d)) hdisjoint
    (inclusion_supported hU u).gradientZero
    (inclusion_supported hV z).gradientZero

theorem open_hosts_test_dual_zero (hU : U≤Ω) (hV : V≤Ω)
    (hdisjoint : Disjoint (U:Set (E d)) (V:Set (E d)))
    (φ : TestFunction U ℝ ⊤) (z : H01 V) :
    H01_dirichlet Ω (H01_test Ω (affineExtendTest hU φ))
      (H01_inclusion hV z)=0 := by
  rw [affineExtendTest_H01]
  exact open_hosts_cross_zero hU hV hdisjoint (H01_test U φ) z

/-- An already summable frozen source list has an exact pairing with
one chosen local dual. No trial space for an inactive source is needed,
and the chosen dual may be installed in any later exterior mesh. -/
theorem open_hosts_series_pairing
    (host : ℕ→TopologicalSpace.Opens (E d)) (inside : ∀i,host i≤Ω)
    (hdisjoint : Pairwise (fun i j=>Disjoint (host i:Set (E d)) (host j:Set (E d))))
    (source : ∀i,H01 (host i)) (a : ℕ→ℝ)
    (hs : Summable (fun i=>a i • H01_inclusion (inside i) (source i)))
    (j : ℕ) (z : H01 (host j)) :
    H01_dirichlet Ω
      (fixedSeries Ω (fun i=>H01_inclusion (inside i) (source i)) a)
      (H01_inclusion (inside j) z)=
      a j*H01_dirichlet Ω (H01_inclusion (inside j) (source j))
        (H01_inclusion (inside j) z) := by
  rw [←dirichletFunctional_apply]
  unfold fixedSeries
  rw [ContinuousLinearMap.map_tsum _ hs]
  simp only [map_smul,smul_eq_mul,dirichletFunctional_apply]
  apply tsum_eq_single j
  intro i hij
  rw [open_hosts_cross_zero (inside i) (inside j) (hdisjoint hij),mul_zero]

end RitzPk.Completion.Geometry.PersistentCommonInput
