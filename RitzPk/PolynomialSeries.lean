import RitzPk.PolynomialPackets

/-!
# Ambient series on genuinely moving physical domains

We extend both members of the local pair to the common ambient open
set. The full reaction is tested on the whole physical trial space at
that stage. The fixed set contains all closed hosts, not just the
supports of the source profiles.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.SuppliedNormalized
open RitzPk.Completion.Geometry.PersistentCommonInput
open PersistentReference PersistentFixed SeedGrid Set MeasureTheory Filter
open scoped Classical ENNReal Distributions Topology

variable {n q k s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}
  {R : FixedRealization Ω} {seams : Set (E (n+1))} {G : PolynomialGeometryConstants}

namespace Packets
open Inputs
variable {Y : GeometricRun Ω A W} (P : Packets Y)

set_option maxHeartbeats 2000000 in
def series (hb : Bornology.IsBounded (B : Set (E (n+1)))) (S : Ready H (Calibration.base H) s g)
    (sep : SeparatedHosts B A.support (body Y)) (hd3 : 3 ≤ n+1) :
    DisjointPhysicalFamily B k where
  locality := B
  localityBounded := hb
  localityInside := le_rfl
  stage := fun j => .mapped (Y.domain j) (Y.mesh j)
  inner := Y.inner
  source := fun j => affineExtendTest (Y.inner j) (P.cert j).input
  dual := fun j => ⟨H01_inclusion (Y.inner j) (P.cert j).dual.val,by
    exact ⟨(P.cert j).dual.val,(P.cert j).dual.property,rfl⟩⟩
  host := body Y
  disjoint := sep.disjoint
  hostCompact := sep.compact
  hostInside := fun j => (sep.inside j).trans (Y.supportInside j)
  common := A.support
  commonCompact := A.compact
  commonInside := A.inside
  commonLocal := A.inside
  hostCommon := sep.inside
  sourceSupport := fun j => (P.here j).input_support.trans (inside Y j)
  sourceGradient := by
    intro j
    rw [affineExtendTest_H01,(P.here j).input_H01]
    have h := inclusion_supported ((P.here j).inside.trans (Y.inner j))
      (H01_test _ (P.here j).profile)
    filter_upwards [h.gradientZero] with x hx
    exact fun he => hx (fun hu => he (inside Y j hu))
  dualGradient := by
    intro j
    have h := inclusion_supported ((P.here j).inside.trans (Y.inner j)) (P.here j).localDual
    change ∀ᵐ x ∂volume, x ∉ body Y j → H01_gradient B
      (H01_inclusion (Y.inner j) (P.cert j).dual.val) x = 0
    rw [(P.here j).dual_eq]
    filter_upwards [h.gradientZero] with x hx
    exact fun he => hx (fun hu => he (inside Y j hu))
  sourceRange := by
    intro j x
    erw [affineExtendTest_apply,P.profile]
    exact (P.here j).profile_range x
  sourcePeak := by
    intro j
    obtain ⟨x,hx⟩ := (P.here j).profile_peak
    exact ⟨x,(P.profile _ _).trans hx⟩
  accumulation := sep.limitPoint
  accumulationInside := sep.limitInside
  sourceAtAccumulation := by
    intro j
    by_contra hn
    apply sep.avoids j
    exact inside Y j ((P.here j).input_support (subset_tsupport _ hn))
  locallyFiniteOff := by
    intro x hx
    obtain ⟨U,hu,hx',hf⟩ := sep.locallyFinite x hx
    refine ⟨U,hu,hx',hf.subset ?_⟩
    rintro j ⟨y,hy,h⟩
    exact ⟨y,hy,inside Y j ((P.here j).input_support (subset_tsupport _ h))⟩
  c := H.catalogue.signal
  γ := H.catalogue.growth
  reaction := H.catalogue.reaction
  CE := 2*A.structural.sourceEnergy
  c_pos := H.catalogue.signal_pos
  γ_gt_one := H.catalogue.growth_gt_one
  reaction_pos := H.catalogue.reaction_pos
  CE_nonneg := mul_nonneg (by norm_num) A.structural.sourceEnergy_nonneg
  energy := by
    intro j
    rw [affineExtendTest_H01,H01_inclusion_gradient,pow_succ (1/2 : ℝ),
      show 2*A.structural.sourceEnergy*((1/2:ℝ)^j*(1/2)) =
        A.structural.sourceEnergy*(1/2:ℝ)^j by ring]
    exact Twin.probe_energy (A := A) W S hd3 j (norm_nonneg _) (P.energy j)
  signal := by
    intro j
    change _ ≤ |H01_dirichlet B (H01_test B (affineExtendTest (Y.inner j) (P.cert j).input))
      (H01_inclusion (Y.inner j) (P.cert j).dual.val)|
    simp only [affineExtendTest_H01,H01_dirichlet,H01_inclusion_gradient]
    exact (P.cert j).signal_bound
  fullReaction := by
    intro j v
    have hv : (v : H01 B) ∈ extendedTrial (Y.domain j) B (Y.inner j) ((Y.mesh j).pkStage k).V :=
      v.property
    obtain ⟨u,hu,huv⟩ := hv
    change H01_inclusion (Y.inner j) u = (v : H01 B) at huv
    change |H01_dirichlet B (v : H01 B) (H01_inclusion (Y.inner j) (P.cert j).dual.val)| ≤ _
    rw [← huv]
    simp only [H01_dirichlet,H01_inclusion_gradient]
    unfold physicalEssentialSup
    rw [inclusion_eLpNorm]
    exact (P.cert j).allProbe ⟨u,hu⟩

end Packets
end RitzPk.Completion.Public.PolynomialHistory
