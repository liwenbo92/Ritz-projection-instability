import RitzPk.FitV8Collection
import RitzPk.FitV8Clock
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.SuppliedNormalized
open RitzPk.Completion.Geometry.PersistentCommonInput
open Set MeasureTheory
open scoped Classical ENNReal Distributions

section Ambient
variable {d k j : ℕ} {D B V : TopologicalSpace.Opens (E d)}
  {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
  {M : MappedMesh D} {K : Set (E d)} {s r : ℝ}

/-- Only the equality of the extended trial spaces needs to be
transported. The physical and original domains can be incomparable. -/
theorem signed_probe (F : StrongFamily B k hd .nonnegative C ell Λ ν) (j : ℕ)
    (hD : D ≤ B) (hF : (F.stage j).ambientSpace B (F.inner j) =
      extendedTrial D B hD (M.pkStage k).V)
    (Z : SignedStageCertificate (M.pkStage k) K s r)
    (L : PlacedLocality Z V)
    (hr : 0 < r) (hs : H01_dirichlet D (H01_test D Z.input) Z.dual.val =
      C.signal * C.growth^j * r)
    (he : 3 ≤ d → 1 ≤ j →
      ‖H01_gradient D (H01_test D Z.input)‖ ≤ C.sourceEnergy * (1/2 : ℝ)^j) :
    Nonempty (Probe F j V) := by
  let z : (F.stage j).ambientSpace B (F.inner j) :=
    ⟨H01_inclusion hD Z.dual.val,by rw [hF]; exact ⟨Z.dual.val,Z.dual.property,rfl⟩⟩
  refine ⟨{
    inside := L.inside.trans hD
    profile := L.profile
    bounds := L.profile_range
    peak := L.profile_peak
    energy := fun hd3 hj => L.profile_energy.trans_le (he hd3 hj)
    dual := z
    supported := ?_
    reaction := r
    reaction_pos := hr
    allProbe := ?_
    signal := ?_ }⟩
  · have hz : (show H01 D from Z.dual.val) = H01_inclusion L.inside L.localDual := L.dual_eq
    change SupportedDual B (H01_inclusion hD (show H01 D from Z.dual.val)) (V : Set (E d))
    rw [hz]
    exact inclusion_supported (L.inside.trans hD) L.localDual
  · intro v
    have hv : (v : H01 B) ∈ extendedTrial D B hD (M.pkStage k).V := hF.le v.property
    obtain ⟨u,hu,huv⟩ := hv
    change H01_inclusion hD u = (v : H01 B) at huv
    rw [← huv]
    change |H01_dirichlet B (H01_inclusion hD u) (H01_inclusion hD (show H01 D from Z.dual.val))| ≤ _
    simp only [H01_dirichlet,H01_inclusion_gradient]
    unfold physicalEssentialSup
    rw [inclusion_eLpNorm]
    exact Z.allProbe ⟨u,hu⟩
  · have hi : H01_test D Z.input = H01_inclusion L.inside (H01_test V L.profile) :=
      L.input_H01
    rw [hi] at hs
    change H01_dirichlet B (H01_inclusion (L.inside.trans hD) (H01_test V L.profile))
      (H01_inclusion hD (show H01 D from Z.dual.val)) = _
    simpa only [H01_dirichlet,H01_inclusion_gradient] using! hs

end Ambient

namespace Anchor
open PersistentFrozen PersistentReference Inputs

variable {n : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω}
open scoped NNReal

structure Row (I : Grid.InitialReservoir R) (q k : ℕ) (hd : 2 ≤ n+1)
    (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
    (H : PersistentHistoryConstants (n+1) k) (ell Λ ν : ℝ) (r : ℕ) (b : ℝ) (K : ℝ≥0) where
  family : StrongFamily B k hd .nonnegative C ell Λ ν
  data : FitV8.Reading R q K G family
  exterior : ∀ j, EqOn (data.motion.globalHomeomorphism j) id (Metric.ball 0 b)ᶜ
  level : ℕ → ℕ
  high : ∀ j, 0 < level j
  address_eq : ∃ t : ℕ, ∀ j, level j = siblingLevel (retainedRow (fun _ => 0) r t) j
  V : ℕ → TopologicalSpace.Opens (E (n+1))
  contained : ∀ j, (V j : Set (E (n+1))) ⊆ (anchorOpen I (level j) (high j) : Set _)
  probe : ∀ j, Probe family j (V j)
  minimum : ∀ j, H.minimumPrefactor * retainedHistoryFloor (dyadic ∘ level)
    (dyadic ∘ level) H.rho j ≤ (family.stage j).minimum

def Row.read {I : Grid.InitialReservoir R} {q k : ℕ} {hd : 2 ≤ n+1}
    {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
    {H : PersistentHistoryConstants (n+1) k} {ell Λ ν : ℝ} {r : ℕ} {b : ℝ} {K : ℝ≥0}
    (Y : Row I q k hd C G H ell Λ ν r b K) : Reading I hd r where
  B := B
  includes := Y.data.motion.ambientContains
  k := k
  C := C
  ell := ell
  Λ := Λ
  ν := ν
  family := Y.family
  level := Y.level
  high := Y.high
  address_eq := Y.address_eq
  V := Y.V
  contained := Y.contained
  probe := Y.probe

end Anchor
end RitzPk.Completion.Public.PolynomialHistory.Twin
