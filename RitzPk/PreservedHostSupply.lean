import RitzPk.PreservedHostStrict

/-!
# A single fixed ball and an actual host at each admissible level

Choose the old simplex before the source depth. Carry its identity and
the placed support through the same choice of positive certificates.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar Set Metric MeasureTheory
open scoped Classical Distributions ENNReal

variable {n k : ℕ}
def Confined {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {G : AdmissibleRitzBackground Ω}
    {hΩ : Bornology.IsBounded (Ω : Set (E d))} (P : PreservingBackgroundSupply G hΩ k)
    (x : E d) (R : ℝ) : Prop :=
  0 < R ∧ P.data.K = closedBall x R ∧
    ∀ m (hm : P.data.start ≤ m), ∃ host : simplicialTopCells (backgroundMesh G m).complex,
      simplicialTopCellHull (backgroundMesh G m).complex host ⊆ ball x R ∧
      ∀ J, let Y := P.data.supply.complete m hm J
           SingleHost (backgroundMesh G m) Y.mesh host ∧
           tsupport (Y.certificate.input : E d → ℝ) ⊆
             interior (simplicialTopCellHull (backgroundMesh G m).complex host)

namespace EnclosedSeed
variable (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)

theorem single_host_completions (hd : 2 ≤ n+1)
    (Ω : TopologicalSpace.Opens (E (n+1))) (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) :
    ∃ (x : E (n+1)) (R : ℝ) (K : Set (E (n+1))) (start : ℕ) (η a b κ C : ℝ),
      0 < R ∧ K = closedBall x R ∧ IsCompact K ∧ K ⊆ (Ω : Set (E (n+1))) ∧
      0 < η ∧ 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ 0 < κ ∧
      ∀ m, start ≤ m →
        (backgroundDomain G m : Set (E (n+1))).Nonempty ∧
        ∃ host : simplicialTopCells (backgroundMesh G m).complex,
        simplicialTopCellHull (backgroundMesh G m).complex host ⊆ ball x R ∧
        ∀ J, ∃ P : AffineCompletion (backgroundDomain G m)
          (backgroundDomain_bounded G hΩ m) k K (I.signal*I.growth^J) I.reaction κ,
          P.mesh.minDiameter ≤ P.mesh.maxDiameter ∧
          a*dyadic m*I.ratio^(2*(I.intercept+I.slope*J)) ≤ P.mesh.minDiameter ∧
          P.mesh.maxDiameter ≤ b*dyadic m ∧
          ‖H01_gradient (backgroundDomain G m)
            (H01_test (backgroundDomain G m) P.certificate.input)‖^2 ≤
              (dyadic m*η)^((n+1)-2) * (C/I.ratio^(2*(I.intercept+I.slope*J)))^2 ∧
          topCellBoundaryContactFaces (n+1) (backgroundDomain G m : Set (E (n+1)))
            P.mesh.complex =
          topCellBoundaryContactFaces (n+1) (backgroundDomain G m : Set (E (n+1)))
            (backgroundMesh G m).complex ∧
          SingleHost (backgroundMesh G m) P.mesh host ∧
          tsupport (P.certificate.input : E (n+1) → ℝ) ⊆
            interior (simplicialTopCellHull (backgroundMesh G m).complex host) := by
  obtain ⟨center, x, R, start, η, hη, a, b, κ, hcenter,
    hR, hK, hKΩ, ha, ha1, hb, hκ, hfamily⟩ :=
    S.canonicalCore_single_host hk I Ω G hΩ hne
  let K₀ := closure (S.geometry.outer : Set (E (n+1)))
  have hK₀ : IsCompact K₀ := (I.input 0).bounded.isCompact_closure
  let C := I.sourceGradient * ‖compactIndicatorL2 K₀ hK₀‖
  refine ⟨x,R,closedBall x R, start, η, a, b, κ, C,
    hR,rfl,hK,hKΩ, hη, ha, ha1, hb, hκ, ?_⟩
  intro m hm
  obtain ⟨hKD, host, hhost, hmesh⟩ := hfamily m hm
  refine ⟨⟨x, hKD (mem_closedBall_self hR.le)⟩, host,hhost,?_⟩
  intro J
  obtain ⟨N, hretain, hbody, hsingle, hshape, hminmax, hmin, hmax, hcontact⟩ := hmesh J
  let c := simplexHostCenter (physicalTopCellBasis (backgroundMesh G m).complex host)
  let r := dyadic m * η
  have hr : 0 < r := mul_pos (dyadic_pos m) hη
  let t := c-r • center
  have hretain' : (affinePlacedMesh (I.input J).mesh t hr).complex ≤ N.complex := by
    change physicalPlacedStageComplex
      (physicalPlacedStageComplex (I.input J).mesh.complex (-center) 1 (by norm_num))
      c r hr ≤ N.complex at hretain
    rw [affinePlacement_after_center] at hretain
    exact hretain
  have hbody' : physicalSectionScale t r '' K₀ ⊆
      interior (simplicialTopCellHull (backgroundMesh G m).complex host) := by
    change physicalSectionScale c r '' (physicalSectionScale (-center) 1 '' K₀) ⊆
      interior (simplicialTopCellHull (backgroundMesh G m).complex host) at hbody
    rw [affineSectionScale_after_center] at hbody
    exact hbody
  have hD : affinePlacedOpen t hr S.geometry.outer ≤ backgroundDomain G m := by
    intro y hy
    change y ∈ physicalSectionScale t r '' (S.geometry.outer : Set (E (n+1))) at hy
    exact hKD (ball_subset_closedBall (hhost (interior_subset (hbody' (Set.image_mono subset_closure hy)))))
  have hsupp₀ : tsupport ((I.input J).w : E (n+1) → ℝ) ⊆ K₀ :=
    (I.input J).w.tsupport_subset.trans subset_closure
  have hsupp : physicalSectionScale t r '' tsupport ((I.input J).w : E (n+1) → ℝ) ⊆
      closedBall x R := (Set.image_mono hsupp₀).trans
      (hbody'.trans (interior_subset.trans (hhost.trans ball_subset_closedBall)))
  letI : Fintype (simplicialTopCells (I.input J).mesh.complex) :=
    (simplicialTopCells_finite _ (I.input J).mesh.finite_faces).fintype
  let cover : ConvexCellCover S.geometry.outer
      (simplicialTopCellHull (I.input J).mesh.complex) :=
    affineMeshConvexCover (I.input J).mesh S.outerConvex S.outerActual ⟨center, hcenter⟩
  let P : AffineCompletion (backgroundDomain G m) (backgroundDomain_bounded G hΩ m)
      k (closedBall x R) (I.signal*I.growth^J) I.reaction κ := {
    mesh := N
    certificate := affineCanonical_placedGlobalCertificate hd (backgroundDomain_bounded G hΩ m)
      (I.input J) cover t hr N hD hretain' (closedBall x R) hsupp (I.positive J)
    shape := hshape
    K_interior := hKD }
  refine ⟨P, hminmax, hmin, hmax, ?_, hcontact,hsingle,?_⟩
  · have hE := affineCanonical_placedGlobalCertificate_energy hd (backgroundDomain_bounded G hΩ m)
      (I.input J) cover t hr N hD hretain' (closedBall x R) hsupp (I.positive J) K₀ hK₀ hsupp₀
    simpa only [C, div_mul_eq_mul_div] using hE
  · exact (similarityTransport_tsupport_subset (LinearIsometryEquiv.refl ℝ (E (n+1)))
      t hr.ne' (I.input J).w.hasCompactSupport).trans ((Set.image_mono hsupp₀).trans hbody')

include I in
/-- Assemble every field of the original preserving-background supply
from those actual completions. Choice selects the same certificate for
the signal, energy, minimum and boundary-contact conclusions. -/
theorem single_host_supply (hd : 2 ≤ n+1)
    (Ω : TopologicalSpace.Opens (E (n+1))) (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) :
    ∃ (P : PreservingBackgroundSupply G hΩ k) (x : E (n+1)) (R : ℝ), Confined P x R := by
  obtain ⟨x,R,K, start, η, a, b, κ, C, hR,hKR,hK, hKΩ, hη, ha, ha1, hb, hκ, hcomplete⟩ :=
    S.single_host_completions hk I hd Ω G hΩ hne
  let complete : ∀ m, start ≤ m → ∀ J,
      AffineCompletion (backgroundDomain G m) (backgroundDomain_bounded G hΩ m)
        k K (I.signal*I.growth^J) I.reaction κ :=
    fun m hm J => ((hcomplete m hm).2.choose_spec.2 J).choose
  let data : AffineSupplyData Ω (backgroundDomain G) (backgroundDomain_bounded G hΩ) k := {
    contained := backgroundDomain_inside G
    K := K, compact := hK, inAmbient := hKΩ
    start := start
    a := AffineInsertionScale.minConstant a I.ratio I.intercept
    b := b
    rho := AffineInsertionScale.ratio I.ratio I.slope
    B := AffineInsertionScale.energyBase I.ratio I.slope
    c := I.signal, gamma := I.growth, reaction := I.reaction, shape := κ
    energy := AffineInsertionScale.energyConstant η C I.ratio I.intercept (n+1)
    a_pos := AffineInsertionScale.minConstant_pos I.intercept ha I.ratio_pos
    a_le_one := AffineInsertionScale.minConstant_le_one I.intercept ha.le ha1
      I.ratio_pos.le I.ratio_lt_one.le
    b_pos := hb
    rho_pos := AffineInsertionScale.ratio_pos I.slope I.ratio_pos
    rho_lt_one := AffineInsertionScale.ratio_lt_one I.ratio_pos I.ratio_lt_one I.slope_pos
    B_nonneg := AffineInsertionScale.energyBase_nonneg I.slope I.ratio_pos.le
    c_pos := I.signal_pos, gamma_gt_one := I.growth_gt_one
    reaction_pos := I.reaction_pos, shape_pos := hκ
    energy_nonneg := AffineInsertionScale.energyConstant_nonneg C I.ratio
      I.intercept (n+1) hη.le
    supply := {
      complete := complete
      minmax := by
        intro m hm J
        have hp := ((hcomplete m hm).2.choose_spec.2 J).choose_spec
        refine ⟨hp.1, ?_, hp.2.2.1⟩
        rw [AffineInsertionScale.min_identity]
        exact hp.2.1
      energy := by
        intro hd3 m hm J
        have hp := ((hcomplete m hm).2.choose_spec.2 J).choose_spec
        exact hp.2.2.2.1.trans
          (AffineInsertionScale.energy_bound C I.intercept I.slope (n+1) m J
            hη.le I.ratio_pos.le hd3) } }
  refine ⟨{ data := data, nonempty := ?_, contact := ?_ },x,R,hR,hKR,?_⟩
  · intro m hm
    exact (hcomplete m hm).1
  · intro m hm J
    exact ((hcomplete m hm).2.choose_spec.2 J).choose_spec.2.2.2.2.1
  · intro m hm
    exact ⟨(hcomplete m hm).2.choose,(hcomplete m hm).2.choose_spec.1,
      fun J => ((hcomplete m hm).2.choose_spec.2 J).choose_spec.2.2.2.2.2⟩

end EnclosedSeed
end RitzPk.Completion
