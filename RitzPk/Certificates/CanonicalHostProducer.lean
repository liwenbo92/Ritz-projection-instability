import RitzPk.Certificates.CanonicalTreeProducer
import RitzPk.Certificates.CanonicalSelectedSchedule
import RitzPk.Geometry.HostCompletion

/-! # The canonical affine input to the unchanged-host theorem

The same selected ordinary-cap dual is retained through signed downward
calibration, its own gradient bound, and every free-probe reaction bound.
The literal completed mesh supplies fixed boundary, shape and minimum
diameter. The smooth source supplies the true essential gradient bound.
The schedule keeps its actual depth 2*(D0+b*J) throughout.

This constructs CanonicalHostInput after an observed physical expanding
pair. It does not construct HostCompletion on a nonlinear chart, and it
does not turn the still-open physical seed/detector into hypotheses of a
claimed unconditional endpoint. Source candidates awaiting compilation.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions ENNReal

variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {degree : ι → ℕ} {cells : ι → Set (E d)}

def freePolynomialH01Pair (Q : TopologicalSpace.Opens (E d))
    (p : matchedLocalPk degree cells) (z : H01 Q) : ℝ :=
  ∑ i, ∫ x in cells i, inner ℝ (gradient (p.val i).val x) (H01_gradient Q z x)

/-- Scalar linearity is justified for the L2 representative almost
everywhere, rather than assuming pointwise evaluation of Lp scalar maps. -/
theorem freePolynomialH01Pair_smul (Q : TopologicalSpace.Opens (E d))
    (p : matchedLocalPk degree cells) (a : ℝ) (z : H01 Q) :
    freePolynomialH01Pair Q p (a • z) = a*freePolynomialH01Pair Q p z := by
  unfold freePolynomialH01Pair
  rw [map_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ∫ x in cells i, a*inner ℝ (gradient (p.val i).val x) (H01_gradient Q z x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul a (H01_gradient Q z))] with x hx
      rw [hx,Pi.smul_apply,real_inner_smul_right]
    _ = _ := integral_const_mul _ _

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)
variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

def canonicalPairOwnRadius (x y : G.Trace g k) : ℝ :=
  Real.sqrt (G.canonicalDualEnergyUpper g k hk x 0+G.canonicalDualEnergyUpper g k hk y 0)+1

def canonicalPairFreeRadius (x y : G.Trace g k) : ℝ :=
  G.canonicalFreeReactionPairConstant g k hk x y+1

theorem canonicalPairOwnRadius_pos (x y : G.Trace g k) :
    0 < G.canonicalPairOwnRadius g k hk x y := by
  unfold canonicalPairOwnRadius
  positivity

theorem canonicalPairFreeRadius_pos (x y : G.Trace g k) :
    0 < G.canonicalPairFreeRadius g k hk x y := by
  unfold canonicalPairFreeRadius
  linarith [G.canonicalFreeReactionPairConstant_nonneg g k hk x y]

/-- A concrete selected certificate is converted to the exact signed
canonical host input. All side estimates concern that same actual dual.
The source remains nonnegative because only its dual is rescaled. -/
def canonicalHostInputOfSelected (hd : 2 ≤ d)
    (D J : ℕ) (hD : 0 < D) (hJD : J ≤ D)
    (τ cm κ Cw : ℝ) (hτ : 0 < τ) (hτone : τ ≤ 1) (hCw : 0 ≤ Cw)
    (hratio : ∀ i, τ ≤ (G.child i).ratio)
    (hshape : (G.completedMesh D).ShapeBound κ)
    (hmin : cm*τ^D ≤ (G.completedMesh D).minDiameter)
    (φ : TestFunction G.parent ℝ ⊤)
    (hφgrad : ∀ z, ‖gradient (φ : E d → ℝ) z‖ ≤ Cw)
    (β : Fin G.count → ℝ) (hβ : ∀ i, |β i| ≤ 1)
    (x y q : G.Trace g k) (hq : q = x ∨ q = y)
    (s reaction : ℝ) (hs : 0 < s)
    (P : PositiveStageCertificate (G.completedTrialStage k D)
      (closure (G.parent : Set (E d))) s reaction)
    (hdual : P.dual = G.ordinaryDualLinear g k hk hconn hconv hactual D q)
    (hgrad : ∀ z, ‖gradient (P.input : E d → ℝ) z‖ ≤
      ‖gradient (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β) : E d → ℝ) z‖) :
    CanonicalHostInput G.outer k (τ^D) s s cm
      (G.canonicalPairOwnRadius g k hk x y) Cw (G.canonicalPairFreeRadius g k hk x y) κ where
  mesh := G.completedMesh D
  boundaryTemplate := G.completedMesh 0
  boundaryFixed := G.completedMesh_boundary_eq D 0
  bounded := G.outerBounded
  shape := hshape
  hPos := pow_pos hτ D
  hLeOne := pow_le_one₀ hτ.le hτone
  minBound := hmin
  w := P.input
  z := P.calibrationFactor • P.dual
  unit := P.unit
  actualSignal := P.calibrated_signal hs
  signalLower := le_rfl
  signalPos := hs
  dualEnergy := by
    apply (P.calibrated_gradient_norm_le hs).trans
    rw [hdual]
    change ‖H01_gradient G.outer
      (G.ordinaryH01Linear g k hk hconn hconv hactual D q)‖ ≤ _
    rw [G.ordinaryH01Linear_apply]
    exact (G.canonicalDualH01_pair_gradient_bound hconv hactual g k hk hconn hd
      x y D hD q hq).trans (le_add_of_nonneg_right zero_le_one)
  gradientFinite := by
    apply (test_gradient_essential_bound G.outer P.input (Cw/τ^D)
      (div_nonneg hCw (pow_nonneg hτ.le D)) ?_).1
    intro z
    exact ((hgrad z).trans
      (G.copiedProfile_gradient_bound φ τ Cw hτ hCw hratio hφgrad β hβ J z)).trans
      (gradient_budget_at_deeper_depth τ Cw hτ hτone hCw J D hJD)
  sourceGradient := by
    apply (test_gradient_essential_bound G.outer P.input (Cw/τ^D)
      (div_nonneg hCw (pow_nonneg hτ.le D)) ?_).2
    intro z
    exact ((hgrad z).trans
      (G.copiedProfile_gradient_bound φ τ Cw hτ hCw hratio hφgrad β hβ J z)).trans
      (gradient_budget_at_deeper_depth τ Cw hτ hτone hCw J D hJD)
  fullReaction := by
    intro p M hM hp
    change |freePolynomialH01Pair G.outer p
      (P.calibrationFactor • (show H01 G.outer from P.dual.val))| ≤ _
    rw [freePolynomialH01Pair_smul G.outer p P.calibrationFactor P.dual.val,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _)
      (P.calibrationFactor_abs_le_one hs)).trans
    rw [hdual]
    change |freePolynomialH01Pair G.outer p
      (G.ordinaryH01Linear g k hk hconn hconv hactual D q)| ≤ _
    rw [G.ordinaryH01Linear_apply]
    change |∑ i, ∫ z in G.completedCells D i,
      inner ℝ (gradient (p.val i).val z)
        (H01_gradient G.outer (G.canonicalDualH01 hconv hactual g k hk hconn D q 0) z)| ≤ _
    rw [G.canonicalDualH01_freeFieldPairing g k hk hconn hconv hactual]
    exact (G.canonicalDualField_freeReaction_pair g k hk hconn hd D hD x y q hq p M hM hp).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM)

variable (S : (G.meshResponseFrame g k hk).FixedResponse)

include hconn hconv hactual in
/-- The complete canonical affine side of H (10.1), uniformly in J.
The nonlinear unchanged-chart completion is deliberately a separate gate.
The output records positive source/support information in addition to the
signed input record, and preserves the literal depth 2*(D0+b*J). -/
theorem canonicalHostInputs_of_observed_pair (hd : 2 ≤ d)
    (β : Fin G.count → ℝ) (hβ : ∀ i, |β i| ≤ 1)
    (i₀ : Fin G.count) (hβ₀ : |β i₀| = 1)
    (p : ExpandingPair (childSum ((G.meshResponseFrame g k hk).transfer S)
      (fun i => (G.meshResponseFrame g k hk).weight i*β i)))
    (φ : TestFunction G.parent ℝ ⊤)
    (hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1) (hattain : ∃ z, φ z = 1)
    (hframe : tsupport (φ : E d → ℝ) ⊆ (G.frame : Set (E d)))
    (hobs : 0 < (G.frameObservation g k hk S φ p.x)^2+
      (G.frameObservation g k hk S φ p.y)^2) :
    ∃ (b D₀ : ℕ) (τ cm κ Cw : ℝ),
      1 ≤ b ∧ 1 ≤ D₀ ∧ 0 < τ ∧ τ < 1 ∧ 0 < cm ∧ 0 < κ ∧ 0 < Cw ∧
      ∀ J : ℕ, ∃ I : CanonicalHostInput G.outer k (τ^(2*(D₀+b*J)))
          (Real.sqrt ((G.frameObservation g k hk S φ p.x)^2+
            (G.frameObservation g k hk S φ p.y)^2)*p.gain^J/12)
          (Real.sqrt ((G.frameObservation g k hk S φ p.x)^2+
            (G.frameObservation g k hk S φ p.y)^2)*p.gain^J/12)
          cm (G.canonicalPairOwnRadius g k hk p.x p.y) Cw
          (G.canonicalPairFreeRadius g k hk p.x p.y) κ,
        (∀ z, 0 ≤ I.w z) ∧ tsupport (I.w : E d → ℝ) ⊆ closure (G.parent : Set (E d)) ∧
        I.mesh = G.completedMesh (2*(D₀+b*J)) := by
  let F := G.meshResponseFrame g k hk
  let L := G.frameObservation g k hk S φ
  let P := G.canonicalTreeFamily g k hk hconn S hconv hactual hd φ hφ hattain hframe β
  obtain ⟨θ,hθ,hθ1,hfloor⟩ := F.fixedFloor_exists S
  obtain ⟨c,hc,hdom⟩ := F.fixed_capDomination_exists S (G.ordinaryCapResponse g k hk hconn)
  obtain ⟨b,D₀,reaction,hready,hb,hD₀,hr,certs⟩ :=
    canonicalTreeFamily_positive_selected F S (G.ordinaryCapResponse g k hk hconn)
      (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
      (G.capResponse_symm g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
      c θ hc hθ hθ1 hfloor hdom β hβ i₀ hβ₀ p L hobs
      (closure (G.parent : Set (E d))) (G.rootEvaluationRadius g k hk)
      (G.collarUniformRadius g k hk) (G.copiedNormBase β)
      ‖H01_gradient G.parent (H01_test G.parent φ)‖
      (G.rootEvaluationRadius_nonneg g k hk) (G.collarUniformRadius_nonneg g k hk)
      (Real.sqrt_nonneg _) (norm_nonneg _) P
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num : 0 < 2) hd
  obtain ⟨κ,hκ,hf,hcmesh,hl⟩ := G.fixedMesh_shape_exists hdpos
  obtain ⟨cm,hcm,hdf,hdc,hdl⟩ := G.fixedCell_diameter_lower_exists hdpos
  obtain ⟨τ,j₀,hτ,hτone,hj₀,hratio⟩ := G.child_ratio_minimum
  obtain ⟨Cw,hCw,hφgrad⟩ := smooth_test_gradient_bounded G.parent φ
  refine ⟨b,D₀,τ,cm,κ,Cw,hb,hD₀,hτ,hτone,hcm,hκ,hCw,?_⟩
  intro J
  obtain ⟨q,hq,cert,hdual,hgrad⟩ := certs J
  have hs : 0 < Real.sqrt ((L p.x)^2+(L p.y)^2)*p.gain^J/12 :=
    div_pos (mul_pos (Real.sqrt_pos.2 hobs)
      (pow_pos (lt_trans zero_lt_one p.gain_gt_one) J)) (by norm_num)
  let I := G.canonicalHostInputOfSelected g k hk hconn hconv hactual hd
    (2*(D₀+b*J)) J (Nat.zero_lt_of_lt (hready J)) (hready J).le
    τ cm κ Cw hτ hτone.le hCw.le hratio
    (G.completedMesh_shape hdpos κ hf hcmesh hl _)
    (G.completedMesh_minDiameter_lower cm τ hcm.le hτ.le hτone.le hratio hdf hdc hdl _)
    φ hφgrad β hβ p.x p.y q hq _ reaction hs cert hdual hgrad
  exact ⟨I,cert.nonnegative,cert.support,rfl⟩

end PhysicalFrameGeometry
end RitzPk
