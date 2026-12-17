import RitzPk.Certificates.CanonicalHostProducer
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Preserve the source generation in the canonical host construction

The selected source lives at generation J. Its dual uses the deeper
ordinary cap schedule. The pointwise gradient comparison with the signed
profile survives the positive selection, and the calibration rescales
only the dual. Keep both the global Lipschitz estimate and the Dirichlet
norm at the original generation, alongside the original host input.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions ENNReal

variable {d : ℕ}

/-- Compactly supported smooth tests are global functions. The segment
estimate is in the ambient vector space, including points outside Q. -/
theorem test_lip_of_generation_bound {Q : TopologicalSpace.Opens (E d)}
    (u : TestFunction Q ℝ ⊤) (C τ : ℝ) (J : ℕ)
    (h : ∀ z, ‖gradient (u : E d → ℝ) z‖ ≤ C / τ^J)
    (x y : E d) : |u x - u y| ≤ C * (τ⁻¹)^J * dist x y := by
  have hd : Differentiable ℝ (u : E d → ℝ) := u.contDiff.differentiable (by simp)
  have hb (z : E d) : ‖fderiv ℝ (u : E d → ℝ) z‖ ≤ C / τ^J := by
    simpa only [gradient,LinearIsometryEquiv.norm_map] using h z
  rw [inv_pow,← div_eq_mul_inv,dist_eq_norm,← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set (E d))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => hb z) (Set.mem_univ y) (Set.mem_univ x)

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)
variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

variable (S : (G.meshResponseFrame g k hk).FixedResponse)

include hconn hconv hactual in
/-- Retain the exact minimum child ratio and the physical source
estimates on the very same sequence of positive certificates. -/
theorem canonicalHostInputs_of_observed_pair_with_rate (hd : 2 ≤ d)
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
      (∃ i, τ = (G.child i).ratio) ∧ (∀ i, τ ≤ (G.child i).ratio) ∧
      ∀ J : ℕ, ∃ I : CanonicalHostInput G.outer k (τ^(2*(D₀+b*J)))
          (Real.sqrt ((G.frameObservation g k hk S φ p.x)^2+
            (G.frameObservation g k hk S φ p.y)^2)*p.gain^J/12)
          (Real.sqrt ((G.frameObservation g k hk S φ p.x)^2+
            (G.frameObservation g k hk S φ p.y)^2)*p.gain^J/12)
          cm (G.canonicalPairOwnRadius g k hk p.x p.y) Cw
          (G.canonicalPairFreeRadius g k hk p.x p.y) κ,
        (∀ z, 0 ≤ I.w z) ∧ tsupport (I.w : E d → ℝ) ⊆ closure (G.parent : Set (E d)) ∧
        I.mesh = G.completedMesh (2*(D₀+b*J)) ∧
        (∀ z, ‖gradient (I.w : E d → ℝ) z‖ ≤ Cw / τ^J) ∧
        ‖H01_gradient G.outer (H01_test G.outer I.w)‖ ≤
          ‖H01_gradient G.parent (H01_test G.parent φ)‖ * (G.copiedNormBase β)^J := by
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
  refine ⟨b,D₀,τ,cm,κ,Cw,hb,hD₀,hτ,hτone,hcm,hκ,hCw,⟨j₀,hj₀.symm⟩,hratio,?_⟩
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
  have hg (z : E d) : ‖gradient (I.w : E d → ℝ) z‖ ≤
      ‖gradient (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β) : E d → ℝ) z‖ :=
    hgrad z
  refine ⟨I,cert.nonnegative,cert.support,rfl,?_,?_⟩
  · exact fun z => (hg z).trans (G.copiedProfile_gradient_bound φ τ Cw hτ hCw.le hratio
      hφgrad β hβ J z)
  · exact (test_gradient_energy_le G.outer I.w
      (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β)) hg).trans_eq
        (G.copiedProfile_norm hd φ β J)

end PhysicalFrameGeometry
end RitzPk
