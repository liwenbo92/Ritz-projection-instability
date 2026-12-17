import RitzPk.CopiesV9Schedule
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions ENNReal
variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)
variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

variable (S : (G.meshResponseFrame g k hk).FixedResponse)

include hconn hconv hactual in
theorem all_inputs (hd : 2 ≤ d)
    (β : Fin G.count → ℝ) (hβ : ∀ i, β i = 1)
    (i₀ : Fin G.count)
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
        I.mesh = G.completedMesh (2*(D₀+b*J)) ∧
        I.w = profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β) := by
  let F := G.meshResponseFrame g k hk
  let L := G.frameObservation g k hk S φ
  let P := G.canonicalTreeFamily g k hk hconn S hconv hactual hd φ hφ hattain hframe β
  obtain ⟨θ,hθ,hθ1,hfloor⟩ := F.fixedFloor_exists S
  obtain ⟨c,hc,hdom⟩ := F.fixed_capDomination_exists S (G.ordinaryCapResponse g k hk hconn)
  obtain ⟨b,D₀,reaction,hready,hb,hD₀,hr,certs⟩ :=
    all_schedule F S (G.ordinaryCapResponse g k hk hconn)
      (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
      (G.capResponse_symm g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
      c θ hc hθ hθ1 hfloor hdom β hβ i₀ p L hobs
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
    φ hφgrad β (fun i => by simp [hβ i]) p.x p.y q hq _ reaction hs cert hdual (fun z => by rw [hgrad]; exact le_rfl)
  exact ⟨I,cert.nonnegative,cert.support,rfl,hgrad⟩

end PhysicalFrameGeometry
end RitzPk
