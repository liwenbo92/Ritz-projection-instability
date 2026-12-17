import RitzPk.CapV9Fields
import RitzPk.CanonicalRate
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions ENNReal

theorem unit_test_v09 {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : RealAction X) (x y : X) (hs : actionPSD S) :
    ∃ t : ℝ, 0 < t ∧ ∀ q, q = x ∨ q = y → S (t • q) (t • q) ≤ 1 := by
  let a := 1 + S x x + S y y
  have hx := hs x
  have hy := hs y
  have ha : 1 ≤ a := by unfold a; linarith
  have hp : 0 < a := by linarith
  refine ⟨a⁻¹,inv_pos.mpr hp,fun q h => ?_⟩
  have hq : S q q ≤ a := by rcases h with rfl | rfl <;> unfold a <;> linarith
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [← mul_assoc,← mul_inv,inv_mul_le_iff₀ (by positivity),mul_one]
  exact hq.trans (le_mul_of_one_le_right hp.le ha)

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)
variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

variable (S : (G.meshResponseFrame g k hk).FixedResponse)

include hconn hconv hactual in
theorem physical_criterion_v09 (hd : 2 ≤ d)
    (β : Fin G.count → ℝ) (hβ : ∀ i, |β i| ≤ 1)
    (i₀ : Fin G.count) (hβ₀ : |β i₀| = 1)
    (p : ExpandingPair (childSum ((G.meshResponseFrame g k hk).transfer S)
      (fun i => (G.meshResponseFrame g k hk).weight i*β i)))
    (φ : TestFunction G.parent ℝ ⊤)
    (hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1) (hattain : ∃ z, φ z = 1)
    (hframe : tsupport (φ : E d → ℝ) ⊆ (G.frame : Set (E d)))
    (hobs : 0 < (G.frameObservation g k hk S φ p.x)^2+
      (G.frameObservation g k hk S φ p.y)^2) :
    ∃ (b D₀ : ℕ) (c₀ C₀ a₀ ρ κ : ℝ),
      1 ≤ b ∧ 1 ≤ D₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧ 0 < a₀ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧
      ∀ J : ℕ, let D := 2*(D₀+b*J);
        (G.completedMesh D).ShapeBound κ ∧ a₀*ρ^J ≤ (G.completedMesh D).minDiameter ∧
        ∃ (w : TestFunction G.outer ℝ ⊤) (z : G.Trace g k),
          (∀ y, 0 ≤ w y) ∧ eLpNorm (w : E d → ℝ) ∞ (volume.restrict (G.outer : Set (E d))) = 1 ∧
          ‖H01_gradient G.outer (H01_test G.outer w)‖ ≤ C₀ * (G.copiedNormBase β)^J ∧
          S.S z z ≤ 1 ∧ c₀*p.gain^J ≤ |H01_dirichlet G.outer (H01_test G.outer w)
            (G.ordinaryH01Linear g k hk hconn hconv hactual D z)| := by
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

  obtain ⟨κ,cm,τ,hκ,hcm,hτ,hτ1,hshape,hmin,_⟩ := G.completedMesh_uniform_metrics hdpos
  obtain ⟨t,ht,hunit⟩ := unit_test_v09 S.S p.x p.y S.psd
  let E₀ := ‖H01_gradient G.parent (H01_test G.parent φ)‖
  have hE : 0 ≤ E₀ := norm_nonneg _
  let r := Real.sqrt ((L p.x)^2+(L p.y)^2)
  have hr0 : 0 < r := Real.sqrt_pos.mpr hobs
  refine ⟨b,D₀,t*r/12,E₀+1,cm*τ^(2*D₀),τ^(2*b),κ,hb,hD₀,by positivity,
    by positivity,by positivity,by positivity,pow_lt_one₀ hτ.le hτ1 (by omega),hκ,?_⟩
  intro J D
  obtain ⟨q,hq,cert,hdual,hgrad⟩ := certs J
  refine ⟨hshape _,?_,cert.input,t • q,cert.nonnegative,cert.unit,?_,hunit q hq,?_⟩
  · rw [mul_assoc,← pow_mul,← pow_add,show 2*D₀ + 2*b*J = D by unfold D; ring]
    exact (hmin D).1
  · have e := test_gradient_energy_le G.outer cert.input
      (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β)) hgrad
    rw [G.copiedProfile_norm hd φ β J] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg (Real.sqrt_nonneg _) _))
  · have sig : r*p.gain^J/12 ≤ |H01_dirichlet G.outer (H01_test G.outer cert.input)
        (G.ordinaryH01Linear g k hk hconn hconv hactual D q)| := by
      have hh := cert.signal_bound
      rw [hdual] at hh
      exact hh
    rw [map_smul,H01_dirichlet,map_smul,real_inner_smul_right,abs_mul,abs_of_pos ht]
    rw [show t*r/12*p.gain^J = t*(r*p.gain^J/12) by ring]
    exact mul_le_mul_of_nonneg_left sig ht.le

end PhysicalFrameGeometry
end RitzPk
