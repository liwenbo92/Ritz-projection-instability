import RitzPk.HostV9Filling
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

theorem orient (x a : ℝ) (ha : 0 ≤ a) :
    ∃ t : ℝ, |t| = a ∧ t*x = a*|x| := by
  rcases le_total 0 x with hx|hx
  · exact ⟨a,abs_of_nonneg ha,by rw [abs_of_nonneg hx]⟩
  · exact ⟨-a,by rw [abs_neg,abs_of_nonneg ha],by rw [abs_of_nonpos hx]; ring⟩

theorem Strict.smul {z : H01 D} (h : Strict z) (a : ℝ) : Strict (a • z) := by
  obtain ⟨U,hi,u,hc,hs,rfl⟩ := h
  exact ⟨U,hi,a • u,hc,hs,(map_smul (H01_inclusion hi) a u).symm⟩

theorem lemma_D2 (hd : 2 ≤ d) (hk : 1 ≤ k) (q : AffineBasis (Fin (d+1)) ℝ (E d))
    (B₀ : BoundaryFittedMesh Q) (hQ : (Q : Set (E d)) = interior (affineBasisHull q))
    (b : CanonicalHostBounds) (L : ℝ) (hL : 1 ≤ L) :
    ∃ m C κ : ℝ, 0 < m ∧ 0 < C ∧ 0 < κ ∧
      ∀ (H : OuterHostClass Q B₀ L) (h s : ℝ) (I : Input Q k b h s),
        I.boundaryTemplate = B₀ →
      ∃ F : BoundaryFittedMesh H.host.refDomain,
        simplexBoundaryComplex q ≤ F.complex ∧ m*h^3/s ≤ F.minDiameter ∧ F.ShapeBound κ ∧
        let U := H.host.U
        let M := Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior
        ∃ (w : TestFunction U ℝ ⊤) (z : H01 U), z ∈ (M.pkStage k).V ∧ Strict z ∧
          (∀ x, 0 ≤ w x) ∧ tsupport (w : E d → ℝ) ⊆ (U : Set (E d)) ∧
          eLpNorm (w : E d → ℝ) ∞ (volume.restrict (U : Set (E d))) = 1 ∧
          s/2 ≤ H01_dirichlet U (H01_test U w) z ∧
          ‖H01_gradient U (H01_test U w)‖ ≤ C*s/h ∧
          ∀ v : FreeMappedProbe M (fun _ => k),
            freeMappedSup v ≠ ⊤ ∧ |freeMappedPair v z| ≤ C*(freeMappedSup v).toReal := by
  obtain ⟨m,C,κ,a,hm,hC,hκ,_,go⟩ := strict_filling hd hk q B₀ hQ b L hL
  refine ⟨m,2*C,κ,hm,by positivity,hκ,?_⟩
  intro H h s I hi
  obtain ⟨F,hb,hmin,hsh,_,Z,he,hs,hr⟩ := go H h s I hi
  let u : H01 H.host.U := Z.dual.val
  let g := H01_dirichlet H.host.U (H01_test H.host.U Z.input) u
  obtain ⟨t,ht,htg⟩ := orient g 2 (by norm_num)
  refine ⟨F,hb,hmin,hsh,Z.input,t • u,Submodule.smul_mem _ _ Z.dual.property,hs.smul _,
    Z.nonnegative,Z.input.tsupport_subset,Z.unit,?_,?_,?_⟩
  · rw [H01_dirichlet,map_smul,real_inner_smul_right]
    change s/2 ≤ t*g
    rw [htg]
    have hx : s/4 ≤ |g| := Z.signal_bound
    linarith
  · have hsp := I.signalPos.trans_le I.signalLower
    exact he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hsp.le) I.hPos.le)
  · intro v
    have hf := IntrinsicFreePlacement.freeSup_ne_top v
    refine ⟨hf,?_⟩
    rw [freeMappedPair_smul_dual,abs_mul,ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr v hf) (by norm_num)

end RitzPk.Resolution.V09
