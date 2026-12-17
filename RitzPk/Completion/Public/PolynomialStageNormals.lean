import RitzPk.Completion.Geometry.LocalMeshNormal
import RitzPk.Completion.Geometry.PolynomialSeamNormals
import RitzPk.Completion.Public.PolynomialPhysicalStage
import RitzPk.Completion.Public.PolynomialMotionExtension

/-! The target has a finite mesh of actual charts. It need not be
represented by a second global triangulated reference domain. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {d q g : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {U : FixedRealization Ω} {P : BoundaryPresentation Ω q}

theorem Stage.matched {u : ℕ} (Y : Stage U g) (hd : 2 ≤ d) (J : P.MixedJoins u)
    {b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ x y, dist (Y.home x-x) (Y.home y-y) ≤ b*dist x y) :
    MatchedOnly J Y.domain Y.home (2*b) := by
  have hr : interior (closure (Y.domain : Set (E d))) = (Y.domain : Set (E d)) := by
    change interior (closure (Y.home '' (Ω : Set (E d)))) = Y.home '' (Ω : Set (E d))
    rw [← Y.home.image_closure,← Y.home.image_interior,OneSided.regular_open P.oneSided]
  have he : LocalFacet.skeleton (normal Y.raw) = LocalFacet.skeleton Y.raw := by
    unfold LocalFacet.skeleton
    simp only [normal_face] <;> rfl
  refine ⟨LocalFacet.skeleton (normal Y.raw),?_,?_⟩
  · rw [he]
    exact LocalFacet.null hd Y.rawRealization
  intro x hx hxS
  have hy : Y.home x ∈ frontier (Y.domain : Set (E d)) := by
    rw [← Y.toMotion.frontier_eq]
    exact mem_image_of_mem _ hx.1
  obtain ⟨n,hn⟩ := LocalFacet.outward (normal Y.raw) Y.conforms.1 Y.conforms.2.2 hr
    Y.toMotion.smooth (by exact_mod_cast (Nat.succ_pos g) :
      (1 : WithTop ℕ∞) ≤ ↑(g+1 : ℕ)) Y.patch hy hxS
  exact ⟨n,hn,Matched.outward_normal_dist_le Y.home hb rfl hl (J.normalValid x hx) hn⟩

def NormalControl (J : P.MixedJoins g) (Y : Stage U g) (b : ℝ) : Prop :=
  ∃ E₀ : Set (E d), (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) E₀ = 0 ∧
    ∀ x ∈ frontier (Ω : Set (E d)) \ J.selected, Y.home x ∉ E₀ →
      ∃ n : E d, IsOutwardNormal Y.domain (Y.home x) n ∧ dist n (J.normal x) ≤ b ∧
        ∀ p ∈ frontier (Ω : Set (E d)),
          dist (Y.home x) p = infDist (Y.home x) (frontier (Ω : Set (E d))) →
          IsOutwardNormal Ω p (J.normal p) ∧ dist n (J.normal p) ≤ b

/-- Smallness and the constants depend on the original presentation.
This estimate holds for every approximating stage with the two stated
budgets, including arbitrary meshes at one scale. -/
theorem normal_rate (hd : 2 ≤ d) (hq : 1 ≤ q) (hp : P.Holder 1)
    (J : P.MixedJoins g) {C : ℝ} (hC : 0 < C) :
    ∃ N : ℝ, 0 < N ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {U : FixedRealization Ω} (Y : Stage U g),
      (∀ z ∈ J.selected, Y.home z = z) →
      (∀ x, dist (Y.home x) x ≤ C*h^(q+1)) →
      (∀ x y, dist (Y.home x-x) (Y.home y-y) ≤ C*h^q*dist x y) →
        NormalControl J Y (N*h^q) := by
  obtain ⟨K,hK,hu⟩ := upgrade_seam_normals hd hq P J C hC 2 (by norm_num)
  obtain ⟨L,hL,hb⟩ := top_lipschitz_boundary_budget hq P hp
  refine ⟨K*L,mul_pos hK hL,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with h hh hpos
  intro U Y hfix hv hs
  have h0 : 0 < h := hpos
  have hle := mul_le_mul_of_nonneg_left (hb h h0.le).1 hC.le
  have hl (x y : E d) : dist (Y.home x-x) (Y.home y-y) ≤
      C*boundaryInterpolationError P h*dist x y :=
    (hs x y).trans (mul_le_mul_of_nonneg_right hle dist_nonneg)
  have hmat := Y.matched hd J ((mul_pos hC (pow_pos h0 q)).le.trans hle) hl
  obtain ⟨S,hS,hN⟩ := hh Y.domain Y.home rfl hfix (by
    intro x _
    apply (hv x).trans
    rw [pow_succ,mul_comm (h^q),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb h h0.le).1 (mul_pos hC h0).le)
    (fun x _ y _ => hl x y) hmat
  have hB : K*boundaryInterpolationError P h ≤ K*L*h^q := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb h h0.le).2 hK.le
  refine ⟨S,hS,?_⟩
  intro x hx hxS
  obtain ⟨n,hn,h1,h2⟩ := hN x hx hxS
  refine ⟨n,hn,h1.trans hB,?_⟩
  intro p hp' hnear
  exact ⟨(h2 p hp' hnear).1,(h2 p hp' hnear).2.trans hB⟩

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
