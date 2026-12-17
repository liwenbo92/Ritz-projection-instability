import RitzPk.Completion.Public.QualitativeR64PrismMetric
import RitzPk.Completion.Public.QualitativeR64TransportGluing
import RitzPk.Completion.Public.QualitativeR63Charts
import RitzPk.Completion.Public.QualitativeR64Jets
import RitzPk.Completion.Public.StaircaseMetric
import RitzPk.Completion.Public.FlowHeightC2
import RitzPk.Completion.Public.PolynomialC1Secants
import RitzPk.Completion.Public.PolynomialImageBounds

/-!
# Comparison in the physical coordinates of an actual raw cell

A collar label is invariant under permutations of the reference vertices.
The affine change is used only on the reference side. The metric loss for
the residual is paid by the original (true-height) staircase, even if a
level height overshoots the original height.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry PersistentFixed FixedFlowHeight FixedFlowHeight.SurfaceFacet
open PolynomialHistory.NodalImage
open scoped Classical NNReal Topology

variable {d m q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

local notation "β₀" => FixedGrid.canonicalBasis d
local notation "Δ" => affineBasisHull (FixedGrid.canonicalBasis d)

/-- Closed core charts are fixed by the change of height. The differential
condition is on the original representative, before interpolation. -/
structure Core (P : FixedFlowHeight Ω) (D : ℝ) (T : MappedCell d) : Prop where
  inside : T.cell ⊆ closure (P.proxy : Set (E d))
  diff : ∀ x ∈ T.refCell, DifferentiableAt ℝ T.forward x
  variation : ∀ x ∈ T.refCell, ∀ y ∈ T.refCell,
    ‖fderiv ℝ T.forward x - fderiv ℝ T.forward y‖ ≤ D * dist x y

def Stair (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (b : AffineBasis (Fin (d+1)) ℝ (E d)) (f : E d → E d) : Prop :=
  ∃ (F : SurfaceFacet (P := P) Q m) (p : PrismMap F β₀) (j : Fin (2^m))
    (A : E d →ᵃ[ℝ] E d) (σ : Equiv.Perm (Fin (d+1))),
    (∀ a, A (b a) = β₀ (σ a)) ∧ MapsTo A (affineBasisHull b) Δ ∧
    EqOn f (p.toProjectedMap.original j ∘ A) (affineBasisHull b)

def Classified (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (D : ℝ) (M : MappedMesh Ω) : Prop :=
  ∀ i, Core P D (M.T i) ∨ Stair P Q m (CompatibleNodal.referenceBasis M i) (M.T i).forward

private theorem change_interpolant (hq : 0 < q)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (f g : E d → E d)
    (A : E d →ᵃ[ℝ] E d) (σ : Equiv.Perm (Fin (d+1)))
    (hv : ∀ a, A (b a) = β₀ (σ a)) (he : EqOn f (g ∘ A) (affineBasisHull b)) :
    interp b q f = interp β₀ q g ∘ A := by
  let h := interp β₀ q g ∘ A
  have hp : VectorPolynomial q h := fun t =>
    totalDegree_comp_affine (interp_degree (q := q) β₀ g t) A
  funext x
  ext t
  let p : totalDegreeSpace d q := ⟨fun z => interp b q f z t,interp_degree (q := q) b f t⟩
  let r : totalDegreeSpace d q := ⟨fun z => h z t,hp t⟩
  have hpr : p = r := by
    apply latticeEval_injective b hq
    funext a
    obtain ⟨u,hu,_⟩ := group_node hq b β₀ A σ hv a
    change interp b q f (latticeNode b a) t = interp β₀ q g (A (latticeNode b a)) t
    rw [interp_node b f hq,he (latticeNode_mem b hq a),Function.comp_apply,hu,interp_node β₀ g hq]
  exact congrArg (fun z : totalDegreeSpace d q => z.val x) hpr

private theorem core_secants (hd : 0 < d) (hq : 0 < q) (R : FixedRealization Ω)
    {κ up D : ℝ} (hk : 0 < κ) (hu : 0 < up) (hD : 0 < D) :
    ∃ A : ℝ, 0 < A ∧ ∀ {H : ℝ}, 0 < H → ∀ S : RawSubdivision R, RefShape S.mesh κ →
      S.mesh.maxDiameter ≤ up*H → ∀ i, Core P D (S.mesh.T i) →
      ∀ x ∈ (S.mesh.T i).cell, ∀ y ∈ (S.mesh.T i).cell,
      dist (nodal S.mesh q x - x) (nodal S.mesh q y - y) ≤ A*H*dist x y := by
  obtain ⟨C,hC,hnode⟩ := canonical_node_rates (d := d) hq
  obtain ⟨B,hB,hb⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd β₀ κ hk
  let L := FixedChart.commonChartBound R
  have hL : 0 < L := FixedChart.commonChartBound_pos R
  have hc := hC 1
  refine ⟨D*(L*up)*(1+C 1*B)*L,by positivity,?_⟩
  intro H hH S hs hm i hcore x hx y hy
  let b := CompatibleNodal.referenceBasis S.mesh i
  have he : affineBasisHull b = (S.mesh.T i).refCell :=
    CompatibleNodal.referenceBasis_hull S.mesh i
  have hp : 0 < physicalInradius (affineBasisHull b) := by rw [he]; exact (hs i).1
  have hshape : diam (affineBasisHull b) / physicalInradius (affineBasisHull b) ≤ κ :=
    by rw [he]; exact (hs i).2
  have hh := (AffineSimplexNormalization.physical_ball_of_shape hd b hk hp hshape).1
  have hmap := hb b hp hshape
  rw [he] at hh hmap
  have hsize : diam (S.mesh.T i).refCell ≤ L*up*H := by
    rw [mul_assoc]
    exact (S.reference_diameter_le i).trans (mul_le_mul_of_nonneg_left hm hL.le)
  have hv (z) (hz : z ∈ (S.mesh.T i).refCell) (w) (hw : w ∈ (S.mesh.T i).refCell) :
      ‖fderiv ℝ (S.mesh.T i).forward z - fderiv ℝ (S.mesh.T i).forward w‖ ≤ D*(L*up*H) :=
    (hcore.variation z hz w hw).trans (mul_le_mul_of_nonneg_left
      ((dist_le_diam_of_mem (S.mesh.T i).boundedRef hz hw).trans hsize) hD.le)
  have hx' := (S.mesh.T i).mapsInverse hx
  have hy' := (S.mesh.T i).mapsInverse hy
  have ha : 0 < D*(L*up*H) := by positivity
  have h := C1.cell S.mesh i hq ha hB hc hnode hh hmap hcore.diff hv _ hx' _ hy'
  rw [(S.mesh.T i).rightInverse hx,(S.mesh.T i).rightInverse hy] at h
  have hdist : dist ((S.mesh.T i).inverse x) ((S.mesh.T i).inverse y) ≤ L * dist x y := by
    have h₁ := ((FixedChart.common_biLipschitz R (S.parent i)).2 _
      (S.referenceInto i hx') _ (S.referenceInto i hy')).1
    rw [← S.forward_eq i,(S.mesh.T i).rightInverse hx,(S.mesh.T i).rightInverse hy] at h₁
    rw [mul_comm]
    exact (div_le_iff₀ hL).mp h₁
  have hnodal (z : E d) (hz : z ∈ (S.mesh.T i).cell) :
      nodal S.mesh q z = poly S.mesh q i ((S.mesh.T i).inverse z) :=
    nodal_on S.realization hq i hz
  rw [hnodal x hx,hnodal y hy]
  exact h.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring))

set_option maxHeartbeats 1600000 in
theorem classified_comparison (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 0 < d) (hq : 0 < q) (R : FixedRealization Ω)
    {κ up D : ℝ} (hk : 0 < κ) (hu : 0 < up) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ S : RawSubdivision R, RefShape S.mesh κ → S.mesh.maxDiameter ≤ up*heightScale m →
      Classified P Q m D S.mesh → ∀ (T : ℝ) (W : E d ≃ₜ E d),
        GraphTransport P (globalHeight P Q m q) T (heightScale m) W →
        CellComparison S.realization q W C (heightScale m) := by
  obtain ⟨A,hA,hc⟩ := core_secants (P := P) hd hq R hk hu hD
  obtain ⟨B,hB,hs⟩ := projected_secants P Q hd hq
  obtain ⟨a,ha,hl⟩ := prism_lower P Q hd β₀
  refine ⟨max A (B/a),hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hs] with m hm
  intro S hshape hsize hfit T W hw
  have hH := heightScale_pos m
  constructor
  · intro i v
    rcases hfit i with h | ⟨F,p,j,E',σ,hv,hE,he⟩
    · exact hw.fixed _ (h.inside (PolynomialNodal.physicalNode_mem S.mesh i hq v))
    · let b := CompatibleNodal.referenceBasis S.mesh i
      obtain ⟨u,hu,_⟩ := group_node hq b β₀ E' σ hv v
      change W ((S.mesh.T i).forward (latticeNode b v)) = (S.mesh.T i).forward (latticeNode b v)
      rw [he (latticeNode_mem b hq v),Function.comp_apply,hu,
        hw.projected hq F p.toProjectedMap j _ (latticeNode_mem β₀ hq u),p.toProjectedMap.model_node j hq]
  · intro i x hx y hy
    rcases hfit i with h | ⟨F,p,j,E',σ,hv,hE,he⟩
    · rw [hw.fixed x (h.inside hx),hw.fixed y (h.inside hy)]
      exact (hc hH S hshape hsize i h x hx y hy).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_left _ _) hH.le) dist_nonneg)
    let b := CompatibleNodal.referenceBasis S.mesh i
    let f := p.toProjectedMap.original j
    let z := E' ∘ (S.mesh.T i).inverse
    have hpoly : poly S.mesh q i = interp β₀ q f ∘ E' :=
      (interp_mesh S.mesh i hq).symm.trans (change_interpolant hq b _ f E' σ hv he)
    have hz (w) (hw' : w ∈ (S.mesh.T i).cell) :
        z w ∈ Δ ∧ f (z w) = w ∧ nodal S.mesh q w = interp β₀ q f (z w) := by
      have hb : affineBasisHull b = (S.mesh.T i).refCell :=
        CompatibleNodal.referenceBasis_hull S.mesh i
      have hξ : (S.mesh.T i).inverse w ∈ affineBasisHull b := by
        rw [hb]
        exact (S.mesh.T i).mapsInverse hw'
      exact ⟨hE hξ,(he hξ).symm.trans ((S.mesh.T i).rightInverse hw'),
        (nodal_on S.realization hq i hw').trans (congrFun hpoly _)⟩
    obtain ⟨hx₁,hx₂,hx₃⟩ := hz x hx
    obtain ⟨hy₁,hy₂,hy₃⟩ := hz y hy
    have lower : a*heightScale m*dist (z x) (z y) ≤ dist (f (z x)) (f (z y)) :=
      hl F j p _ hx₁ _ hy₁
    rw [hx₂,hy₂] at lower
    have wo (w) (h₁ : z w ∈ Δ) (h₂ : f (z w) = w) : W w = p.toProjectedMap.model j q (z w) :=
      (congrArg W h₂.symm).trans (hw.projected hq F p.toProjectedMap j _ h₁)
    change dist (nodal S.mesh q x - W x) (nodal S.mesh q y - W y) ≤ _
    rw [hx₃,hy₃,wo x hx₁ hx₂,wo y hy₁ hy₂]
    apply (hm F p.toProjectedMap j _ hx₁ _ hy₁).trans
    calc
      _ = (B/a*heightScale m)*(a*heightScale m*dist (z x) (z y)) := by
        field_simp [ha.ne'] <;> ring
      _ ≤ (B/a*heightScale m)*dist x y := mul_le_mul_of_nonneg_left lower (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le) dist_nonneg

end RitzPk.Completion.Public.QualitativeFlow
