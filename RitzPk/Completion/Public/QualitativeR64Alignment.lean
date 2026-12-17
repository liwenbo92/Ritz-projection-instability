import RitzPk.Completion.Public.QualitativeR64Cells
import RitzPk.Completion.Public.QualitativeR64Descendants
import RitzPk.Completion.Public.PolynomialC1Lift
import RitzPk.Completion.Geometry.CutSimultaneous
import RitzPk.Completion.Geometry.SuppliedNormalizedGeometry

/-!
# A fixed geometric input and all its late polynomial images

The ordering is needed on the initial reservoir subdivision, before any
seed is chosen. The chain condition concerns only one ordered simplex at
a time. No bound, chart, deformation or approximation of a moving mesh is
an input. A fixed offset allows preliminary dyadic subdivision.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed PersistentReference FaithfulLift
open PolynomialHistory PolynomialHistory.NodalImage
open Set Metric Filter
open scoped NNReal Topology Classical

variable {d m q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}

structure Aligned (Ω : TopologicalSpace.Opens (E d)) where
  P : FixedFlowHeight Ω
  Q : SurfaceP1Hierarchy P.proxy
  R : FixedRealization Ω
  I : Grid.InitialReservoir R
  offset : ℕ
  D : ℝ
  positive : 0 < D
  affine : R.mesh.WholeMapAffine (I.subdivision.parent I.cell)
  host : Core P D (R.mesh.T (I.subdivision.parent I.cell))
  exterior : ∀ i, ¬ Core P D (R.mesh.T (I.subdivision.parent i)) →
    ∀ {m : ℕ} {b : AffineBasis (Fin (d+1)) ℝ (E d)},
      Chain (orderedReferenceBasis I.subdivision.mesh I.order i) m b →
      Stair P Q (m+offset) b (I.subdivision.mesh.T i).forward

namespace Aligned
variable (V : Aligned Ω)

theorem classified (S : RawSubdivision V.R) (h : Follows V.I m S) :
    Classified V.P V.Q (m+V.offset) V.D S.mesh := by
  obtain ⟨O,hO⟩ := h
  intro t
  by_cases hc : Core V.P V.D (V.R.mesh.T (S.parent t))
  · left
    refine ⟨(S.physical_subset t).trans hc.inside,?_,?_⟩
    · rw [S.forward_eq]
      exact fun x hx => hc.diff _ (S.referenceInto t hx)
    · rw [S.forward_eq]
      exact fun x hx y hy => hc.variation _ (S.referenceInto t hx) _ (S.referenceInto t hy)
  right
  obtain ⟨i,hi,hh⟩ := hO t (fun he => hc (he.symm ▸ V.host))
  obtain ⟨F,p,j,A,σ,hv,hA,he⟩ := V.exterior i (by rwa [hi]) hh
  rw [orderedReferenceBasis_hull] at hA he
  rw [V.I.subdivision.forward_eq,hi,← S.forward_eq t] at he
  have hb : affineBasisHull (CompatibleNodal.referenceBasis S.mesh t) = (S.mesh.T t).refCell :=
    CompatibleNodal.referenceBasis_hull S.mesh t
  refine ⟨F,p,j,A,(O.permutation t).symm.trans σ,?_,?_,?_⟩
  · intro u
    have hv' := hv ((O.permutation t).symm u)
    rw [orderedReferenceBasis_apply,Equiv.apply_symm_apply] at hv'
    exact hv'
  · rw [hb]
    exact hA
  · rw [hb]
    exact he

theorem support_fixed {S : RawSubdivision V.R} {K : ℝ≥0} (Y : Stage S.realization q K)
    (x : E d) (hx : x ∈ V.I.support) : Y.home x = x := by
  have hx' := subset_closure (V.I.support_inside hx)
  rw [S.mesh.cover] at hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  have hparent : S.parent i = V.I.subdivision.parent V.I.cell := by
    by_contra h
    exact disjoint_left.mp (SuppliedNormalized.original_exterior_disjoint_interior V.R _ _ h)
      (S.physical_subset i hi) (CutSimultaneous.in_original_interior V.I hx)
  have ha : V.R.mesh.WholeMapAffine (S.parent i) := by rw [hparent]; exact V.affine
  obtain ⟨A,hA⟩ := ha
  refine Y.toMotion.fixed i ⟨A,?_⟩ hi
  change EqOn (S.mesh.T i).forward A (S.mesh.T i).refCell
  rw [S.forward_eq]
  exact hA.mono (S.referenceInto i)

set_option maxHeartbeats 1900000 in
/-- The distortion is chosen before the seed grid. The other constants
may depend on its scale and shape bounds. -/
theorem uniform_lift (hd : 2 ≤ d) (hq : 0 < q) (hB : Buffer Ω B) :
    ∃ K : ℝ≥0, 0 < (K:ℝ) ∧ ∀ {κ lo up : ℝ}, 0 < κ → 0 < lo → 0 < up →
      ∃ (G : PolynomialGeometryConstants) (first : ℕ), graphCost d K ≤ G.transport ∧
      ∀ m : ℕ, first ≤ m → ∀ S : RawSubdivision V.R, Follows V.I m S →
        RefShape S.mesh κ → lo * dyadic m ≤ S.mesh.maxDiameter →
        S.mesh.maxDiameter ≤ up * dyadic m →
        ∃ Y : Stage S.realization q K, C1Controlled G B (K+1) Y := by
  have hd' : 0 < d := by omega
  obtain ⟨C,J,r,l,hC,hJ,hr,hglue⟩ := global_glue V.P V.Q hd hq
  let K : ℝ≥0 := ⟨J,hJ.le⟩
  have hK : 0 < (K:ℝ) := hJ
  letI : NeZero K := ⟨fun he => hK.ne' (by rw [he,NNReal.coe_zero])⟩
  refine ⟨K,hK,?_⟩
  intro κ lo up hκ hlo hup
  obtain ⟨L,hL,hnorm⟩ := subdivision_metric_with K hd' V.R hκ
  obtain ⟨F,hF,hfor⟩ := stage_forward_linear_with K hd' hq
  obtain ⟨I,hI,hinv⟩ := stage_inverse_rates_with K hd' hq hL
  let t := dyadic V.offset
  have ht : 0 < t := dyadic_pos V.offset
  have hscale (m : ℕ) : heightScale (m+V.offset) = dyadic m * t :=
    pow_add (1/2 : ℝ) m V.offset
  have hub := div_pos hup ht
  obtain ⟨E',hE',hcomp⟩ := classified_comparison V.P V.Q hd' hq V.R hκ hub V.positive
  let a := lo/(K:ℝ)
  have ha : 0 < a := div_pos hlo hK
  let G : PolynomialGeometryConstants := {
    comparison := C*t/a
    comparison_pos := div_pos (mul_pos hC ht) ha
    chartRadius := r
    chartRadius_pos := hr
    chartSlope := l
    normalized := L
    normalized_pos := hL
    forward := F
    forward_pos := hF
    inverse := I
    inverse_pos := hI
    transport := max 1 (graphCost d K)
    transport_pos := zero_lt_one.trans_le (le_max_left _ _) }
  have hv : Tendsto (fun m => C*t*dyadic m) atTop (𝓝 0) := by
    simpa using dyadic_tendsto_zero.const_mul (C*t)
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp ((hglue hub hE').and hcomp)
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp (hv.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨G,max m₀ m₁,le_max_right _ _,?_⟩
  intro m hm S hfollow hs hlo' hup'
  obtain ⟨hg,hc⟩ := hm₀ (m+V.offset) (by omega)
  have hu : S.mesh.maxDiameter ≤ up/t * heightScale (m+V.offset) := by
    rw [hscale]
    exact hup'.trans_eq (by field_simp [ht.ne'] <;> ring)
  obtain ⟨Z,hZ,hval,hf,hb,hchart⟩ :=
    hg S.realization hu (hc S hs hu (V.classified S hfollow))
  let X : Motion S.realization q K :=
    ⟨hq,Z,LipschitzWith.of_dist_le_mul hf,LipschitzWith.of_dist_le_mul hb,hZ⟩
  have hmetric := hnorm S hs X
  let Y := X.stage hd' hmetric
  have hlower : a*dyadic m ≤ Y.mesh.maxDiameter := by
    rw [show a = lo/(K:ℝ) from rfl,div_mul_eq_mul_div,div_le_iff₀ hK,mul_comm _ (K:ℝ)]
    exact hlo'.trans Y.maximum.1
  have hv' (x) : dist (Y.home x) x ≤ C*t*dyadic m := by
    apply (hval x).trans_eq
    rw [hscale]
    ring
  have hv'' : C*t*dyadic m ≤ C*t/a*Y.mesh.maxDiameter := by
    calc
      _ = C*t/a*(a*dyadic m) := by rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower (div_pos (mul_pos hC ht) ha).le
  refine ⟨Y,?_,hchart,hmetric,fun x => (hv' x).trans hv'',?_,hfor Y,hinv Y hmetric⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hB x hx _ ((hv' x).trans (hm₁ m (by omega)).le)
  · intro x y
    rw [NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (Y.lip.dist_le_mul x y) le_rfl)

end Aligned
end RitzPk.Completion.Public.QualitativeFlow
