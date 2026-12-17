import RitzPk.Completion.Geometry.StaircaseSimplex
import RitzPk.Completion.Geometry.FixedChartOrder
import RitzPk.Completion.Geometry.SurfaceLip
import RitzPk.Completion.Public.NormalizedStrip

/-!
# Actual carriers on each refined boundary facet and each time slab

An ordered simplex lies in a reference face times the unit interval.
Only after the staircase cut do we pass through the face and the flow.
The physical cells can be curved. The reference vertices are ordered by
their physical ranks, even when the physical face is nonaffine.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m : ℕ} {u : E d → ℝ} {L : ℝ≥0}

structure SurfaceFacet (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) where
  i : Fin (Q.mesh m).n
  s : Finset (Fin (d+1))
  card : s.card = d
  side : (Q.mesh m).physicalFace i s ⊆ frontier (P.proxy : Set (E d))

namespace SurfaceFacet
variable (F : SurfaceFacet (P := P) Q m)

def product : Set (E d × ℝ) :=
  (Q.mesh m).referenceFace F.i F.s ×ˢ Icc (0:ℝ) 1

def place (j : Fin (2^m)) (x : E d × ℝ) : E d × ℝ :=
  (((Q.mesh m).T F.i).forward x.1,dyadicTime m j.val + x.2 * heightScale m)

def chart (u : E d → ℝ) (j : Fin (2^m)) (x : E d × ℝ) : E d :=
  P.normalizedFlow u (F.place j x)

theorem layer (j : Fin (2^m)) {x : E d × ℝ} (hx : x ∈ F.product) :
    F.place j x ∈ P.normalizedLayer m j := by
  refine ⟨F.side ⟨x.1,hx.1,rfl⟩,?_⟩
  change dyadicTime m j.val + x.2 * heightScale m ∈
    Icc (dyadicTime m j.val) (dyadicTime m (j.val+1))
  rw [dyadicTime_step,mem_Icc]
  have hp := (heightScale_pos m).le
  exact ⟨le_add_of_nonneg_right (mul_nonneg hx.2.1 hp),
    add_le_add le_rfl ((mul_le_mul_of_nonneg_right hx.2.2 hp).trans_eq (one_mul _))⟩

abbrev Idx := {a : Fin (d+1) // FixedChart.physicalVertexPermutation (Q.mesh m) F.i a ∈ F.s}

def base (a : F.Idx) : E d := FixedChart.orderedReferenceBasis (Q.mesh m) F.i a.val

theorem ranks :
    StrictMono (fun a : F.Idx => FixedChart.physicalVertexRank (Q.mesh m)
      (((Q.mesh m).T F.i).forward (F.base a))) := by
  intro a b hab
  exact FixedChart.orderedPhysicalVertex_strictMono (Q.mesh m) F.i
    (show a.val < b.val from hab)

theorem base_independent : AffineIndependent ℝ F.base :=
  (FixedChart.orderedReferenceBasis (Q.mesh m) F.i).ind.comp_embedding
    (⟨fun a : F.Idx => a.val,Subtype.val_injective⟩ : F.Idx ↪ Fin (d+1))

theorem base_hull : convexHull ℝ (range F.base) = (Q.mesh m).referenceFace F.i F.s := by
  let e := FixedChart.physicalVertexPermutation (Q.mesh m) F.i
  have he : range F.base = (Q.mesh m).vertices F.i '' (F.s : Set (Fin (d+1))) := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨e a.val,a.property,(FixedChart.orderedReferenceBasis_apply _ _ a.val).symm⟩
    · rintro ⟨a,ha,rfl⟩
      let b : F.Idx := ⟨e.symm a,by change e (e.symm a) ∈ F.s; rwa [Equiv.apply_symm_apply]⟩
      refine ⟨b,?_⟩
      rw [base,FixedChart.orderedReferenceBasis_apply]
      exact congrArg ((Q.mesh m).vertices F.i) (e.apply_symm_apply a)
  rw [he] <;> rfl

def simplex (p : F.Idx) : Set (E d × ℝ) := convexHull ℝ (range (Staircase.vertex F.base p))

theorem independent (p : F.Idx) : AffineIndependent ℝ (Staircase.vertex F.base p) :=
  Staircase.vertex_independent F.base_independent p

theorem cover : (⋃ p, F.simplex p) = F.product := by
  unfold simplex product
  rw [Staircase.hull_cover,F.base_hull]

theorem sub (p : F.Idx) : F.simplex p ⊆ F.product := by
  rw [← F.cover]
  exact subset_iUnion F.simplex p

theorem chart_inj (H : P.ShortHeight u L) (j : Fin (2^m)) :
    InjOn (F.chart u j) F.product := by
  intro x hx y hy h
  have he := H.normalized_injective
    (P.normalized_layer_subset m j (F.layer j hx))
    (P.normalized_layer_subset m j (F.layer j hy)) h
  apply Prod.ext
  · exact FixedChart.forward_injOn (Q.mesh m) F.i
      (FixedChart.referenceFace_subset _ _ _ hx.1)
      (FixedChart.referenceFace_subset _ _ _ hy.1) (congrArg Prod.fst he)
  · have ht : dyadicTime m j.val + x.2*heightScale m =
        dyadicTime m j.val + y.2*heightScale m := congrArg Prod.snd he
    exact mul_right_cancel₀ (heightScale_pos m).ne' (add_left_cancel ht)

def carrier (u : E d → ℝ) (j : Fin (2^m)) (p : F.Idx) : Set (E d) :=
  F.chart u j '' F.simplex p

theorem carrier_inter (H : P.ShortHeight u L) (j : Fin (2^m)) (p q : F.Idx) :
    F.carrier u j p ∩ F.carrier u j q = F.chart u j ''
      convexHull ℝ (range (Staircase.vertex F.base p) ∩ range (Staircase.vertex F.base q)) := by
  rw [← Staircase.hull_inter F.base_independent p q]
  apply Subset.antisymm
  · rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
    have hyx := F.chart_inj H j (F.sub q hy) (F.sub p hx) he
    subst y
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  · rintro _ ⟨x,⟨hp,hq⟩,rfl⟩
    exact ⟨⟨x,hp,rfl⟩,⟨x,hq,rfl⟩⟩

theorem sizes (H : P.ShortHeight u L) (j : Fin (2^m)) (p : F.Idx) :
    (1/P.normalizedConstant L)*heightScale m ≤ diam (F.carrier u j p) ∧
    diam (F.carrier u j p) ≤ P.normalizedConstant L * max Q.b 1 * heightScale m := by
  have hp := heightScale_pos m
  have hB := P.normalizedConstant_pos L
  have hsub : F.carrier u j p ⊆ P.closedStrip u := by
    rw [← H.normalized_image]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨F.place j x,P.normalized_layer_subset m j (F.layer j (F.sub p hx)),rfl⟩
  let a := ((Q.mesh m).T F.i).forward (F.base p)
  have hx : (F.base p,(0:ℝ)) ∈ F.simplex p :=
    subset_convexHull ℝ _ ⟨some p,by simp [Staircase.vertex]⟩
  have hy : (F.base p,(1:ℝ)) ∈ F.simplex p :=
    subset_convexHull ℝ _ ⟨none,rfl⟩
  have ha : a ∈ frontier (P.proxy : Set (E d)) := F.side ⟨F.base p,(F.sub p hx).1,rfl⟩
  constructor
  · have h₀ : P.normalizedFlow u (a,dyadicTime m j.val) ∈ F.carrier u j p := by
      refine ⟨_,hx,?_⟩
      simp only [chart,place,zero_mul,add_zero,a]
    have h₁ : P.normalizedFlow u (a,dyadicTime m (j.val+1)) ∈ F.carrier u j p := by
      refine ⟨_,hy,?_⟩
      simp only [chart,place,one_mul,dyadicTime_step,a]
    rw [div_mul_eq_mul_div,one_mul]
    exact (H.normalized_layer_width m j a ha).1.trans
      (dist_le_diam_of_mem (H.strip_compact.isBounded.subset hsub) h₀ h₁)
  · apply diam_le_of_forall_dist_le (mul_nonneg
      (mul_nonneg hB.le (zero_le_one.trans (le_max_right _ _))) hp.le)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hmem (w : E d × ℝ) (hw : w ∈ F.simplex p) :
        (F.place j w).1 ∈ ((Q.mesh m).T F.i).cell :=
      ((Q.mesh m).T F.i).mapsForward (FixedChart.referenceFace_subset _ _ _ (F.sub p hw).1)
    exact H.normalized_layer_upper m j (F.layer j (F.sub p hx)) (F.layer j (F.sub p hy))
      ((dist_le_diam_of_mem ((Q.mesh m).T F.i).compactCell.isBounded
        (hmem _ hx) (hmem _ hy)).trans (Q.sizes m F.i).2)

theorem layer_cover (Q : SurfaceP1Hierarchy P.proxy) (hd : 2 ≤ d)
    (m : ℕ) (j : Fin (2^m)) (u : E d → ℝ) :
    P.normalizedFlow u '' P.normalizedLayer m j =
      ⋃ F : SurfaceFacet (P := P) Q m, ⋃ p : F.Idx, F.carrier u j p := by
  have hD : HasOneSidedLipschitzBoundary (P.proxy : Set (E d)) := by
    have h₂ : HasOneSidedC2Boundary (P.proxy : Set (E d)) := by
      intro x hx
      obtain ⟨G,hg⟩ := P.proxySmooth 2 x hx
      exact ⟨G,by simpa using hg⟩
    intro x hx
    obtain ⟨G,K,hk⟩ := h₂.exists_lipschitz_boundaryGraph hx
    exact ⟨G,K,hk.lipschitzOnWith⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨x,t⟩,⟨hx,hl,hr⟩,rfl⟩
    obtain ⟨i,s,hs,hside,ξ,hξ,rfl⟩ := SurfaceChart.actual_boundary_facet hd hD
      (Q.mesh m) (Q.boundary m) (SurfaceParent.forward_lipschitz (Q.unchanged m)) x hx
    let G : SurfaceFacet (P := P) Q m := ⟨i,s,hs,hside⟩
    let τ := (t-dyadicTime m j.val)/heightScale m
    have hτ : τ ∈ Icc (0:ℝ) 1 := by
      change dyadicTime m j.val ≤ t at hl
      change t ≤ dyadicTime m (j.val+1) at hr
      rw [dyadicTime_step] at hr
      exact ⟨div_nonneg (sub_nonneg.mpr hl) (heightScale_pos m).le,
        (div_le_iff₀ (heightScale_pos m)).mpr (by linarith)⟩
    have hG : (ξ,τ) ∈ G.product := ⟨hξ,hτ⟩
    rw [← G.cover] at hG
    obtain ⟨p,hp⟩ := mem_iUnion.mp hG
    refine mem_iUnion.mpr ⟨G,mem_iUnion.mpr ⟨p,(ξ,τ),hp,?_⟩⟩
    have he : dyadicTime m j.val + τ*heightScale m = t := by
      unfold τ
      rw [div_mul_cancel₀ _ (heightScale_pos m).ne']
      ring
    change P.normalizedFlow u (((Q.mesh m).T i).forward ξ,dyadicTime m j.val + τ*heightScale m) = _
    rw [he]
  · apply iUnion_subset
    intro G
    apply iUnion_subset
    intro p
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨G.place j x,G.layer j (G.sub p hx),rfl⟩

theorem strip_cover (Q : SurfaceP1Hierarchy P.proxy) (H : P.ShortHeight u L)
    (hd : 2 ≤ d) (m : ℕ) :
    P.closedStrip u = ⋃ j : Fin (2^m), ⋃ F : SurfaceFacet (P := P) Q m,
      ⋃ p : F.Idx, F.carrier u j p := by
  rw [H.closedStrip_layers m]
  exact iUnion_congr (fun j => layer_cover Q hd m j u)

end SurfaceFacet
end RitzPk.Completion.Public.FixedFlowHeight
