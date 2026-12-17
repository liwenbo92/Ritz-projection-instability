import RitzPk.Completion.Geometry.MatchedBoundaryGerms
import RitzPk.Completion.Geometry.PieceNormalBoundaryPaths

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Matched
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Topology NNReal

variable {d : ℕ}

def graphShearHomeomorph (z n : E d) (hn : ‖n‖=1)
    (h : E d → ℝ) (hh : Continuous h) :
    (tangentSubspace n × ℝ) ≃ₜ E d where
  toFun := fun p => chartPoint z n p.1 (h p.1+p.2)
  invFun := fun y => (tangentProjection n hn (y-z),
    inner ℝ n (y-z)-h (tangentProjection n hn (y-z)))
  left_inv := by
    intro p
    apply Prod.ext
    · exact tangentProjection_chartPoint z n hn p.1 (h p.1+p.2)
    · dsimp only
      rw [normalCoord_chartPoint z n hn,tangentProjection_chartPoint]
      ring
  right_inv := by
    intro y
    change chartPoint z n (tangentProjection n hn (y-z))
      (h (tangentProjection n hn (y-z))+
        (inner ℝ n (y-z)-h (tangentProjection n hn (y-z))))=y
    rw [show h (tangentProjection n hn (y-z))+
      (inner ℝ n (y-z)-h (tangentProjection n hn (y-z)))=inner ℝ n (y-z) by ring]
    dsimp only [chartPoint]
    rw [add_assoc,tangentProjection_add_normal]
    abel
  continuous_toFun := by
    exact (continuous_const.add (continuous_subtype_val.comp continuous_fst)).add
      (((hh.comp (continuous_subtype_val.comp continuous_fst)).add continuous_snd).smul continuous_const)
  continuous_invFun := by
    have hp : Continuous (fun y : E d => tangentProjection n hn (y-z)) :=
      (tangentProjection n hn).continuous.comp (continuous_id.sub continuous_const)
    exact hp.prodMk (((innerSL ℝ n).continuous.comp
      (continuous_id.sub continuous_const)).sub
        (hh.comp (continuous_subtype_val.comp hp)))

/-- A local topological chart with its actual occupied side. It does
not select the occupied side of any second domain. -/
structure TwoSidedBoundaryChart (Ω : Set (E d)) (z : E d) where
  neighborhood : Set (E d)
  insideSide : Set (E d)
  outsideSide : Set (E d)
  boundarySlice : Set (E d)
  neighborhood_open : IsOpen neighborhood
  center_mem : z ∈ neighborhood
  center_boundary : z ∈ boundarySlice
  cover : neighborhood=insideSide ∪ outsideSide ∪ boundarySlice
  inside_preconnected : IsPreconnected insideSide
  outside_preconnected : IsPreconnected outsideSide
  inside : insideSide ⊆ Ω
  outside : outsideSide ⊆ (closure Ω)ᶜ
  boundary : boundarySlice ⊆ frontier Ω

/-- This derives the connected local regions from the actual graph,
with no classical normal or derivative of its height. -/
theorem twoSidedBoundaryChart_exists
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    {z : E d} (hz : z ∈ frontier (Ω : Set (E d))) :
    Nonempty (TwoSidedBoundaryChart (Ω : Set (E d)) z) := by
  obtain ⟨G,M,hG⟩ := PieceNormal.exists_global_lipschitz_boundaryGraph hΩ hz
  let H := graphShearHomeomorph z G.axis G.axis_unit G.height hG.continuous
  let r : ℝ := G.radius/(2*((M : ℝ)+2))
  have hr : 0<r := div_pos G.radius_pos (by positivity)
  let K : Set (tangentSubspace G.axis × ℝ) :=
    ball 0 r ×ˢ Ioo (-r) r
  let A : Set (tangentSubspace G.axis × ℝ) :=
    ball 0 r ×ˢ Ioo (-r) 0
  let B : Set (tangentSubspace G.axis × ℝ) :=
    ball 0 r ×ˢ Ioo 0 r
  let F : Set (tangentSubspace G.axis × ℝ) := ball 0 r ×ˢ {0}
  have hK : K=A ∪ B ∪ F := by
    ext p
    change (p.1 ∈ ball 0 r ∧ -r<p.2 ∧ p.2<r) ↔
      ((p.1 ∈ ball 0 r ∧ -r<p.2 ∧ p.2<0) ∨
       (p.1 ∈ ball 0 r ∧ 0<p.2 ∧ p.2<r)) ∨
      (p.1 ∈ ball 0 r ∧ p.2=0)
    constructor
    · rintro ⟨hp,hlo,hhi⟩
      rcases lt_trichotomy p.2 0 with hneg | hzero | hpos
      · exact Or.inl (Or.inl ⟨hp,hlo,hneg⟩)
      · exact Or.inr ⟨hp,hzero⟩
      · exact Or.inl (Or.inr ⟨hp,hpos,hhi⟩)
    · rintro ((⟨hp,hlo,hneg⟩ | ⟨hp,hpos,hhi⟩) | ⟨hp,hzero⟩)
      · exact ⟨hp,hlo,lt_trans hneg hr⟩
      · exact ⟨hp,lt_trans (neg_neg_of_pos hr) hpos,hhi⟩
      · exact ⟨hp,by rw [hzero]; linarith,by rw [hzero]; exact hr⟩
  have hAin : A ⊆ K := by rw [hK]; exact fun _ h => Or.inl (Or.inl h)
  have hBin : B ⊆ K := by rw [hK]; exact fun _ h => Or.inl (Or.inr h)
  have hFin : F ⊆ K := by rw [hK]; exact fun _ h => Or.inr h
  have hzero : H (0,0)=z := by
    change chartPoint z G.axis 0 (G.height 0+0)=z
    simp only [G.height_zero,add_zero,chartPoint,Submodule.coe_zero,zero_smul]
  have hsmall : ∀ p ∈ K, H p ∈ ball z G.radius := by
    intro p hp
    have hu : ‖p.1‖<r := by simpa only [mem_ball,dist_zero_right] using hp.1
    have ht : |p.2|<r := abs_lt.mpr hp.2
    have hh : |G.height p.1|≤(M : ℝ)*‖p.1‖ := by
      have h := hG.norm_sub_le (p.1 : E d) 0
      simpa only [G.height_zero,sub_zero,Real.norm_eq_abs] using! h
    have hnorm : ‖H p-z‖≤(1+(M : ℝ))*‖p.1‖+|p.2| := by
      change ‖chartPoint z G.axis p.1 (G.height p.1+p.2)-z‖≤_
      rw [chartPoint_sub_center]
      calc
        _ ≤ ‖(p.1 : E d)‖+‖(G.height p.1+p.2) • G.axis‖ := norm_add_le _ _
        _ = ‖p.1‖+|G.height p.1+p.2| := by
          rw [norm_smul,Real.norm_eq_abs,G.axis_unit,mul_one]
          rfl
        _ ≤ ‖p.1‖+(|G.height p.1|+|p.2|) := add_le_add le_rfl (abs_add_le _ _)
        _ ≤ ‖p.1‖+((M : ℝ)*‖p.1‖+|p.2|) :=
          add_le_add le_rfl (add_le_add hh le_rfl)
        _ = _ := by ring
    have hstrict : (1+(M : ℝ))*‖p.1‖+|p.2|<((M : ℝ)+2)*r := by
      have h := mul_lt_mul_of_pos_left hu (by positivity : 0<1+(M : ℝ))
      linarith
    have hradius : ((M : ℝ)+2)*r=G.radius/2 := by
      dsimp only [r]
      field_simp [show (M : ℝ)+2≠0 by positivity]
      <;> ring
    rw [mem_ball,dist_eq_norm]
    exact (hnorm.trans_lt hstrict).trans (by rw [hradius]; linarith [G.radius_pos])
  have hcoords (p : tangentSubspace G.axis × ℝ) :
      inner ℝ G.axis (H p-z)-G.height (tangentPart G.axis (H p-z))=p.2 := by
    change inner ℝ G.axis (chartPoint z G.axis p.1 (G.height p.1+p.2)-z)-
      G.height (tangentPart G.axis (chartPoint z G.axis p.1 (G.height p.1+p.2)-z))=p.2
    rw [normalCoord_chartPoint z G.axis G.axis_unit,
      ← tangentProjection_coe G.axis G.axis_unit,tangentProjection_chartPoint]
    ring
  refine ⟨{
    neighborhood := H '' K
    insideSide := H '' A
    outsideSide := H '' B
    boundarySlice := H '' F
    neighborhood_open := H.isOpenMap K (isOpen_ball.prod isOpen_Ioo)
    center_mem := ?_
    center_boundary := ?_
    cover := by rw [hK,Set.image_union,Set.image_union]
    inside_preconnected := ((convex_ball (0 : tangentSubspace G.axis) r).prod
      (convex_Ioo (-r) 0)).isPreconnected.image H H.continuous.continuousOn
    outside_preconnected := ((convex_ball (0 : tangentSubspace G.axis) r).prod
      (convex_Ioo 0 r)).isPreconnected.image H H.continuous.continuousOn
    inside := ?_
    outside := ?_
    boundary := ?_ }⟩
  · exact ⟨(0,0),⟨mem_ball_self hr,by constructor <;> linarith⟩,hzero⟩
  · exact ⟨(0,0),⟨mem_ball_self hr,rfl⟩,hzero⟩
  · rintro y ⟨p,hp,rfl⟩
    apply (G.mem_iff (H p) (hsmall p (hAin hp))).mpr
    have h := hcoords p
    have ht : p.2<0 := hp.2.2
    linarith
  · rintro y ⟨p,hp,rfl⟩ hcl
    have hnot : H p ∉ (Ω : Set (E d)) := by
      intro hin
      have hmem := (G.mem_iff (H p) (hsmall p (hBin hp))).mp hin
      have h := hcoords p
      have ht : 0<p.2 := hp.2.1
      linarith
    have hf : H p ∈ frontier (Ω : Set (E d)) := by
      rw [Ω.isOpen.frontier_eq]
      exact ⟨hcl,hnot⟩
    have he := (G.frontier_iff_eq Ω.isOpen hG (hsmall p (hBin hp))).mp hf
    have h := hcoords p
    have ht : 0<p.2 := hp.2.1
    linarith
  · rintro y ⟨p,hp,rfl⟩
    apply (G.frontier_iff_eq Ω.isOpen hG (hsmall p (hFin hp))).mpr
    have h := hcoords p
    have ht : p.2=0 := hp.2
    linarith

end RitzPk.Completion.Geometry.Matched
