import RitzPk.Completion.Geometry.ChartStripVolume
import RitzPk.Completion.Geometry.P18FiniteAtlas
import RitzPk.Completion.Core.CoordinateNecessityMeasure

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open scoped Classical Topology NNReal ENNReal
variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

def LinearLayerVolume (Ω : TopologicalSpace.Opens (E d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 < H → ∀ S : Set (E d),
    S ⊆ closure (Ω : Set (E d)) →
    (∀ x ∈ S, ∃ z ∈ frontier (Ω : Set (E d)), dist x z ≤ H) →
    (volume S).toReal ≤ C * H

namespace P18

private theorem finite_cover_bound {ι : Type*} [Fintype ι] (U : ι → Set (E d))
    (hfin : ∀ i, volume (U i) ≠ ⊤) {S : Set (E d)} (hs : S ⊆ ⋃ i, U i) :
    (volume S).toReal ≤ ∑ i, (volume (U i)).toReal := by
  have hf (s : Finset ι) : (∑ i ∈ s, volume (U i)) ≠ ⊤ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ENNReal.add_ne_top.mpr ⟨hfin i,ih⟩
  have hb : volume (⋃ i, U i) ≤ ∑ i, volume (U i) := by
    have hsum : volume (⋃ i, U i) ≤ ∑' i, volume (U i) := measure_iUnion_le U
    simpa only [tsum_fintype] using hsum
  have h := ENNReal.toReal_mono (hf Finset.univ) ((measure_mono hs).trans hb)
  rwa [ENNReal.toReal_sum (fun i _ => hfin i)] at h

theorem FiniteAtlas.layer_volume (A : FiniteAtlas D)
    (hD : Bornology.IsBounded (D : Set (E d))) : LinearLayerVolume D := by
  let R := A.radius+1
  let W := (A.slope:ℝ)+1
  have hR : 0 < R := add_pos A.radius_pos one_pos
  have hW : 0 < W := add_pos_of_nonneg_of_pos A.slope.coe_nonneg one_pos
  let G := fun i : ↥A.centers => A.chart i.val i.property
  choose C hC hstrip using fun i : ↥A.centers =>
    chart_strip_volume (G i) (A.chart_lipschitz i.val i.property) W R hW hR
  let V := (volume (closure (D : Set (E d)))).toReal
  let K := ∑ i, C i
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨V+K+1,by linarith,?_⟩
  intro H hH S hs hw
  by_cases h : H ≤ 1
  · let U := fun i : ↥A.centers => {x : E d |
      dist x (i.val : E d) ≤ R ∧ |chartDefect (G i) x| ≤ W*H}
    have hfin (i : ↥A.centers) : volume (U i) ≠ ⊤ := by
      have ht : U i ⊆ closedBall (i.val : E d) R := fun _ hx => mem_closedBall.mpr hx.1
      exact (isBounded_closedBall.subset ht).measure_lt_top.ne
    have hcover : S ⊆ ⋃ i, U i := by
      intro x hx
      obtain ⟨z,hz,hd⟩ := hw x hx
      obtain ⟨w,hw',hz'⟩ := mem_iUnion₂.mp (A.cover hz)
      let i : ↥A.centers := ⟨w,hw'⟩
      have hn := mem_ball.mp hz'
      have hzG : z ∈ ball (i.val : E d) (G i).radius := by
        change z ∈ ball (w : E d) (A.chart w hw').radius
        rw [A.chart_radius]
        exact mem_ball.mpr (by linarith only [hn,A.radius_pos])
      have hz0 := chartDefect_frontier (G i) (A.chart_lipschitz w hw') hz hzG
      have hh := (chartDefect_lipschitz (G i) (A.chart_lipschitz w hw')).dist_le_mul x z
      rw [hz0,Real.dist_eq,sub_zero,NNReal.coe_add,NNReal.coe_one] at hh
      refine mem_iUnion.mpr ⟨i,?_,hh.trans (mul_le_mul_of_nonneg_left hd hW.le)⟩
      change dist x (w : E d) ≤ A.radius+1
      linarith only [dist_triangle x z (w : E d),hn,hd,h,A.radius_pos]
    refine (finite_cover_bound U hfin hcover).trans ?_
    calc
      _ ≤ ∑ i, C i * H := Finset.sum_le_sum (fun i _ => hstrip i H hH h)
      _ = K*H := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hH.le
  · have hvol : (volume S).toReal ≤ V :=
      ENNReal.toReal_mono hD.isCompact_closure.measure_lt_top.ne (measure_mono hs)
    exact hvol.trans ((le_mul_of_one_le_right hV (le_of_not_ge h)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hH.le))

theorem linear_volume_of_lipschitz (hd : 0 < d) (hD : Bornology.IsBounded (D : Set (E d)))
    (hne : (D : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (D : Set (E d))) : LinearLayerVolume D := by
  obtain ⟨A⟩ := finiteAtlas_exists hd hD hne hLip
  exact A.layer_volume hD

end P18

/-- The given map is used only on the closed source domain. -/
theorem LinearLayerVolume.image (h : LinearLayerVolume D)
    (hD : Bornology.IsBounded (D : Set (E d)))
    (f : E d → E d) (L : ℝ) (hL : 0 < L)
    (hon : closure (Ω : Set (E d)) ⊆ f '' closure (D : Set (E d)))
    (hb : f '' frontier (D : Set (E d)) = frontier (Ω : Set (E d)))
    (hlip : ∀ x ∈ closure (D : Set (E d)), ∀ y ∈ closure (D : Set (E d)),
      dist x y/L ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L*dist x y) :
    LinearLayerVolume Ω := by
  obtain ⟨C,hC,hvol⟩ := h
  let K : ℝ≥0 := ⟨L,hL.le⟩
  refine ⟨L^d*C*L,by positivity,?_⟩
  intro H hH S hs hw
  let U := closure (D : Set (E d)) ∩ f ⁻¹' S
  have hU : U ⊆ closure (D : Set (E d)) := inter_subset_left
  have hnear (x : E d) (hx : x ∈ U) :
      ∃ y ∈ frontier (D : Set (E d)), dist x y ≤ H*L := by
    obtain ⟨z,hz,hxz⟩ := hw (f x) hx.2
    rw [← hb] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨y,hy,(div_le_iff₀ hL).mp
      ((hlip _ hx.1 _ (frontier_subset_closure hy)).1.trans hxz)⟩
  have hs' : S ⊆ f '' U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hon (hs hy)
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have hK : LipschitzOnWith K f U :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => (hlip x hx.1 y hy.1).2
  have hv : volume U ≠ ⊤ := (hD.closure.subset hU).measure_lt_top.ne
  have ht := (measure_mono hs').trans (CoordinateNecessity.lipschitzOn_volume_image_le hK)
  have hfinite : (K:ℝ≥0∞)^d * volume U ≠ ⊤ := ENNReal.mul_ne_top (by simp) hv
  have ht' := ENNReal.toReal_mono hfinite ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal] at ht'
  change (volume S).toReal ≤ L^d * (volume U).toReal at ht'
  exact ht'.trans ((mul_le_mul_of_nonneg_left (hvol _ (mul_pos hH hL) U hU hnear)
    (pow_nonneg hL.le d)).trans_eq (by ring))

end RitzPk.Completion.Geometry
