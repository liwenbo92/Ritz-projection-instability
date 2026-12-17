import RitzPk.Completion.Geometry.RoughGauge
import RitzMain.Realization.CompactC2DefiningFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.FiniteAtlas
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (A : FiniteAtlas Ω)

abbrev Index := ↥A.centers

def direction (i : A.Index) : E d := (A.chart i.val i.property).axis

theorem direction_norm (i : A.Index) : ‖A.direction i‖ = 1 :=
  (A.chart i.val i.property).axis_unit

def weight (i : A.Index) : ContDiffBump i.val.val :=
  ⟨3*A.radius/16,A.radius/4,by linarith [A.radius_pos],by linarith [A.radius_pos]⟩

def term (i : A.Index) (x : E d) : E d := A.weight i x • A.direction i

def axisSum (s : Finset A.Index) (x : E d) : E d := ∑ i ∈ s, A.term i x

def vectorField (x : E d) : E d := A.axisSum Finset.univ x

/-- A nonzero coefficient confines the frozen base point to a quarter
of the actual chart radius. -/
theorem weight_support (i : A.Index) {x : E d} (h : A.weight i x ≠ 0) :
    dist x i.val.val < A.radius/4 := by
  exact lt_of_not_ge fun hx => h ((A.weight i).zero_of_le_dist hx)

theorem weight_plateau {x z : E d} (hz : z ∈ frontier (Ω : Set (E d)))
    (hx : dist x z ≤ A.radius/16) : ∃ i : A.Index, A.weight i x = 1 := by
  obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp (A.cover hz)
  refine ⟨⟨q,hq⟩,(A.weight ⟨q,hq⟩).one_of_mem_closedBall ?_⟩
  change dist x q.val ≤ 3*A.radius/16
  change dist z q.val < A.radius/8 at hzq
  linarith [dist_triangle x z q.val]

theorem weight_mass {x z : E d} (hz : z ∈ frontier (Ω : Set (E d)))
    (hx : dist x z ≤ A.radius/16) : 1 ≤ ∑ i : A.Index, A.weight i x := by
  obtain ⟨i,hi⟩ := A.weight_plateau hz hx
  exact hi.ge.trans (Finset.single_le_sum (f := fun j => A.weight j x)
    (fun j _ => (A.weight j).nonneg) (Finset.mem_univ i))

theorem term_bound (i : A.Index) (x : E d) : ‖A.term i x‖ ≤ 1 := by
  rw [term,norm_smul,A.direction_norm,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (A.weight i).nonneg]
  exact (A.weight i).le_one

def count : ℝ := (Fintype.card A.Index : ℝ)

theorem count_nonneg : 0 ≤ A.count := by unfold count; positivity

theorem axisSum_bound (s : Finset A.Index) (x : E d) : ‖A.axisSum s x‖ ≤ A.count := by
  calc
    ‖A.axisSum s x‖ ≤ ∑ i ∈ s, ‖A.term i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, (1:ℝ) := Finset.sum_le_sum (fun i _ => A.term_bound i x)
    _ = (s.card : ℝ) := by simp
    _ ≤ A.count := by unfold count; exact_mod_cast Finset.card_le_univ s

theorem term_smooth (i : A.Index) : ContDiff ℝ (↑(⊤ : ℕ∞)) (A.term i) := by
  have hw : ContDiff ℝ (↑(⊤ : ℕ∞)) (A.weight i : E d → ℝ) := (A.weight i).contDiff
  have hv : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : E d => A.direction i) := contDiff_const
  exact hw.smul hv

theorem term_compact (i : A.Index) : HasCompactSupport (A.term i) := by
  change HasCompactSupport (fun x => A.weight i x • (fun _ : E d => A.direction i) x)
  exact (A.weight i).hasCompactSupport.smul_right (f' := fun _ : E d => A.direction i)

theorem field_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) A.vectorField := by
  unfold vectorField axisSum
  exact ContDiff.sum (fun i _ => A.term_smooth i)

theorem field_compact : HasCompactSupport A.vectorField := by
  have hs := HasCompactSupport.finset_sum (s := Finset.univ)
    (f := A.term) (fun i _ => A.term_compact i)
  have h : (∑ i : A.Index, A.term i) = A.vectorField := by
    funext x
    simp only [vectorField,axisSum,Finset.sum_apply]
  exact h ▸ hs

theorem field_bounds : ∃ L : ℝ≥0, 1 ≤ (L:ℝ) ∧ LipschitzWith L A.vectorField ∧
    ∀ x, ‖A.vectorField x‖ ≤ (L:ℝ) := by
  have hc : ContDiff ℝ 1 A.vectorField := A.field_smooth.of_le (by simp)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport A.field_compact hc one_ne_zero
  let L : ℝ≥0 := ⟨(K:ℝ) + A.count + 1, by linarith [K.coe_nonneg,A.count_nonneg]⟩
  have h1 : 1 ≤ (L:ℝ) := by
    change 1 ≤ (K:ℝ) + A.count + 1
    linarith [K.coe_nonneg,A.count_nonneg]
  have hL : (K:ℝ) ≤ (L:ℝ) := by
    change (K:ℝ) ≤ (K:ℝ) + A.count + 1
    linarith [A.count_nonneg]
  have hN : A.count ≤ (L:ℝ) := by
    change A.count ≤ (K:ℝ) + A.count + 1
    linarith [K.coe_nonneg]
  refine ⟨L,h1,LipschitzWith.of_dist_le_mul ?_,fun x => (A.axisSum_bound Finset.univ x).trans hN⟩
  intro x y
  exact (hK.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hL dist_nonneg)

/-- The margin covers the initial perturbation and all partial sums.
The count depends only on the fixed finite atlas. -/
def margin : ℝ := (A.radius/64)/(A.count+1)

theorem margin_pos : 0 < A.margin := by
  exact div_pos (div_pos A.radius_pos (by norm_num)) (by linarith [A.count_nonneg])

theorem margin_eq : A.margin * A.count + A.margin = A.radius/64 := by
  calc
    A.margin * A.count + A.margin = A.margin * (A.count+1) := by ring
    _ = _ := div_mul_cancel₀ _ (show A.count+1 ≠ 0 from ne_of_gt (by linarith [A.count_nonneg]))

theorem margin_le : A.margin ≤ A.radius/64 := by
  linarith [A.margin_eq,mul_nonneg A.margin_pos.le A.count_nonneg]

theorem partial_near {x y : E d} (hy : dist y x ≤ A.margin)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ A.margin) (s : Finset A.Index) :
    dist (y + t • A.axisSum s x) x ≤ A.radius/64 := by
  have hd : dist (y + t • A.axisSum s x) y = t * ‖A.axisSum s x‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  calc
    _ ≤ dist (y + t • A.axisSum s x) y + dist y x := dist_triangle _ _ _
    _ ≤ A.margin * A.count + A.margin := by
      rw [hd]
      exact add_le_add (mul_le_mul ht' (A.axisSum_bound s x) (norm_nonneg _) A.margin_pos.le) hy
    _ = _ := A.margin_eq

end RitzPk.Completion.Geometry.P18.FiniteAtlas
