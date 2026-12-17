import RitzPk.Completion.Public.LipschitzAnnularSheets

/-! Small perturbation from local estimates and matching two-sided traces.
Interiors are exhausted by finite stacks. No paths inside the target,
local finiteness on its frontier or global gradient estimate are inputs. -/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev Set Metric
open RitzPk.Completion.Geometry
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {m : ℕ} {C : ℝ}

structure Prescription (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (C : ℝ) where
  tail : Tail P Q m C
  value : ℕ → E d → E d
  trace : ∀ n, EqOn (value n) (value (n+1)) (frontier (domain P Q m n))
  index : ℕ → Type
  finite : ∀ n, Finite (index n)
  cell : ∀ n, index n → Set (E d)
  closed : ∀ n i, IsClosed (cell n i)
  cover : ∀ n, slab P Q m n = ⋃ i, cell n i
  size : ∀ n i x, x ∈ cell n i → dist (value n x) x ≤ infDist x (Ω : Set (E d))ᶜ / 4
  lip : ∀ n i, LipschitzOnWith (1/2 : ℝ≥0) (fun x => value n x - x) (cell n i)

namespace Prescription
variable (A : Prescription P Q m C)

def error (x : E d) : E d :=
  if h : ∃ n, x ∈ slab P Q m n then A.value h.choose x - x else 0

theorem compatible {x : E d} {i j : ℕ} (hi : x ∈ slab P Q m i)
    (hj : x ∈ slab P Q m j) : A.value i x = A.value j x := by
  rcases lt_trichotomy i j with h|rfl|h
  · obtain ⟨rfl,hf⟩ := A.tail.overlap hi hj h
    exact A.trace i hf
  · rfl
  · obtain ⟨rfl,hf⟩ := A.tail.overlap hj hi h
    exact (A.trace j hf).symm

theorem on_slab {n : ℕ} {x : E d} (hx : x ∈ slab P Q m n) :
    A.error x = A.value n x - x := by
  let h : ∃ i, x ∈ slab P Q m i := ⟨n,hx⟩
  rw [error,dif_pos h,A.compatible h.choose_spec hx]

theorem outside {x : E d} (hx : x ∉ (Ω : Set (E d))) : A.error x = 0 := by
  have h : ¬ ∃ i, x ∈ slab P Q m i :=
    fun ⟨i,hi⟩ => hx (A.tail.inside i (Tail.outer P Q m i hi))
  rw [error,dif_neg h]

theorem small_off (x z : E d) (hz : z ∉ (Ω : Set (E d))) :
    ‖A.error x‖ ≤ dist x z / 4 := by
  by_cases hx : x ∈ (Ω : Set (E d))
  · obtain ⟨n,hn⟩ := A.tail.locate hx
    rw [A.on_slab hn,← dist_eq_norm]
    rw [A.cover n] at hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    exact (A.size n i x hi).trans (div_le_div_of_nonneg_right
      (infDist_le_dist_of_mem (show z ∈ (Ω : Set (E d))ᶜ from hz)) (by norm_num))
  · rw [A.outside hx,norm_zero]
    positivity

theorem on_segment {x y : E d} (hs : segment ℝ x y ⊆ (Ω : Set (E d))) :
    dist (A.error x) (A.error y) ≤ ((1/2 : ℝ≥0) : ℝ) * dist x y := by
  have hc : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  obtain ⟨n,hn⟩ := A.tail.exhaust hc hs
  let I := Σ j : Fin (n+1), A.index j.val
  let U : I → Set (E d) := fun a => A.cell a.1 a.2
  letI : ∀ j : Fin (n+1), Finite (A.index j.val) := fun j => A.finite j.val
  have hcover : segment ℝ x y ⊆ ⋃ a, U a := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (A.tail.finite_cover n (subset_closure (hn hz)))
    rw [A.cover] at hj
    obtain ⟨i,hi⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j,i⟩,hi⟩
  have hl (a : I) : LipschitzOnWith (1/2 : ℝ≥0) A.error (U a) := by
    have hsub : U a ⊆ slab P Q m a.1 := by
      rw [A.cover]; exact subset_iUnion _ a.2
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [A.on_slab (hsub hp),A.on_slab (hsub hq)]
    exact (A.lip a.1 a.2).dist_le_mul p hp q hq
  have h := Prism.lipschitzOnWith_of_convex_closed_cover U A.error
    (convex_segment (𝕜 := ℝ) x y) (fun a => A.closed a.1 a.2) hcover hl
  exact h.dist_le_mul x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)

theorem small : LipschitzWith (1/2 : ℝ≥0) A.error := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hs : segment ℝ x y ⊆ (Ω : Set (E d))
  · exact A.on_segment hs
  obtain ⟨z,hz,hout⟩ := Set.not_subset.mp hs
  have hx : dist x z ≤ dist x y := by
    simpa only [dist_eq_norm,norm_sub_rev] using norm_sub_le_of_mem_segment hz
  have hy : dist y z ≤ dist x y := by
    rw [segment_symm] at hz
    simpa only [dist_eq_norm,norm_sub_rev] using norm_sub_le_of_mem_segment hz
  rw [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply (norm_sub_le _ _).trans
  linarith only [A.small_off x z hout,A.small_off y z hout,hx,hy]

def change : RegularChange Ω where
  displacement := A.error
  small := A.small
  outside := fun _ h => A.outside h

theorem changes (hd : 2 ≤ d) {n : ℕ} {x : E d} (hx : x ∈ slab P Q m n) :
    A.change.home hd x = A.value n x := by
  rw [RegularChange.home_apply]
  change x + A.error x = _
  rw [A.on_slab hx]; abel

end Prescription
end RitzPk.Completion.Public.Annular
