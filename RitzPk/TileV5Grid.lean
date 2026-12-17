import RitzPk.TileV5Double
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ}

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

open RitzMain.Analysis.ScaleSelection
open scoped Pointwise
variable {a b κ : ℝ}

def reduced (K : C) := simplicialComplexAffineImage K (dilate (m+2) (1/2))
  (smul_right_injective (E (m+2)) (by norm_num : (1/2:ℝ) ≠ 0))

theorem halve (h : bounds K a b κ) : bounds (reduced K) (a*(1/2)) (b*(1/2)) κ := by
  intro s hs hc
  obtain ⟨t,ht,rfl⟩ := (simplicialComplexAffineImage_mem_faces _ _ _ _).mp hs
  letI : DecidableEq V := fun _ _ => Classical.propDecidable _
  have hfi : Function.Injective (dilate (m+2) (1/2)) :=
    smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0)
  rw [card_image_of_injective _ hfi] at hc
  obtain ⟨ha,hb,hp,hr⟩ := h t ht hc
  let S := convexHull ℝ (t : Set V)
  have hn : S.Nonempty := by
    obtain ⟨x,hx⟩ := K.nonempty_of_mem_faces ht
    exact ⟨x,subset_convexHull ℝ _ hx⟩
  have hq : 0 < (1/2:ℝ) := by norm_num
  have he : convexHull ℝ (↑(t.image (dilate (m+2) (1/2))) : Set V) = (1/2:ℝ) • S :=
    convexHull_finset_affineImage _ _
  dsimp only
  rw [he,diam_smul_of_pos _ _ hq,physicalInradius_smul hn
    (t.finite_toSet.isCompact_convexHull ℝ).isBounded _ hq,
    mul_div_mul_left _ _ hq.ne']
  exact ⟨by rw [mul_comm a]; exact mul_le_mul_of_nonneg_left ha hq.le,
    by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left hb hq.le,mul_pos hq hp,hr⟩

theorem reduced_space (h : K.space = rectangle univ) : (reduced K).space = cube m 1 := by
  rw [reduced,simplicialComplexAffineImage_space,h]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    change 0 ≤ (1/2:ℝ)*y i ∧ (1/2:ℝ)*y i ≤ 1
    have hi := hy i
    simp at hi
    constructor <;> linarith
  intro hx
  refine ⟨(2:ℝ) • x,?_,?_⟩
  · intro i
    simp
    constructor <;> linarith [hx i]
  change (1/2:ℝ) • (2:ℝ) • x = _
  norm_num [smul_smul]

structure Hosts (K L : C) (r : ℝ) : Prop where
  embed : ∀ t ∈ K.faces, t.image (fun x => r • x) ∈ L.faces
  lift : ∀ t ∈ L.faces, ∀ x ∈ box (m+2), r • x ∈ t →
    ∃ u ∈ K.faces, t = u.image (fun y => r • y)

theorem half_hosts {P : C} (h : Hosts K L r) (hl : r ≤ 1) (hr : 0 < r)
    (he : preserves L P) : Hosts K (reduced P) (r * (1/2)) := by
  have eq : (fun a b : V => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq V) := Subsingleton.elim _ _
  constructor
  · intro t ht
    rw [reduced,simplicialComplexAffineImage_mem_faces]
    refine ⟨_,he.1 (h.embed t ht),?_⟩
    rw [eq,image_image]
    have hf : (dilate (m+2) (1/2)) ∘ (fun x : V => r • x) =
        fun x => (r*(1/2)) • x := by
      funext x
      change (1/2:ℝ) • r • x = _
      rw [smul_smul,mul_comm]
    rw [hf]
  intro t ht x hx hxt
  obtain ⟨u,hu,rfl⟩ := (simplicialComplexAffineImage_mem_faces _ _ _ _).mp ht
  rw [eq] at hxt ⊢
  obtain ⟨y,hy,hyx⟩ := mem_image.mp hxt
  change (1/2:ℝ) • y = _ at hyx
  rw [mul_comm,← smul_smul] at hyx
  have hxy := smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0) hyx
  subst y
  obtain ⟨v,hv,rfl⟩ := h.lift _ (he.2 u hu _ hy (box_scale hr hl _ hx)) x hx hy
  refine ⟨v,hv,?_⟩
  rw [image_image]
  congr 1
  funext z
  change (1/2:ℝ) • r • z = _
  rw [smul_smul,mul_comm]

theorem grid (hf : K.faces.Finite) (hs : K.space = cube m 1)
    (hb : bounds K a b κ) (n : ℕ) :
    ∃ L : C, L.faces.Finite ∧ L.space = cube m 1 ∧
      bounds L (a*dyadic n) (b*dyadic n) κ ∧ Hosts K L (dyadic n) := by
  induction n with
  | zero =>
    simp only [dyadic,pow_zero,mul_one]
    refine ⟨K,hf,hs,hb,fun t ht => by simpa,fun t ht _ _ _ => ⟨t,ht,by simp⟩⟩
  | succ n ih =>
    obtain ⟨L,hf,hs,hb,h⟩ := ih
    obtain ⟨P,hp,hs',hb',he⟩ := enlarge hf hs hb univ
    rw [show dyadic (n+1) = dyadic n * (1/2) by rw [dyadic,dyadic,pow_succ],
      ← mul_assoc,← mul_assoc]
    exact ⟨reduced P,simplicialComplexAffineImage_finite_faces _ _ _ hp,
      reduced_space hs',halve hb',half_hosts h (Completion.AffineInsertionScale.dyadic_le_one n)
        (dyadic_pos n) he⟩

end RitzPk.CornerV5.Placing
