import RitzPk.TileV5Mirror
import Mathlib.Tactic
import RitzPk.PlaceV5Metrics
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

variable {a b κ : ℝ}
theorem mirror_bounds (i : D) (hb : bounds K a b κ) :
    bounds (flipped K i) a b κ := by
  intro s hs hc
  obtain ⟨t,ht,rfl⟩ := (simplicialComplexAffineImage_mem_faces _ _ _ _).mp hs
  letI : DecidableEq V := fun _ _ => Classical.propDecidable _
  rw [card_image_of_injective _ (twice i).injective] at hc
  dsimp only
  rw [convexHull_finset_affineImage]
  let S := convexHull ℝ (t : Set V)
  rw [show reflect i '' S = mirror i '' S from rfl,
    (mirror i).diam_image,physicalInradius_image_isometryEquiv]
  exact hb t ht hc

def rectangle (s : Finset D) : Set V :=
  {x | ∀ j, 0 ≤ x j ∧ x j ≤ if j ∈ s then 2 else 1}

theorem rectangle_add (s : Finset D) (i : D) (hi : i ∉ s) :
    rectangle s ∪ reflect i '' rectangle s = rectangle (insert i s) := by
  ext x
  constructor
  · rintro (hx|⟨y,hy,rfl⟩) j
    · have h := hx j
      by_cases he : j = i
      · subst j; simp [hi] at h; simp; exact ⟨h.1,by linarith⟩
      simpa [he] using h
    have h := hy j
    by_cases he : j = i
    · subst j; simp [hi] at h; simp [reflect_eq]; constructor <;> linarith
    simpa [reflect_eq,he] using h
  intro hx
  by_cases h : x i ≤ 1
  · left
    intro j
    by_cases he : j = i
    · subst j; exact ⟨(hx i).1,by simpa [hi]⟩
    simpa [he] using hx j
  refine Or.inr ⟨reflect i x,?_,twice i x⟩
  intro j
  by_cases he : j = i
  · subst j
    have hh := hx i
    simp at hh
    simp [reflect_eq,hi]
    constructor <;> linarith
  simpa [he,reflect_eq] using hx j

def preserves (K L : C) : Prop := K ≤ L ∧
  ∀ s ∈ L.faces, ∀ x ∈ s, x ∈ box (m+2) → s ∈ K.faces

theorem enlarge (hf : K.faces.Finite) (hs : K.space = cube m 1)
    (hb : bounds K a b κ) (s : Finset D) :
    ∃ L : C, L.faces.Finite ∧ L.space = rectangle s ∧
      bounds L a b κ ∧ preserves K L := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨K,hf,?_,hb,le_refl _,fun s h _ _ _ => h⟩
    rw [hs]
    simp [cube,rectangle]
  | @insert i s hi ih =>
    obtain ⟨L,hf,hs,hb,hk,he⟩ := ih
    have h : ∀ x ∈ L.space, x i ≤ 1 := by
      rw [hs]
      exact fun x hx => by simpa [hi] using (hx i).2
    let X := compatibleUnionComplex L (flipped L i) (mirror_cross i h)
    refine ⟨X,hf.union (simplicialComplexAffineImage_finite_faces _ _ _ hf),?_,?_,
      fun t ht => Or.inl (hk ht),?_⟩
    · rw [show X.space = _ from compatibleUnionComplex_space _ _ _,flipped,
        simplicialComplexAffineImage_space,hs,rectangle_add s i hi]
    · rintro t (ht|ht) hc
      · exact hb t ht hc
      exact mirror_bounds i hb t ht hc
    intro t ht x hx hx'
    rcases ht with ht|ht
    · exact he t ht x hx hx'
    have hxv : x ∈ (flipped L i).space :=
      _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨t,ht,subset_convexHull ℝ _ hx⟩
    rw [flipped,simplicialComplexAffineImage_space] at hxv
    obtain ⟨z,hz,rfl⟩ := hxv
    have hu := (hx' i).2
    simp [reflect_eq] at hu
    linarith [h z hz]

end RitzPk.CornerV5.Placing
