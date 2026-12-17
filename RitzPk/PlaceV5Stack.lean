import RitzPk.PlaceV5Glue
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

structure Block (m : ℕ) where
  complex : _root_.Geometry.SimplicialComplex ℝ (E (m+2))
  finite_faces : complex.faces.Finite
  cover : complex.space = roof m 1
  trace : Trace complex 1

def plug (m : ℕ) : Block m :=
  ⟨cap m 1,finite _ _,roof_span m zero_lt_one,cap_trace m zero_lt_one⟩

def shrink (m : ℕ) : E (m+2) →ᵃ[ℝ] E (m+2) :=
  ((1/16 : ℝ) • LinearMap.id (R:=ℝ)).toAffineMap

theorem shrink_inj (m : ℕ) : Function.Injective (shrink m) :=
  fun _ _ h => smul_right_injective _ (by norm_num : (1/16 : ℝ) ≠ 0) h

def innerBlock (B : Block m) :=
  simplicialComplexAffineImage B.complex (shrink m) (shrink_inj m)

theorem inner_cover (B : Block m) : (innerBlock B).space = roof m (1/16) := by
  rw [innerBlock,simplicialComplexAffineImage_space,B.cover]
  ext x
  constructor
  · rintro ⟨y,⟨hy,ht⟩,rfl⟩
    change (1/16:ℝ) • y ∈ roof m _
    exact ⟨fun i => mul_nonneg (by norm_num : (0:ℝ)≤1/16) (hy i),
      by rw [scale_height]; linarith⟩
  rintro ⟨hx,ht⟩
  refine ⟨(16:ℝ) • x,⟨fun i => mul_nonneg (by norm_num : (0:ℝ)≤16) (hx i),
    by rw [scale_height]; linarith⟩,?_⟩
  change (1/16:ℝ) • (16:ℝ) • x = x
  norm_num [smul_smul]

theorem inner_trace (B : Block m) : Trace (innerBlock B) (1/16) := by
  have hv : (innerBlock B).vertices = shrink m '' B.complex.vertices :=
    simplicialComplexAffineImage_vertices _ _ _
  constructor
  · rw [hv]
    exact ⟨top m,by simpa using B.trace.center,rfl⟩
  rw [hv]
  rintro _ ⟨x,hx,rfl⟩ ht
  change height ((1/16:ℝ) • x) = _ at ht
  rw [scale_height] at ht
  rcases B.trace.ends x hx (by linarith) with h|⟨i,h⟩
  · rw [h,one_smul]
    exact Or.inl rfl
  refine Or.inr ⟨i,?_⟩
  rw [h]
  change (1/16:ℝ) • axis 1 i = axis _ i
  ext j
  simp [axis]

theorem block_cross (B : Block m) (he : 0 < ε) (hu : ε ≤ 11/32) :
    ∀ s ∈ (innerBlock B).faces, ∀ t ∈ (layer m ε).faces,
      convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) =
        convexHull ℝ ((s : Set V) ∩ (t : Set V)) :=
  match_ends (by norm_num : (0:ℝ)<1/16) (inner_trace B) (layer_trace m he false)
    (fun z h => (show z ∈ roof m (1/16) by rwa [← inner_cover B]).2)
    (fun z h => (show z ∈ band m by rwa [← layer_space m he.le hu]).2.1)

def append (B : Block m) (he : 0 < ε) (hu : ε ≤ 11/32) : Block m where
  complex := compatibleUnionComplex (innerBlock B) (layer m ε) (block_cross B he hu)
  finite_faces := compatibleUnionComplex_finite_faces _ _ _
    (simplicialComplexAffineImage_finite_faces _ _ _ B.finite_faces) (finite _ _)
  cover := by
    rw [compatibleUnionComplex_space,inner_cover,layer_space m he.le hu]
    ext x
    constructor
    · rintro (⟨hx,ht⟩|⟨hx,_,ht⟩)
      · exact ⟨hx,by linarith⟩
      exact ⟨hx,ht⟩
    rintro ⟨hx,ht⟩
    rcases le_total (height x) (1/16) with h|h
    · exact Or.inl ⟨hx,h⟩
    exact Or.inr ⟨hx,h,ht⟩
  trace := by
    have hl : Trace (layer m ε) 1 := layer_trace m he true
    refine ⟨Or.inr hl.center,?_⟩
    intro x hx ht
    rcases hx with h|h
    · have hh : x ∈ (innerBlock B).space :=
        _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
          ⟨{x},h,subset_convexHull ℝ _ (mem_singleton_self _)⟩
      rw [inner_cover] at hh
      linarith [hh.2]
    exact hl.ends x h ht

def stack (m : ℕ) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32) : ℕ → Block m
  | 0 => plug m
  | n+1 => append (stack m he hu n) he hu

end RitzPk.CornerV5.Placing
