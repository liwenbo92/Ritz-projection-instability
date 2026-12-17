import RitzPk.PlaceV5Nodes
import Mathlib.Tactic
import RitzMain.Geometry.PhysicalSimilarityInradius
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

open scoped Pointwise

def bounds (K : C) (a b κ : ℝ) : Prop :=
  ∀ s ∈ K.faces, s.card = m+2+1 →
    let S := convexHull ℝ (s : Set V)
    a ≤ Metric.diam S ∧ Metric.diam S ≤ b ∧
    0 < physicalInradius S ∧ Metric.diam S / physicalInradius S ≤ κ

theorem finite_bounds (hf : K.faces.Finite) :
    ∃ a b κ, 0 < a ∧ 0 < b ∧ 0 < κ ∧ bounds K a b κ := by
  obtain ⟨p⟩ : Nonempty (AffineBasis (Fin (m+2+1)) ℝ V) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp)
  obtain ⟨κ,hκ,h⟩ := exists_finite_complex_full_face_shape_bound p _ hf
  let f := fun s : Finset V => Metric.diam (convexHull ℝ (s : Set V))
  obtain ⟨b,hb⟩ := (hf.image f).bddAbove
  obtain ⟨c,hc⟩ := (hf.image (fun s => (f s)⁻¹)).bddAbove
  refine ⟨(|c|+1)⁻¹,|b|+1,κ,by positivity,by positivity,hκ,?_⟩
  intro s hs he
  have hp : 0 < f s := full_face_physical_diam_pos p _ hs he
  have hl : (f s)⁻¹ ≤ |c|+1 := (hc ⟨s,hs,rfl⟩).trans (by linarith [le_abs_self c])
  exact ⟨(inv_le_comm₀ (by positivity) hp).mpr hl,
    (hb ⟨s,hs,rfl⟩).trans (by linarith [le_abs_self b]),h s hs he⟩

theorem inner_bounds (B : Block m) {a b κ : ℝ} (h : bounds B.complex a b κ) :
    bounds (innerBlock B) (a*(1/16)) (b*(1/16)) κ := by
  intro s hs hc
  obtain ⟨t,ht,rfl⟩ := (simplicialComplexAffineImage_mem_faces _ _ _ _).mp hs
  letI : DecidableEq V := fun _ _ => Classical.propDecidable _
  rw [card_image_of_injective _ (shrink_inj m)] at hc
  obtain ⟨ha,hb,hp,hr⟩ := h t ht hc
  let S := convexHull ℝ (t : Set V)
  have hn : S.Nonempty := by
    obtain ⟨x,hx⟩ := B.complex.nonempty_of_mem_faces ht
    exact ⟨x,subset_convexHull ℝ _ hx⟩
  have hq : 0 < (1/16:ℝ) := by norm_num
  have he : convexHull ℝ (↑(t.image (shrink m)) : Set V) = (1/16:ℝ) • S :=
    convexHull_finset_affineImage _ _
  dsimp only
  rw [he,diam_smul_of_pos _ _ hq,physicalInradius_smul hn
    (t.finite_toSet.isCompact_convexHull ℝ).isBounded _ hq,
    mul_div_mul_left _ _ hq.ne']
  exact ⟨by rw [mul_comm a]; exact mul_le_mul_of_nonneg_left ha hq.le,
    by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left hb hq.le,mul_pos hq hp,hr⟩

theorem stack_bounds (m : ℕ) (he : 0 < ε) (hu : ε ≤ 11/32) :
    ∃ a b κ, 0 < a ∧ 0 < b ∧ 0 < κ ∧ ∀ n,
      bounds (stack m he hu n).complex (a*(1/16)^n) b κ := by
  obtain ⟨a,b,k,ha,hb,hk,h⟩ := finite_bounds (plug m).finite_faces
  obtain ⟨u,v,l,hu',hv,hl,g⟩ := finite_bounds (mesh m he hu).finite_faces
  refine ⟨min a u,max b v,max k l,lt_min ha hu',lt_max_of_lt_left hb,lt_max_of_lt_left hk,?_⟩
  intro n
  induction n with
  | zero =>
    intro s hs hc
    obtain ⟨h1,h2,h3,h4⟩ := h s hs hc
    rw [pow_zero,mul_one]
    exact ⟨(min_le_left _ _).trans h1,h2.trans (le_max_left _ _),h3,h4.trans (le_max_left _ _)⟩
  | succ n ih =>
    intro s hs hc
    rw [pow_succ,← mul_assoc]
    rcases hs with hi|ho
    · obtain ⟨h1,h2,h3,h4⟩ := inner_bounds _ ih s hi hc
      exact ⟨h1,h2.trans (mul_le_of_le_one_right (le_max_of_le_left hb.le)
        (by norm_num)),h3,h4⟩
    obtain ⟨h1,h2,h3,h4⟩ := g s ho hc
    have hw : min a u * (1/16:ℝ)^n * (1/16) ≤ u := by
      rw [mul_assoc,← pow_succ]
      exact (mul_le_of_le_one_right (le_min ha.le hu'.le)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans (min_le_right _ _)
    exact ⟨hw.trans h1,h2.trans (le_max_right _ _),h3,h4.trans (le_max_right _ _)⟩

end RitzPk.CornerV5.Placing
