import RitzPk.PresentationExpressions

/-!
# The inverse labels of a piecewise-affine embedding of a boundary

An expression need only be invertible on the carrier. Its inverse label
graphs are finite unions of finite convex hulls, including at creases.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open LabelExtension AffineExpressions

theorem poly_union {S T : Set (E d)} {f : E d → ℝ}
    (hs : Polyhedral S f) (ht : Polyhedral T f) : Polyhedral (S ∪ T) f := by
  obtain ⟨a,ha,he,hu⟩ := hs
  obtain ⟨b,hb,hf,hv⟩ := ht
  refine ⟨a ∪ b,ha.union hb,?_,fun t h => h.elim (hu t) (hv t)⟩
  rw [image_union,he,hf,sUnion_union]

theorem poly_face {p : Family N d} {f : E d → ℝ} {i : Fin N} {σ : Finset (Fin N)}
    (he : ∀ z ∈ face σ, f (val p z) = z i) :
    Polyhedral (val p '' face σ) f := by
  have hp : ∃ V : Finset (E N), convexHull ℝ (V : Set (E N)) = face σ :=
    ⟨σ.image vertex,by rw [Finset.coe_image,face_hull]⟩
  obtain ⟨C,hC,hcov,hcells,_,hpiece,_⟩ := simultaneous_partition p ∅ hp
  apply polyhedral_image _ _ C hC hcov.symm
  intro S hS
  refine ⟨(hcells S hS).2.2.2,?_,?_⟩
  · choose a _ ha using hpiece S hS
    refine ⟨pack a,?_⟩
    intro x hx
    ext j
    exact ha j x hx
  · refine ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) i).toLinearMap.toAffineMap,?_⟩
    intro x hx
    exact he x (hcov.subset (mem_sUnion_of_mem hx hS))

theorem poly_carrier {p : Family N d} {f : E d → ℝ} {i : Fin N} {K : Finset (Finset (Fin N))}
    (he : ∀ z ∈ carrier K, f (val p z) = z i) :
    Polyhedral (val p '' carrier K) f := by
  induction K using Finset.induction_on with
  | empty => exact ⟨∅,finite_empty,by simp [carrier],by simp⟩
  | @insert σ K _ ih =>
    have h : carrier (insert σ K) = face σ ∪ carrier K := by simp [carrier]
    rw [h] at he ⊢
    rw [image_union]
    exact poly_union (poly_face (fun z hz => he z (Or.inl hz))) (ih fun z hz => he z (Or.inr hz))

def UnitExtension (d : ℕ) (C : ℝ≥0) : Prop :=
  ∀ (S : Set (E d)) (f : E d → ℝ) (L : ℝ≥0), Polyhedral S f → LipschitzOnWith L f S →
    MapsTo f S (Icc 0 1) → ∃ a : Expr (E d), EqOn a.eval f S ∧ LipschitzWith (C*L) a.eval ∧
      ∀ x, a.eval x ∈ Icc 0 1

theorem inverse_labels {p : Family N d} {K : Finset (Finset (Fin N))} {C L : ℝ≥0}
    (extend : UnitExtension d C)
    (h : ∀ x ∈ carrier K, ∀ y ∈ carrier K, dist x y ≤ L * dist (val p x) (val p y)) :
    ∃ a : Family d N, LeftInvOn (val a) (val p) (carrier K) ∧
      LipschitzWith (N * (C*L)) (val a) ∧ ∀ x, val a x ∈ cube N := by
  have hi : InjOn (val p) (carrier K) := by
    intro x hx y hy he
    have ht := h x hx y hy
    rw [he,dist_self,mul_zero] at ht
    exact dist_le_zero.mp ht
  let g := Function.invFunOn (val p) (carrier K)
  have hg : LeftInvOn g (val p) (carrier K) := hi.leftInvOn_invFunOn
  let S := val p '' carrier K
  have aux (i : Fin N) : ∃ a : Expr (E d), EqOn a.eval (fun z => g z i) S ∧
      LipschitzWith (C*L) a.eval ∧ ∀ x, a.eval x ∈ Icc 0 1 := by
    apply extend
    · exact poly_carrier (i := i) (fun x hx => by rw [hg hx])
    · apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      simp only [hg hx,hg hy]
      exact (PiLp.dist_apply_le x y i).trans (h x hx y hy)
    · rintro _ ⟨x,hx,rfl⟩
      simpa only [hg hx] using carrier_cube K hx i
  choose a ha hl hu using aux
  refine ⟨a,?_,?_,fun x i => hu i x⟩
  · intro x hx
    ext i
    exact (ha i (mem_image_of_mem (val p) hx)).trans (congrArg (fun z : E N => z i) (hg hx))
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_mul,NNReal.coe_natCast,mul_assoc] using
      dist_coords (val a x) (val a y) (fun i => (hl i).dist_le_mul x y)

end RitzPk.Presentation
