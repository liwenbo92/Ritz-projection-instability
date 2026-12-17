import RitzPk.FitV8Piecewise
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Completion.Geometry Completion.Geometry.Chamber
open Completion.Geometry.Transition (Mesh Cell)
open Set Metric
open scoped NNReal Classical
variable {d a b : ℕ} {K : Mesh d} {s t : Finset (Point d)}

def move (g : Point d → Point d) (x : Point d) := x + g x

variable {g : Point d → Point d}
theorem stretch (hg : LipschitzWith (1/2) g) (x y : Point d) :
    dist (move g x) (move g y) ≤ 2 * dist x y ∧ dist x y ≤ 2 * dist (move g x) (move g y) := by
  have h := hg.dist_le_mul x y
  rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,dist_eq_norm,dist_eq_norm] at h
  rw [move,move,dist_eq_norm,dist_eq_norm,show x + g x - (y + g y) = x-y + (g x-g y) by abel]
  constructor
  · linarith [norm_add_le (x-y) (g x-g y),norm_nonneg (x-y)]
  · linarith [norm_sub_le (x-y + (g x-g y)) (g x-g y),
      congrArg norm (add_sub_cancel_right (x-y) (g x-g y))]

theorem move_inj (hg : LipschitzWith (1/2) g) : Function.Injective (move g) := by
  intro x y h
  have hi := (stretch hg x y).2
  rw [h,dist_self,mul_zero] at hi
  exact dist_eq_zero.mp (le_antisymm hi dist_nonneg)

theorem move_onto (hg : LipschitzWith (1/2) g) : Function.Surjective (move g) := by
  intro y
  let T := fun x => y - g x
  have h : ContractingWith (1/2) T := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    simpa only [T,dist_sub_left] using hg.dist_le_mul u v
  let x := ContractingWith.fixedPoint T h
  have hx : y - g x = x := ContractingWith.fixedPoint_isFixedPt h
  exact ⟨x,(sub_eq_iff_eq_add.mp hx).symm⟩

theorem move_image (hg : LipschitzWith (1/2) g)
    (hz : ∀ x, x ∉ interior (P d) → g x = 0) :
    move g '' P d = P d := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    by_contra h
    have he : move g (move g y) = move g y :=
      add_eq_left.mpr (hz _ (fun h' => h (interior_subset h')))
    exact h ((move_inj hg he).symm ▸ hy)
  · intro hx
    obtain ⟨y,rfl⟩ := move_onto hg x
    refine ⟨y,?_,rfl⟩
    by_contra h
    have he : move g y = y := add_eq_left.mpr (hz _ (fun h' => h (interior_subset h')))
    exact h (he ▸ hx)

def OnCells (K : Mesh d) (g : Point d → Point d) : Prop :=
  ∀ s ∈ K.faces, ∃ A : Point d →ᵃ[ℝ] Point d, LipschitzWith (1/2) A ∧ EqOn g A (hull s)

theorem affine_image_aux {X : Type*} [AddCommGroup X] [Module ℝ X] [DecidableEq X]
    (s : Finset X) (f : X →ᵃ[ℝ] X) (hf : Function.Injective f)
    (hi : AffineIndependent ℝ ((↑) : s → X)) :
    convexHull ℝ (s.image f : Set X) = f '' convexHull ℝ (s : Set X) ∧
      AffineIndependent ℝ ((↑) : ↥(s.image f) → X) := by
  rw [Finset.coe_image,f.image_convexHull]
  refine ⟨rfl,(hi.map' f hf).range.mono ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨⟨x,hx⟩,rfl⟩

theorem OnCells.image (H : OnCells K g) (hs : s ∈ K.faces) :
    hull (s.image (move g)) = move g '' hull s ∧
      AffineIndependent ℝ ((↑) : ↥(s.image (move g)) → Point d) := by
  obtain ⟨A,hA,he⟩ := H s hs
  let B : Point d →ᵃ[ℝ] Point d := AffineMap.id ℝ (Point d) + A
  have hv : EqOn (move g) B (hull s) := fun x hx => congrArg (x + ·) (he hx)
  have hs' : s.image (move g) = s.image B := Finset.image_congr (fun _ hx =>
    hv (subset_convexHull ℝ _ hx))
  rw [hs',hv.image_eq]
  have hi : Function.Injective B := move_inj hA
  exact affine_image_aux s B hi (K.indep hs)

end RitzPk.FitV8.Step
