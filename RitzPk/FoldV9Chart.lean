import RitzPk.PlainV9Main
import RitzPk.Completion.Public.QualitativeR64Assembly
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

theorem inverse (b : AffineBasis (Fin (d+1)) ℝ (E d)) (v : (Fin (d+1)) → (E d × ℝ))
    (hi : AffineIndependent ℝ v) :
    ∃ B : (E d × ℝ) →ᵃ[ℝ] E d, Function.LeftInverse B (nodal b v) := by
  let A := nodal b v
  have hinj : Function.Injective A := by
    have ha : A ∘ b = v := funext (nodal_vertex _ _)
    intro x y h
    have e : (fun i => b.coord i x) = fun i => b.coord i y := by
      apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).mp hi _ _
        (b.sum_coord_apply_eq_one x) (b.sum_coord_apply_eq_one y)
      rw [← ha,← Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one x),
        ← Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one y),
        b.affineCombination_coord_eq_self,b.affineCombination_coord_eq_self]
      exact h
    exact (b.affineCombination_coord_eq_self x).symm.trans
      ((congrArg (Finset.univ.affineCombination ℝ b) e).trans (b.affineCombination_coord_eq_self y))
  obtain ⟨L,hL⟩ := A.linear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (A.linear_injective_iff.mpr hinj))
  let B : (E d × ℝ) →ᵃ[ℝ] E d := {
    toFun := fun x => L (x - A 0)
    linear := L
    map_vadd' := by intros; simp [add_sub_assoc] }
  refine ⟨B,fun x => ?_⟩
  change L (A x - A 0) = x
  have e : A x = A.linear x + A 0 := by simpa using A.map_vadd (0:E d) x
  rw [e,add_sub_cancel_right,← LinearMap.comp_apply,hL]
  rfl

structure Chart (G : (E d × ℝ) → E d) (S : Set (E d × ℝ)) where
  T : Tile d
  control : Controlled T
  A : E d →ᵃ[ℝ] (E d × ℝ)
  B : (E d × ℝ) →ᵃ[ℝ] E d
  left : Function.LeftInverse B A
  vertices : range (A ∘ T.basis) = S
  agrees : EqOn T.T.forward (G ∘ A) T.T.refCell

variable {G : (E d × ℝ) → E d} {S U : Set (E d × ℝ)}
namespace Chart
variable (X : Chart G S)

theorem full : X.A '' X.T.T.refCell = convexHull ℝ S := by
  rw [← X.T.hull,AffineMap.image_convexHull,← range_comp,X.vertices]

theorem cell : X.T.T.cell = G '' convexHull ℝ S := by
  rw [← X.full,image_image,← show X.T.T.forward '' X.T.T.refCell =
    X.T.T.cell from by simpa [Tile.face,Tile.ref,X.T.hull] using X.T.full]
  exact Set.image_congr X.agrees

theorem make {ι : Type} [Fintype ι] (v : ι → (E d × ℝ)) (hi : AffineIndependent ℝ v)
    (hc : Fintype.card ι = d+1) (he : S = range v)
    {C : ℝ} (hp : 0 < C)
    (h : ∀ x ∈ convexHull ℝ S, ∀ y ∈ convexHull ℝ S,
      dist (G x) (G y) ≤ C*dist x y ∧ dist x y ≤ C*dist (G x) (G y)) :
    Nonempty (Chart G S) := by
  let e : (Fin (d+1)) ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  let b := FixedGrid.canonicalBasis d
  let A := nodal b (v ∘ e)
  obtain ⟨B,hB⟩ := inverse b _ (hi.comp_embedding e.toEmbedding)
  have hA : range (A ∘ b) = S := by
    rw [show A ∘ b = v ∘ e from funext (nodal_vertex _ _), he, e.surjective.range_comp]
  have hm : A '' convexHull ℝ (range b) = convexHull ℝ S := by
    rw [AffineMap.image_convexHull,← range_comp,hA]
  have ht : MapsTo A (convexHull ℝ (range b)) (convexHull ℝ S) :=
    fun x hx => hm ▸ mem_image_of_mem A hx
  obtain ⟨L,hL⟩ := A.lipschitzWith_of_finiteDimensional
  obtain ⟨K,hK⟩ := B.lipschitzWith_of_finiteDimensional
  have hl : LipschitzOnWith (⟨C,hp.le⟩ * L) (G ∘ A) (convexHull ℝ (range b)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [NNReal.coe_mul,mul_assoc]
    exact (h _ (ht hx) _ (ht hy)).1.trans (mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) hp.le)
  let k := 1/(((K:ℝ)+1)*C)
  have hk : 0 < k := by unfold k; positivity
  have low : ∀ x ∈ convexHull ℝ (range b), ∀ y ∈ convexHull ℝ (range b),
      k * dist x y ≤ dist ((G ∘ A) x) ((G ∘ A) y) := by
    intro x hx y hy
    have ha := hK.dist_le_mul (A x) (A y)
    rw [show B (A x) = x from hB x, show B (A y) = y from hB y] at ha
    unfold k
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),
      mul_comm (dist _ _),mul_assoc]
    exact ha.trans (mul_le_mul (by linarith) (h _ (ht hx) _ (ht hy)).2 dist_nonneg (by positivity))
  exact ⟨⟨Tile.parametric b _ hl hk low,controlled _ (Tile.parametric_inverse_lipschitz b _ hl hk low),
    A,B,hB,hA,fun _ _ => rfl⟩⟩
end Chart
end RitzPk.FitV9.Tube.Fold
end
