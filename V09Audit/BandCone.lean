import V09Audit.BandExpansion
import V09Audit.ResidualSpace
import V09Audit.ConformingResidual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 200000
namespace RitzPk.Completion.Planar.Material
open Set RitzPk.PlanarGeometry RitzPk.BandPerturb
variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def diagonal {X : Type*} [AddCommGroup X] [Module ℝ X] (S : RealAction X) : X → ℝ :=
  fun x => S x x

private theorem recover {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A B : RealAction X} (ha : actionSymmetric A) (hb : actionSymmetric B)
    (h : diagonal A = diagonal B) : A = B := by
  ext x y
  have e := congrFun h (x+y)
  simp only [diagonal,map_add,LinearMap.add_apply,ha y x,hb y x] at e
  have hx : A x x = B x x := congrFun h x
  have hy : A y y = B y y := congrFun h y
  linarith

variable (hk : 0 < k) (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)

def attained (hk : 0 < k) (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (S : RealAction (PlanarState k alpha)) (hS : actionPSD S) (δ C : ℝ)
    (x : PlanarState k alpha) (v : PlanarState k alpha × ℝ) : Prop :=
  let W := admissible k alpha p
  let hW : ∀ r : W, Residual r.val := fun r => r.property.1
  letI := residualAdd W
  letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := normalCore hk hp W hW)
  letI := InnerProductSpace.ofCore (normalCore hk hp W hW).toCore
  expansion hk hsg W.subtype (liftSides k alpha p) S hS δ C x v

/-- Any compact subset of the PSD cone, with the topology of pointwise
evaluation of quadratic values. No lower eigenvalue bound is imposed. -/
theorem cone (K : Set (RealAction (PlanarState k alpha)))
    (hK : IsCompact (diagonal '' K)) (hs : ∀ S ∈ K, actionSymmetric S)
    (hn : ∀ S ∈ K, actionPSD S) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ S, ∀ h : S ∈ K, ∀ x : PlanarState k alpha,
      ∃ v, attained hk hp hsg S (hn S h) δ C x v := by
  let W := admissible k alpha p
  have hW : ∀ r : W, Residual r.val := fun r => r.property.1
  letI := residualAdd W
  letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := normalCore hk hp W hW)
  letI : FiniteDimensional ℝ W := FiniteDimensional.of_injective (V := ↥W) (V₂ := TenControl k) W.subtype (Submodule.subtype_injective _)
  letI := InnerProductSpace.ofCore (normalCore hk hp W hW).toCore
  let T := diagonal '' K
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hK
  have sur (s : T) : ∃ S ∈ K, diagonal S = s.val := s.property
  choose F hf he using sur
  have hc (x : PlanarState k alpha) : ContinuousOn (fun s => F s x x) univ := by
    have eq : (fun s => F s x x) = fun s : T => s.val x := funext fun s => congrFun (he s) x
    rw [eq]
    exact ((continuous_apply x).comp continuous_subtype_val).continuousOn
  obtain ⟨δ,C,hδ,hC,all⟩ := uniform (W := W) hk hsg W.subtype (liftSides k alpha p)
    hp hW (normalCore_norm hk hp W hW) (isCompact_univ (X := T)) F
    (fun s _ => hs _ (hf s)) (fun s _ => hn _ (hf s)) hc
  refine ⟨δ,C,hδ,hC,?_⟩
  intro S h x
  let s : T := ⟨diagonal S,S,h,rfl⟩
  have e : F s = S := recover (hs _ (hf s)) (hs _ h) (he s)
  obtain ⟨v,hv⟩ := all s (mem_univ _) x
  exact ⟨v,show attained hk hp hsg S (hn S h) δ C x v from
    (by have h' : attained hk hp hsg (F s) (hn _ (hf s)) δ C x v := hv
        simpa only [e] using h')⟩

end RitzPk.Completion.Planar.Material
end
