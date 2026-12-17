import V09Audit.BandCone

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
namespace RitzPk.Completion.Planar.Material
open Set RitzPk.PlanarGeometry RitzPk.BandPerturb
variable {k : ℕ} {alpha : ℝ} {p : Parameters}
variable (hk : 0 < k) (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)

/-- Legal strip and receiver fields before any elimination. -/
def legal (x : PlanarState k alpha) (v : PlanarState k alpha × ℝ)
    (u : TenControl k) (V : ReceiverFields k alpha p) : Prop :=
  (∀ e, (u e).1 = literalCollarTrace hk x e) ∧
  (∀ e, (sourceRefinedRecovered (u e).2).top = linePolynomialOf (velocityLiteralEdge hk v.1 v.2 e)) ∧
  SameOwner u ∧ Radial u ∧ receiverExteriorTrace k alpha p V = receiverSides k u

def fullEnergy (S : RealAction (PlanarState k alpha)) (t : ℝ)
    (x : PlanarState k alpha) (v : PlanarState k alpha × ℝ) (u : TenControl k)
    (V : ReceiverFields k alpha p) : ℝ :=
  t * (∑ e, sourceMidpointNormalizedEnergy (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (cutWeight alpha p.eta) t e
      (u e).1 (sourceRefinedRecovered (u e).2)) +
  S (x + t • v.1) (x + t • v.1) + t^2 * receiverLoadedAction hk hsg S V V

def fullExpansion (S : RealAction (PlanarState k alpha))
    (δ C : ℝ) (x : PlanarState k alpha) (v : PlanarState k alpha × ℝ)
    (b : PlanarState k alpha) : Prop :=
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  let H := fun w : PlanarState k alpha × ℝ =>
    velocityCollarMinimumTotal hk p x w.1 w.2 + 2*S x w.1
  (∀ w, H v ≤ H w) ∧ (∀ w, H w = H v → w = v) ∧
  ∀ t ∈ Ioc 0 δ, ∃ y u V, legal hk x y u V ∧
    (∀ z a U, legal hk x z a U → fullEnergy hk hsg S t x y u V ≤ fullEnergy hk hsg S t x z a U) ∧
    |fullEnergy hk hsg S t x y u V - (S x x + t*H v)| ≤ C*t^2*‖x‖^2 ∧
    ‖(x+t • y.1) - (x+t • v.1)‖ ≤ C*t^2*‖x‖ ∧
    ‖t • receiverInnerState hk hsg V - t • b‖ ≤ C*t^2*‖x‖

def controls (alpha : ℝ) (p : Parameters) (x : PlanarState k alpha)
    (y : PlanarState k alpha × ℝ) (r : admissible k alpha p) : TenControl k :=
  (fun e => normalLift hk alpha p e (x,y)) + r.val

def representative (x : PlanarState k alpha)
    (y : PlanarState k alpha × ℝ) (r : admissible k alpha p) : ReceiverFields k alpha p :=
  cornerLift hk hsg (x,y) + liftSides k alpha p r

theorem trace (x : PlanarState k alpha) (y : PlanarState k alpha × ℝ)
    (r : admissible k alpha p) :
    receiverExteriorTrace k alpha p (representative hk hsg x y r) =
      receiverSides k (controls hk alpha p x y r) := by
  rw [representative,controls,map_add,map_add,liftSides_trace,normalLift_receiverSides hk hsg]

theorem restore (S : RealAction (PlanarState k alpha)) (hs : actionSymmetric S)
    (hn : actionPSD S) {δ C : ℝ} {x : PlanarState k alpha} {v : PlanarState k alpha × ℝ}
    (a : attained hk hp hsg S hn δ C x v) :
    fullExpansion hk hsg S δ C x v (firstOrder hk hsg S hn x v) := by
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  let W := admissible k alpha p
  let hW : ∀ r : W, Residual r.val := fun r => r.property.1
  letI := residualAdd W
  letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := normalCore hk hp W hW)
  letI := InnerProductSpace.ofCore (normalCore hk hp W hW).toCore
  let F := fun y r => receiverFibreProjection hk hsg S hn (representative hk hsg x y r)
  refine ⟨a.1,a.2.1,?_⟩
  intro t ht
  obtain ⟨⟨y,r⟩,hm,_,_,hv,h0,h1⟩ := a.2.2 t ht
  let u := controls hk alpha p x y r
  obtain ⟨hA,hB,hC,hD,_⟩ := (admissible_iff hk hsg x y.1 y.2 u).mpr ⟨r,rfl⟩
  have hT := (receiverFibreProjection_trace hk hsg S hn (representative hk hsg x y r)).trans
    (trace hk hsg x y r)
  refine ⟨y,u,F y r,⟨hA,hB,hC,hD,hT⟩,?_,hv,h0,h1⟩
  rintro z b U ⟨ha,hb,hc,hd,he⟩
  obtain ⟨w,hw⟩ := (admissible_iff hk hsg x z.1 z.2 b).mp ⟨ha,hb,hc,hd,U,he⟩
  have hT' : receiverExteriorTrace k alpha p U =
      receiverExteriorTrace k alpha p (representative hk hsg x z w) := by
    rw [trace hk hsg,he,hw]
    rfl
  have hle := (receiverFibreProjection_minimizes hk hsg S hs hn
    (representative hk hsg x z w)).2 U hT'
  have le : fullEnergy hk hsg S t x y u (F y r) ≤
      fullEnergy hk hsg S t x z b (F z w) := by
    rw [hw]
    exact hm (z,w)
  exact le.trans (add_le_add_right (mul_le_mul_of_nonneg_left hle (sq_nonneg t)) _)

end RitzPk.Completion.Planar.Material
end
