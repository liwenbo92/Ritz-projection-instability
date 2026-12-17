import V09Audit.BandCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
namespace RitzPk.Completion.Planar.Material
open Set RitzPk.PlanarGeometry RitzPk.BandPerturb
variable {k : ℕ} {alpha : ℝ} {p : Parameters}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable (hk : 0 < k) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
  (L : Variables k alpha W →ₗ[ℝ] ReceiverFields k alpha p)
  (d : Fin 10 → ℝ) (B D : Fin 10 → RealAction (Variables k alpha W))

def conclusion (S : RealAction (PlanarState k alpha)) (hS : actionPSD S)
    (δ C : ℝ) (x : PlanarState k alpha) (v : PlanarState k alpha × ℝ) : Prop :=
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  (∀ u : PlanarState k alpha × ℝ,
    velocityCollarMinimumTotal hk p x v.1 v.2 + 2*S x v.1 ≤
    velocityCollarMinimumTotal hk p x u.1 u.2 + 2*S x u.1) ∧
  Bounds (divided hk hsg L d B D S hS) S central (satellite hk hsg L S hS) δ C x (v,0)

/-- One threshold and constant for both children and the value, including
singular loads. The parameter space may be the compact set itself. -/
theorem compact {P : Type*} [TopologicalSpace P] {K : Set P}
    (hp : Positive alpha p) (hK : IsCompact K)
    (S : P → RealAction (PlanarState k alpha))
    (hs : ∀ s ∈ K, actionSymmetric (S s)) (hn : ∀ s ∈ K, actionPSD (S s))
    (hc : ∀ x, ContinuousOn (fun s => S s x x) K)
    (hb : ∀ i, actionSymmetric (B i)) (hd : ∀ i, actionSymmetric (D i)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ (∀ t ∈ Icc 0 δ, ∀ i, 0 < 1+t*d i) ∧
      ∀ s, ∀ h : s ∈ K, ∀ x : PlanarState k alpha, ∃ v,
        conclusion hk hsg L d B D (S s) (hn s h) δ C x v := by
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → RealAction (PlanarState k alpha) := fun s => S s.val
  let R := fun s : K => load hk hsg L (F s) (hn _ s.property)
  let U := fun s : K => satellite hk hsg L (F s) (hn _ s.property)
  obtain ⟨M,hM,hum⟩ := receiverUniform (Y := PlanarState k alpha × (PlanarState k alpha × ℝ) × W) hk hsg hK S hs hn hc L
  have hr (s : K) (_ : s ∈ univ) : actionSymmetric (R s) :=
    fun x y => receiverLoadedAction_symmetric hk hsg
      (F s) (hs _ s.property) (receiverFibreProjection hk hsg (F s) (hn _ s.property) (L x)) (receiverFibreProjection hk hsg (F s) (hn _ s.property) (L y))
  have hu (s : K) (_ : s ∈ univ) (z : Variables k alpha W) :
      ‖U s z‖ ≤ M*‖z‖ ∧ 0 ≤ R s z z ∧ R s z z ≤ M*‖z‖^2 := hum _ s.property z
  obtain ⟨δ,C,hδ,hC,hjac,all⟩ := estimate (X := PlanarState k alpha) (Y := (PlanarState k alpha × ℝ) × W) (isCompact_univ (X := K))
    (leading (alpha := alpha) (W := W) hk p) central (leading_symm (W := W) (alpha := alpha) hk p) (leading_pos (W := W) hk hp)
    F (fun s _ => hs _ s.property) (fun x => (continuousOn_iff_continuous_restrict.mp
      (hc x)).continuousOn) R U hr hM hu d B D hb hd
  refine ⟨δ,C,hδ,hC,hjac,?_⟩
  intro s h x
  obtain ⟨⟨v,w⟩,b⟩ := all ⟨s,h⟩ (mem_univ _) x
  let Q := divided hk hsg L d B D (S s) (hn s h)
  have he (u : PlanarState k alpha × ℝ) (z : W) :
      Q 0 (x,u,z) (x,u,z) =
        velocityCollarMinimumTotal hk p x u.1 u.2 + 2*S s x u.1 + ‖z‖^2 :=
    zero_width hk hsg L d B D _ (hn s h) hp (hs s h) x u.1 u.2 z
  have min : Minimum (Q 0) x (v,w) := b.1
  have hw : w = 0 := by
    have l := min (v,0)
    rw [he,he,norm_zero] at l
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  subst w
  refine ⟨v,?_,b⟩
  intro u
  have l := min (u,0)
  rw [he,he] at l
  exact le_of_add_le_add_right l

end RitzPk.Completion.Planar.Material
end
