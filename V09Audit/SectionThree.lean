import V09Audit.BandFull
import V09Audit.FixedSigns

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace RitzPk.Completion.Planar.Material
open Set RitzPk.PlanarGeometry
variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- Uniform estimates in the original variables, before condensation.
The stationary formula is an implication for the very same velocity. -/
theorem band_expansion (hk : 0 < k) (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (K : Set (RealAction (PlanarState k alpha)))
    (hK : IsCompact (diagonal '' K)) (hs : ∀ S ∈ K, actionSymmetric S)
    (hn : ∀ S ∈ K, actionPSD S) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ S, ∀ h : S ∈ K, ∀ x : PlanarState k alpha,
      ∃ v, fullExpansion hk hsg S δ C x v (firstOrder hk hsg S (hn S h) x v) ∧
        ∀ R : PhysicalModel alpha p, S = R.receiverStationaryLoad hk →
          fullExpansion hk hsg S δ C x v
            (R.cornerAffine hk x - cornerRow hk p (x,v) • R.cornerKappa hk hsg) := by
  obtain ⟨δ,C,hδ,hC,H⟩ := cone hk hp hsg K hK hs hn
  refine ⟨δ,C,hδ,hC,?_⟩
  intro S h x
  obtain ⟨v,hv⟩ := H S h x
  have b := restore hk hp hsg S (hs S h) (hn S h) hv
  refine ⟨v,b,?_⟩
  intro R he
  subst S
  rw [← stationary hk hsg R x v]
  exact b

/-- The geometric choices are independent of the compact set. The reference
width fixes the coordinate realization of the receiver. The actual width
is the variable t in fullExpansion. -/
theorem fixed_geometry (alpha u : ℝ) (ha : 0 < alpha) (ha' : alpha < 1/3)
    (hu : 0 < u) (hu' : u < 1/8) :
    ∃ H > 0, ∀ eta, 0 < eta → eta < H →
      ∃ Z > 0, ∀ zeta, 0 < zeta → zeta < Z →
        ∃ p : Parameters, p.u = u ∧ p.eta = eta ∧ p.zeta = zeta ∧ Positive alpha p ∧
        ∃ hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon, ∀ k, ∀ hk : 0 < k,
          ∀ K : Set (RealAction (PlanarState k alpha)), IsCompact (diagonal '' K) →
          (∀ S ∈ K, actionSymmetric S) → ∀ hn : ∀ S ∈ K, actionPSD S,
          ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ S, ∀ h : S ∈ K, ∀ x : PlanarState k alpha,
            ∃ v, fullExpansion hk hsg S δ C x v (firstOrder hk hsg S (hn S h) x v) := by
  obtain ⟨H,hH,b⟩ := full_sign_parameters_fixed_u alpha u ha ha' hu hu'
  refine ⟨H,hH,?_⟩
  intro eta hη hη'
  obtain ⟨Z,hZ,c⟩ := b eta hη hη'
  refine ⟨Z,hZ,?_⟩
  intro zeta hζ hζ'
  obtain ⟨B,hB,g⟩ := c zeta hζ hζ'
  obtain ⟨ε,hε,hε'⟩ := exists_between hB
  obtain ⟨hp,hsg⟩ := g ε hε hε'
  refine ⟨⟨u,eta,zeta,ε⟩,rfl,rfl,rfl,hp,hsg,?_⟩
  intro k hk K hK hs hn
  obtain ⟨δ,C,hδ,hC,h⟩ := band_expansion hk hp hsg K hK hs hn
  refine ⟨δ,C,hδ,hC,?_⟩
  intro S hS x
  obtain ⟨v,hv,_⟩ := h S hS x
  exact ⟨v,hv⟩

end RitzPk.Completion.Planar.Material
end
