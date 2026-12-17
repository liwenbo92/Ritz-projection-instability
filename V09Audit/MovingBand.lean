import V09Audit.SectionThree
import RitzPk.Completion.Planar.ReceiverSimilarity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace RitzPk.Completion.Planar.Material
open Set RitzPk.PlanarGeometry RitzPk.BandPerturb
variable {k : ℕ} {alpha u eta zeta r t : ℝ}

/-- Transport the entire minimum and both traces, including the first-order
receiver solution. Only the receiver realization changes. -/
theorem rescale (hk : 0 < k) (hr : 0 < r) (ht : 0 < t) (hlt : t < r)
    (hq : FullSigns alpha u eta zeta r) (hp : FullSigns alpha u eta zeta t)
    (S : RealAction (PlanarState k alpha)) (hs : actionSymmetric S) (hn : actionPSD S)
    {δ C : ℝ} {x : PlanarState k alpha} {v : PlanarState k alpha × ℝ}
    (a : fullExpansion (p := (Parameters.mk u eta zeta r)) hk hq S δ C x v (firstOrder (p := (Parameters.mk u eta zeta r)) hk hq S hn x v)) :
    fullExpansion (p := (Parameters.mk u eta zeta t)) hk hp S δ C x v (firstOrder (p := (Parameters.mk u eta zeta t)) hk hp S hn x v) := by
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  let E := ReceiverSimilarity.equiv (q := (Parameters.mk u eta zeta r)) (p := (Parameters.mk u eta zeta t)) (k := k) hr ht hlt rfl rfl rfl hq hp
  have outside (U : ReceiverFields k alpha (Parameters.mk u eta zeta r)) :
      receiverExteriorTrace k alpha (Parameters.mk u eta zeta t) (E U) = receiverExteriorTrace k alpha (Parameters.mk u eta zeta r) U :=
    ReceiverSimilarity.exterior_trace (q := (Parameters.mk u eta zeta r)) (p := (Parameters.mk u eta zeta t)) hr ht hlt rfl rfl rfl hq hp U
  have inside (U : ReceiverFields k alpha (Parameters.mk u eta zeta r)) :
      receiverInnerState (p := (Parameters.mk u eta zeta t)) hk hp (E U) = receiverInnerState (p := (Parameters.mk u eta zeta r)) hk hq U :=
    ReceiverSimilarity.inner_state (q := (Parameters.mk u eta zeta r)) (p := (Parameters.mk u eta zeta t)) hr ht hlt rfl rfl rfl hq hp hk U
  have eq : firstOrder (p := (Parameters.mk u eta zeta t)) hk hp S hn x v = firstOrder (p := (Parameters.mk u eta zeta r)) hk hq S hn x v := by
    let L := cornerLift (p := (Parameters.mk u eta zeta r)) hk hq (x,v)
    have he : receiverExteriorTrace k alpha (Parameters.mk u eta zeta t) (cornerLift (p := (Parameters.mk u eta zeta t)) hk hp (x,v)) =
        receiverExteriorTrace k alpha (Parameters.mk u eta zeta t) (E L) := by
      rw [outside]
      funext e
      exact (cornerLift_exterior (p := (Parameters.mk u eta zeta t)) hk hp (x,v) e).trans
        (cornerLift_exterior (p := (Parameters.mk u eta zeta r)) hk hq (x,v) e).symm
    unfold firstOrder
    rw [receiverFibreProjection_trace_congr (p := (Parameters.mk u eta zeta t)) hk hp S hs hn _ _ he]
    rw [show receiverFibreProjection (p := (Parameters.mk u eta zeta t)) hk hp S hn (E L) =
          E (receiverFibreProjection (p := (Parameters.mk u eta zeta r)) hk hq S hn L) from
        ReceiverSimilarity.projection (q := (Parameters.mk u eta zeta r)) (p := (Parameters.mk u eta zeta t)) hr ht hlt rfl rfl rfl hq hp hk S hs hn L,inside]
  rw [eq]
  refine ⟨a.1,a.2.1,?_⟩
  intro b hb
  obtain ⟨y,z,V,hV,hmin,hval,h0,h1⟩ := a.2.2 b hb
  have energy_eq (y z) (U : ReceiverFields k alpha (Parameters.mk u eta zeta r)) :
      fullEnergy (p := (Parameters.mk u eta zeta t)) hk hp S b x y z (E U) = fullEnergy (p := (Parameters.mk u eta zeta r)) hk hq S b x y z U := by
    unfold fullEnergy
    rw [show receiverLoadedAction (p := (Parameters.mk u eta zeta t)) hk hp S (E U) (E U) =
        receiverLoadedAction (p := (Parameters.mk u eta zeta r)) hk hq S U U from
      ReceiverSimilarity.loaded_energy (q := (Parameters.mk u eta zeta r)) (p := (Parameters.mk u eta zeta t)) hr ht hlt rfl rfl rfl hq hp hk S U U]
    rfl
  refine ⟨y,z,E V,⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,(outside V).trans hV.2.2.2.2⟩,?_,?_,h0,?_⟩
  · intro w j U hU
    obtain ⟨U,rfl⟩ := E.surjective U
    rw [energy_eq,energy_eq]
    exact hmin w j U ⟨hU.1,hU.2.1,hU.2.2.1,hU.2.2.2.1,(outside U).symm.trans hU.2.2.2.2⟩
  · rw [energy_eq]
    exact hval
  · rw [inside]
    exact h1


private theorem shrink {p : Parameters} {hk : 0 < k}
    {hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon}
    {S : RealAction (PlanarState k alpha)} {d δ C : ℝ} {x b : PlanarState k alpha}
    {v : PlanarState k alpha × ℝ} (h : δ ≤ d)
    (a : fullExpansion (p := p) hk hsg S d C x v b) :
    fullExpansion (p := p) hk hsg S δ C x v b :=
  ⟨a.1,a.2.1,fun w hw => a.2.2 w ⟨hw.1,hw.2.trans h⟩⟩

/-- The actual receiver at each width, with no geometry certificate in
the hypotheses. One compact cone bound also handles varying loads. -/
theorem moving_width (alpha u : ℝ) (ha : 0 < alpha) (ha' : alpha < 1/3)
    (hu : 0 < u) (hu' : u < 1/8) :
    ∃ H > 0, ∀ eta, 0 < eta → eta < H →
      ∃ Z > 0, ∀ zeta, 0 < zeta → zeta < Z →
      ∀ k, ∀ hk : 0 < k, ∀ K : Set (RealAction (PlanarState k alpha)),
      IsCompact (diagonal '' K) → (∀ S ∈ K, actionSymmetric S) →
      ∀ hn : ∀ S ∈ K, actionPSD S,
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
        ∀ S, ∀ h : S ∈ K, ∀ x : PlanarState k alpha, ∃ v, ∀ t ∈ Ioc 0 δ,
          let p := Parameters.mk u eta zeta t
          ∃ hsg : FullSigns alpha u eta zeta t, Positive alpha p ∧
            fullExpansion (p := p) hk hsg S δ C x v (firstOrder (p := p) hk hsg S (hn S h) x v) ∧
            ∀ R : PhysicalModel alpha p, S = R.receiverStationaryLoad hk →
              fullExpansion (p := p) hk hsg S δ C x v
                (R.cornerAffine hk x - cornerRow hk p (x,v) • R.cornerKappa hk hsg) := by
  obtain ⟨H,hH,b⟩ := full_sign_parameters_fixed_u alpha u ha ha' hu hu'
  refine ⟨H,hH,?_⟩
  intro η hη hη'
  obtain ⟨Z,hZ,c⟩ := b η hη hη'
  refine ⟨Z,hZ,?_⟩
  intro ζ hζ hζ' k hk K hK hs hn
  obtain ⟨B,hB,g⟩ := c ζ hζ hζ'
  obtain ⟨r,hr,hr'⟩ := exists_between hB
  obtain ⟨hq,hsg⟩ := g r hr hr'
  obtain ⟨d,C,hd,hC,a⟩ := band_expansion hk hq hsg K hK hs hn
  let δ := min d (r/2)
  refine ⟨δ,C,lt_min hd (by positivity),hC,?_⟩
  intro S h x
  obtain ⟨v,hv,_⟩ := a S h x
  refine ⟨v,?_⟩
  intro t ht
  dsimp only
  have hlt := lt_of_le_of_lt (ht.2.trans (min_le_right d (r/2))) (half_lt_self hr)
  obtain ⟨hp,hsg'⟩ := g t ht.1 (hlt.trans hr')
  have hv' : fullExpansion (p := Parameters.mk u η ζ r) hk hsg S δ C x v
      (firstOrder (p := Parameters.mk u η ζ r) hk hsg S (hn S h) x v) :=
    shrink (p := Parameters.mk u η ζ r) (hsg := hsg) (min_le_left d (r/2)) hv
  have E := rescale (k := k) (alpha := alpha) (u := u) (eta := η) (zeta := ζ)
    (r := r) (t := t) (δ := δ) (C := C) (x := x) (v := v)
    hk hr ht.1 hlt hsg hsg' S (hs S h) (hn S h) hv'
  refine ⟨hsg',hp,E,?_⟩
  intro R he
  subst S
  rw [← stationary (p := Parameters.mk u η ζ t) hk hsg' R x v]
  exact E

end RitzPk.Completion.Planar.Material
end
