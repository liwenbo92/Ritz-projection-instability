import V09Audit.StationaryEnvelope
import V09Audit.CompactOrder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RitzPk.Completion.Planar.Material
open Set RitzPk.PlanarGeometry

private theorem restrict_width {alpha : ℝ} {k : ℕ} {p : Parameters} {hk : 0 < k}
    {hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon}
    {S : RealAction (PlanarState k alpha)} {d δ C : ℝ} {x b : PlanarState k alpha}
    {v : PlanarState k alpha × ℝ} (h : δ ≤ d)
    (a : fullExpansion (p := p) hk hsg S d C x v b) :
    fullExpansion (p := p) hk hsg S δ C x v b :=
  ⟨a.1,a.2.1,fun w hw => a.2.2 w ⟨hw.1,hw.2.trans h⟩⟩

/-- The stationary branch needs no compactness or geometric hypotheses
beyond the ordered choices of the planar construction. In particular the
bound and threshold precede the physical model at the actual width. -/
theorem stationary_width (alpha u : ℝ) (ha : 0 < alpha) (ha' : alpha < 1/3)
    (hu : 0 < u) (hu' : u < 1/8) :
    ∃ H > 0, ∀ eta, 0 < eta → eta < H →
      ∃ Z > 0, ∀ zeta, 0 < zeta → zeta < Z →
      ∀ k, ∀ hk : 0 < k, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
        ∀ t ∈ Ioc 0 δ, let p := Parameters.mk u eta zeta t
          ∃ hsg : FullSigns alpha u eta zeta t, Nonempty (PhysicalModel alpha p) ∧
            ∀ R : PhysicalModel alpha p, ∀ x : PlanarState k alpha, ∃ v,
              fullExpansion (p := p) hk hsg (R.receiverStationaryLoad hk) δ C x v
                (R.cornerAffine hk x - cornerRow hk p (x,v) • R.cornerKappa hk hsg) := by
  obtain ⟨H,hH,hη⟩ := moving_width alpha u ha ha' hu hu'
  obtain ⟨A,hA,aη⟩ := planar_filled_positive_parameters alpha u ha (by linarith) hu hu'
  refine ⟨min H A,lt_min hH hA,?_⟩
  intro η he he'
  obtain ⟨Z,hZ,hζ⟩ := hη η he (lt_min_iff.mp he').1
  obtain ⟨B,hB,bζ⟩ := aη η he (lt_min_iff.mp he').2
  refine ⟨min Z B,lt_min hZ hB,?_⟩
  intro ζ hz hz' k hk
  obtain ⟨d,hd,hd',b,hb⟩ := envelope hk alpha u η ζ
  let K := {S : RealAction (PlanarState k alpha) | actionSymmetric S ∧ actionPSD S ∧
    ∀ x, S x x ≤ max (b x) 0}
  have hs : ∀ S ∈ K, actionSymmetric S := fun _ h => h.1
  have hn : ∀ S ∈ K, actionPSD S := fun _ h => h.2.1
  obtain ⟨r,C,hr,hC,h⟩ := hζ ζ hz (lt_min_iff.mp hz').1 k hk K (order_compact (fun x => max (b x) 0)) hs hn
  let δ := min r (d/2)
  refine ⟨δ,C,lt_min hr (half_pos hd),hC,?_⟩
  intro t ht
  dsimp only
  let p := Parameters.mk u η ζ t
  have tr : t ∈ Ioc 0 r := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have td := lt_of_le_of_lt (ht.2.trans (min_le_right r (d/2))) (half_lt_self hd)
  have hz0 : (0 : RealAction (PlanarState k alpha)) ∈ K := by
    refine ⟨fun _ _ => rfl,fun _ => le_rfl,?_⟩
    intro x
    exact le_max_right _ _
  obtain ⟨_,hzero⟩ := h 0 hz0 0
  obtain ⟨hsg,hp,_⟩ := hzero t tr
  have cov := (bζ ζ hz (lt_min_iff.mp hz').2 t ht.1 (td.trans_le hd')).2
  refine ⟨hsg,⟨recoveredPhysicalModel alpha p hp hsg cov⟩,?_⟩
  intro R x
  have hmem : R.receiverStationaryLoad hk ∈ K :=
    ⟨R.receiverStationaryLoad_symmetric hk,R.receiverStationaryLoad_nonnegative hk,
      fun y => (hb p R hsg rfl rfl rfl td y).trans (le_max_left _ _)⟩
  obtain ⟨v,hv⟩ := h _ hmem x
  have hh := (hv t tr).2.2.2 R rfl
  exact ⟨v,restrict_width (p := p) (hk := hk) (hsg := hsg)
    (S := R.receiverStationaryLoad hk) (x := x) (v := v) (C := C)
    (b := R.cornerAffine hk x - cornerRow hk p (x,v) • R.cornerKappa hk hsg)
    (min_le_left r (d/2)) hh⟩

end RitzPk.Completion.Planar.Material
end
