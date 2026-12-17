import RitzPk.CapV9Flow
import RitzPk.CapV9Image
import RitzPk.Completion.Public.QualitativeR64Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Fold.Inner
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public QualitativeFlow FixedFlowHeight P18 GaugeLevel
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {X : Base Ω} {K : ℝ≥0}

theorem intermediate [NeZero d] (hd : 0 < d)
    (hb : Bornology.IsBounded (Ω : Set (E d))) (hn : (Ω : Set (E d)).Nonempty)
    (X : Base Ω) (K : ℝ≥0) :
    ∃ (a r : ℝ) (L : ℝ≥0), 0 < a ∧ 0 < r ∧ ∀ Z : Height X K,
      (∀ p ∈ Inter.edge X, |Z.z p - X.b p| ≤ a) →
      HasUniformLipschitzBoundary (Z.home '' (X.B.proxy : Set (E d))) r L := by
  obtain ⟨P,hpr,hsg,he⟩ := bind_flow hd hb hn X
  obtain ⟨a,ha,hs,D,T,hproxy,hlo,hheight,ht⟩ := lift_cap P hd
  obtain ⟨r,L,hr,hc⟩ := T.uniform_subgraph_charts hd K
  refine ⟨a,r,L,ha,hr,?_⟩
  intro Z hz
  have h : ShortHeight T Z.z K := by
    constructor
    · rw [hproxy,hpr]
      exact Z.lip.mono (fun p hp => (X.B.proxy_edge _).mp hp)
    rw [hproxy,hpr,hheight,hlo]
    intro p hp
    have hg := (X.B.proxy_edge _).mp hp
    simp only [he p hg]
    have hw := abs_le.mp (hz p hg)
    constructor <;> linarith
  have hw := hc _ h
  rw [ht,hsg] at hw
  rw [image_eq Z (fun p hp => h.pos p (by rw [hproxy,hpr]; exact (X.B.proxy_edge _).mpr hp))]
  exact hw

end RitzPk.FitV9.Tube.Fold.Inner
end
