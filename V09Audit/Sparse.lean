import V09Audit.Windows

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace RitzPk.Resolution.V09.Window
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Set MeasureTheory Metric Filter
open Completion.Public.SuppliedNormalized
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {A : AffineBasis (Fin (d+1)) ℝ (E d)} {L : ℝ} {K : Set (E d)}
  {hd : 2 ≤ d} {P : InsertionConstants} {l Λ ν a r δ : ℝ}

def response (X : Host A L K) {n : ℕ} (Y : Work hd k P l X n) :=
  (physicalEssentialSup X.D ((Y.Y.mesh.pkStage k).ritz hd (H01_test _ Y.w))).toReal

theorem sparse (hd : 2 ≤ d) (hk : 1 ≤ k) (A : AffineBasis (Fin (d+1)) ℝ (E d))
    (hL : 1 ≤ L) :
    ∃ (P : InsertionConstants) (l : ℝ), 0 < l ∧
      ∀ Λ ν a r : ℝ, 0 < Λ → 1 < ν → 0 < a → 1 ≤ r → r < ν →
      ∀ δ : ℝ, 0 < δ → r+δ*(-Real.log P.rho) < ν →
      (3 ≤ d → δ*Real.log (2*P.normBase) ≤ ((d:ℝ)-2)/4) →
      ∃ T : ℝ, 0 < T ∧
      ∀ {K : Set (E d)} (X : Host A L K), T ≤ X.t → Fits Λ ν a r X →
      let n := ⌊δ*X.t⌋₊
      let p := r+δ*(-Real.log P.rho)
      ∃ Y : Work hd k P l X n, Attains Λ ν X n Y ∧
        P.signal/P.gamma*(Λ/Y.Y.mesh.minDiameter)^(δ*Real.log P.gamma/ν) ≤ response X Y ∧
        (a*X.H^r ≤ X.h → P.alpha*a*X.H^p ≤ Y.Y.mesh.minDiameter ∧
          P.signal/P.gamma*(P.alpha*a/Y.Y.mesh.minDiameter)^(δ*Real.log P.gamma/p) ≤ response X Y) := by
  obtain ⟨P,l,hl,go⟩ := stock hd hk A hL
  refine ⟨P,l,hl,?_⟩
  intro Λ ν a r hΛ hν ha hr _ δ hδ hpν he
  have gate : EnergyGate d P δ := by
    intro hd3
    have : (3:ℝ) ≤ d := by exact_mod_cast hd3
    linarith [he hd3]
  let p := r+δ*(-Real.log P.rho)
  have hρ := neg_pos.mpr (Real.log_neg P.rho_pos P.rho_lt_one)
  have hp : r < p := lt_add_of_pos_right _ (mul_pos hδ hρ)
  obtain ⟨T,hT,hth⟩ := threshold P ha hΛ hpν
  refine ⟨T,hT,?_⟩
  intro K X hX hf n _
  have hH := (FixedChart.diameters_pos (by omega : 0 < d) X.R.mesh).2
  obtain ⟨hu,ht⟩ := hth _ hH hX
  have hn := Nat.floor_le (mul_nonneg hδ.le (hT.le.trans hX))
  obtain ⟨Y⟩ := go X n
  have hh := finish hΛ hν ha X hf hu ht gate hn Y
  have floor {u p : ℝ} := SuppliedCofinal.signalFloor (μ := Y.Y.mesh.minDiameter) (Λ := u) (p := p) hH (Nat.lt_floor_add_one (δ*X.t)) hδ
    P.gamma_gt_one P.signal_pos Y.output.2
  refine ⟨Y,hh,floor hΛ (zero_lt_one.trans hν) hh.1,?_⟩
  intro hold
  have hm : P.alpha*a*X.H^p ≤ Y.Y.mesh.minDiameter := by
    apply (le_min _ (SuppliedCofinal.hostFloor P hH hn ha hf.2)).trans Y.minimum
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) P.alpha_le_one).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hH hu hp.le) ha.le).trans hold)
  exact ⟨hm,floor (mul_pos P.alpha_pos ha) ((zero_lt_one.trans_le hr).trans hp) hm⟩

end RitzPk.Resolution.V09.Window
end
