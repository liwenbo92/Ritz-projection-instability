import RitzPk.HostV9Depth
import RitzPk.SparseV5Main

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.Resolution.V09.Window
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Set MeasureTheory Metric Filter
open Completion.Public.SuppliedNormalized
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {A : AffineBasis (Fin (d+1)) ℝ (E d)} {L : ℝ} {K : Set (E d)}

structure Host (A : AffineBasis (Fin (d+1)) ℝ (E d)) (L : ℝ) (K : Set (E d)) where
  D : TopologicalSpace.Opens (E d)
  R : FixedRealization D
  i : Fin R.mesh.n
  ref : (R.mesh.T i).refCell = affineBasisHull A
  controlled : Controlled R i L
  inside : K ⊆ (D : Set (E d))
  localizes : (R.mesh.T i).cell ⊆ K

abbrev Host.H (X : Host A L K) := X.R.mesh.maxDiameter
abbrev Host.h (X : Host A L K) := X.R.mesh.minDiameter
abbrev Host.s (X : Host A L K) := diam (X.R.mesh.T X.i).cell
abbrev Host.t (X : Host A L K) := Real.log (1 / X.H)
abbrev Work (hd : 2 ≤ d) (k : ℕ) (P : InsertionConstants) (l : ℝ)
    (X : Host A L K) (n : ℕ) :=
  Step hd X.R X.i k n P.shape l P.alpha P.rho P.normBase P.gamma P.signal P.energy

theorem stock (hd : 2 ≤ d) (hk : 1 ≤ k) (A : AffineBasis (Fin (d+1)) ℝ (E d))
    {L : ℝ} (hL : 1 ≤ L) :
    ∃ (P : InsertionConstants) (l : ℝ), 0 < l ∧ ∀ {K : Set (E d)} (X : Host A L K) (n : ℕ),
      Nonempty (Work hd k P l X n) := by
  obtain ⟨κ,l,c,ρ,B,γ,y,E,hκ,hl,hc,hc',hr,hr',hB,hγ,hy,hE,go⟩ := theorem_D1 hd hk A _ hL
  exact ⟨⟨c,ρ,E,B,y,γ,1,κ,hc,hc',hr,hr',hE,hB,hy,hγ,one_pos,hκ⟩,l,hl,
    fun X n => go X.D X.R X.i X.ref X.controlled n⟩

variable {P : InsertionConstants} {H s r ν a Λ δ : ℝ}

theorem allowance (P : InsertionConstants) (hr : r < ν) :
    ∃ δ : ℝ, 0 < δ ∧ r+δ*(-Real.log P.rho) < ν ∧ δ*Real.log (2*P.normBase) ≤ 1/2 := by
  have hp := P.normBase_gt_one
  have hrho := neg_pos.mpr (Real.log_neg P.rho_pos P.rho_lt_one)
  have hb : 0 < Real.log (2*P.normBase) := Real.log_pos (by linarith)
  have h := sub_pos.mpr hr
  let δ := min (((ν-r)/2)/(-Real.log P.rho)) ((1/2)/Real.log (2*P.normBase))
  refine ⟨δ,lt_min (by positivity) (by positivity),?_,(le_div_iff₀ hb).mp (min_le_right _ _)⟩
  have : δ*(-Real.log P.rho) ≤ (ν-r)/2 := (le_div_iff₀ hrho).mp (min_le_left _ _)
  linarith

def EnergyGate (d : ℕ) (P : InsertionConstants) (δ : ℝ) :=
  3 ≤ d → δ*Real.log (2*P.normBase) ≤ ((d:ℝ)-2)/2

theorem half_gate (h : δ*Real.log (2*P.normBase) ≤ 1/2) : EnergyGate d P δ := by
  intro hd
  have : (3:ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem decay (hd : 3 ≤ d) (hH : 0 < H) (hu : H ≤ 1)
    (hs : 0 < s) (hsH : s ≤ H) (hgate : EnergyGate d P δ)
    {n : ℕ} (hn : (n:ℝ) ≤ δ*Real.log (1/H)) :
    scale d s * P.normBase^n ≤ (1/2:ℝ)^n := by
  have hb := P.normBase_gt_one
  have hb' : 0 < P.normBase := by linarith
  have ht := Real.log_nonpos hH.le hu
  have hlog : 0 < Real.log (2*P.normBase) := Real.log_pos (by linarith)
  rw [one_div,Real.log_inv] at hn
  have h1 := mul_le_mul_of_nonneg_right hn hlog.le
  have h2 := mul_le_mul_of_nonneg_left (hgate hd) (neg_nonneg.mpr ht)
  have hd' : (1:ℝ)/2 ≤ ((d:ℝ)-2)/2 := by
    have : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h3 := Real.log_le_log hs hsH
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ((d:ℝ)-2)/2 by linarith)
  have h5 : Real.log (2*P.normBase) = Real.log 2 + Real.log P.normBase :=
    Real.log_mul (by norm_num) hb'.ne'
  unfold scale
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul
    (Real.rpow_pos_of_pos hs _).ne' (pow_pos hb' _).ne',Real.log_rpow hs,Real.log_pow,
    Real.log_pow,one_div,Real.log_inv]
  rw [h5] at h1 h2
  linarith only [h1,h2,h3,h4]

theorem threshold (P : InsertionConstants) (ha : 0 < a) (hΛ : 0 < Λ)
    (hp : r+δ*(-Real.log P.rho) < ν) :
    ∃ T : ℝ, 0 < T ∧ ∀ H : ℝ, 0 < H → T ≤ Real.log (1/H) →
      H ≤ 1 ∧ Λ*H^ν ≤ P.alpha*a*H^(r+δ*(-Real.log P.rho)) := by
  let p := r+δ*(-Real.log P.rho)
  have hg : 0 < ν-p := sub_pos.mpr hp
  let T := 1 + |Real.log Λ - Real.log (P.alpha*a)|/(ν-p)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨T,ht,?_⟩
  intro H hh h
  rw [one_div,Real.log_inv] at h
  have h1 : H ≤ 1 := (Real.log_le_log_iff hh one_pos).mp (by rw [Real.log_one]; linarith)
  have h2 : |Real.log Λ - Real.log (P.alpha*a)|/(ν-p) ≤ -Real.log H :=
    le_trans (le_add_of_nonneg_left one_pos.le) h
  have h3 := (le_abs_self _).trans ((div_le_iff₀ hg).mp h2)
  have hpa := mul_pos P.alpha_pos ha
  refine ⟨h1,?_⟩
  change Λ*H^ν ≤ P.alpha*a*H^p
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hΛ.ne' (Real.rpow_pos_of_pos hh _).ne',
    Real.log_mul hpa.ne' (Real.rpow_pos_of_pos hh _).ne',Real.log_rpow hh,Real.log_rpow hh]
  linarith only [h3]

end RitzPk.Resolution.V09.Window
end
