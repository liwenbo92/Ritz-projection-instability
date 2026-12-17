import V09Audit.WindowGate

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

def Fits (Λ ν a r : ℝ) (X : Host A L K) := Λ*X.H^ν ≤ X.h ∧ a*X.H^r ≤ X.s

def Attains (Λ ν : ℝ) (X : Host A L K) (n : ℕ) (Y : Work hd k P l X n) :=
  Λ*X.H^ν ≤ Y.Y.mesh.minDiameter ∧
  Λ*Y.Y.mesh.maxDiameter^ν ≤ Y.Y.mesh.minDiameter ∧
  tsupport (Y.w : E d → ℝ) ⊆ K ∧
  (3 ≤ d → ‖H01_gradient X.D (H01_test X.D Y.w)‖ ≤ P.energy*(1/2:ℝ)^n)

theorem finish (hΛ : 0 < Λ) (hν : 1 < ν) (ha : 0 < a)
    (X : Host A L K) (hf : Fits Λ ν a r X)
    (hu : X.H ≤ 1) (ht : Λ*X.H^ν ≤ P.alpha*a*X.H^(r+δ*(-Real.log P.rho)))
    (he : EnergyGate d P δ)
    {n : ℕ} (hn : (n:ℝ) ≤ δ*X.t) (Y : Work hd k P l X n) :
    Attains Λ ν X n Y := by
  have hH := (FixedChart.diameters_pos (by omega : 0 < d) X.R.mesh).2
  have hl := SuppliedCofinal.hostFloor P hH hn ha hf.2
  have hmin := (le_min hf.1 (ht.trans hl)).trans Y.minimum
  refine ⟨hmin,le_trans ?_ hmin,Y.support.trans (interior_subset.trans X.localizes),?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (FixedChart.diameters_pos (by omega : 0 < d) Y.Y.mesh).2.le
      Y.Y.maximumUpper (zero_lt_one.trans hν).le) hΛ.le
  intro hd3
  apply Y.energy.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay hd3 hH hu (FixedChart.cell_diameter_pos
    (by omega) X.R.mesh X.i) (FixedChart.cell_diameter_bounds X.R.mesh X.i).2 he hn) P.energy_pos.le

theorem log_bound (X : Host A L K) (hΛ : 0 < Λ)
    {n : ℕ} (Y : Work hd k P l X n) (h : Attains Λ ν X n Y) (hu : X.H ≤ 1) :
    1 + |Real.log Y.Y.mesh.minDiameter| ≤ 1 + |Real.log Λ| + ν*X.t := by
  have hH := (FixedChart.diameters_pos (by omega : 0 < d) X.R.mesh).2
  have hm := (FixedChart.diameters_pos (by omega : 0 < d) Y.Y.mesh).1
  have hj := (FixedChart.cell_diameter_bounds X.R.mesh X.i).1.trans
    (FixedChart.cell_diameter_bounds X.R.mesh X.i).2
  have ht := Real.log_le_log (mul_pos hΛ (Real.rpow_pos_of_pos hH ν)) h.1
  rw [Real.log_mul hΛ.ne' (Real.rpow_pos_of_pos hH ν).ne',Real.log_rpow hH] at ht
  rw [abs_of_nonpos (Real.log_nonpos hm.le (Y.Y.minimumUpper.trans (hj.trans hu))),
    Host.t,one_div,Real.log_inv]
  linarith only [ht,neg_le_abs (Real.log Λ)]

def Windows (G : Set (Host A L K)) (Λ ν a r : ℝ) : Prop :=
  ∃ U V T : ℝ, 1 ≤ U ∧ 0 ≤ V ∧ ∀ t ≥ T, ∃ X ∈ G, t ≤ X.t ∧ X.t ≤ U*t+V ∧ Fits Λ ν a r X

def Achieved (hd : 2 ≤ d) (k : ℕ) (G : Set (Host A L K)) (P : InsertionConstants)
    (l Λ ν : ℝ) :=
  ∃ (X : ℕ → Host A L K) (Y : ∀ j, Work hd k P l (X j) j) (B : ℝ),
    0 < B ∧ Tendsto (fun j => (Y j).Y.mesh.maxDiameter) atTop (𝓝 0) ∧
    ∀ j, X j ∈ G ∧ Attains Λ ν (X j) j (Y j) ∧
      1 + |Real.log (Y j).Y.mesh.minDiameter| ≤ B*(1+(j:ℝ)) ∧
      P.signal*P.gamma^j ≤ (physicalEssentialSup (X j).D
        (((Y j).Y.mesh.pkStage k).ritz hd (H01_test _ (Y j).w))).toReal

theorem select (go : ∀ X : Host A L K, ∀ n, Nonempty (Work hd k P l X n))
    {G : Set (Host A L K)} (hΛ : 0 < Λ) (hν : 1 < ν) (ha : 0 < a)
    (hr : r < ν) (hw : Windows G Λ ν a r) : Achieved hd k G P l Λ ν := by
  obtain ⟨δ,hδ,hp,he⟩ := allowance P hr
  obtain ⟨t₀,ht₀,hth⟩ := threshold P ha hΛ hp
  obtain ⟨U,V,T,hU,hV,h⟩ := hw
  let D := t₀ + |T| + 1/δ + 1
  have hD : 1 ≤ D := by unfold D; linarith [abs_nonneg T,one_div_pos.mpr hδ]
  let u := fun j : ℕ => D*(1+j)
  have hb (j : ℕ) : D ≤ u j := le_mul_of_one_le_right (by linarith) (by simp)
  have ht (j) : T ≤ u j :=
    (show T ≤ D by unfold D; linarith [le_abs_self T,one_div_pos.mpr hδ]).trans (hb j)
  choose X hmem hlow high fits using fun j => h (u j) (ht j)
  let Y := fun j => Classical.choice (go (X j) j)
  have hH (j) : 0 < (X j).H := (FixedChart.diameters_pos (by omega) _).2
  have hlim : Tendsto (fun j => (X j).t) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro j
    apply le_trans _ (hlow j)
    exact (le_add_of_nonneg_left one_pos.le).trans
      (le_mul_of_one_le_left (by positivity) hD)
  have hsmall : Tendsto (fun j => (X j).H) atTop (𝓝 0) := by
    have hm := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlim)
    simpa only [Function.comp_def,Host.t,one_div,Real.log_inv,neg_neg,
      Real.exp_log (hH _)] using hm
  have hu : 0 < U := zero_lt_one.trans_le hU
  have hv : 0 < ν := zero_lt_one.trans hν
  refine ⟨X,Y,1+|Real.log Λ|+ν*(U*D+V),by have : 0 < D := zero_lt_one.trans_le hD; positivity,
    squeeze_zero (fun j => (FixedChart.diameters_pos (by omega) _).2.le)
      (fun j => (Y j).Y.maximumUpper) hsmall,?_⟩
  intro j
  have hl : t₀ ≤ (X j).t := (show t₀ ≤ D by unfold D; linarith [abs_nonneg T,one_div_pos.mpr hδ]).trans ((hb j).trans (hlow j))
  obtain ⟨h1,h2⟩ := hth _ (hH j) hl
  have hn : (j:ℝ) ≤ δ*(X j).t := by
    rw [mul_comm,← div_le_iff₀ hδ]
    apply le_trans _ (hlow j)
    have ht' : 1/δ ≤ D := by unfold D; linarith [abs_nonneg T]
    exact le_trans (le_of_eq (by ring : (j:ℝ)/δ = (1/δ)*j))
      (mul_le_mul ht' (by simp) (by positivity) (zero_le_one.trans hD))
  have ha' := finish hΛ hν ha _ (fits j) h1 h2 (half_gate he) hn (Y j)
  refine ⟨hmem j,ha', (log_bound _ hΛ (Y j) ha' h1).trans ?_,(Y j).output.2⟩
  have ht' := mul_le_mul_of_nonneg_left (high j) hv.le
  unfold u at ht'
  linarith only [ht',show 0 ≤ (1+|Real.log Λ|+ν*V)*(j:ℝ) by positivity]

theorem corollary_D3 (hd : 2 ≤ d) (hk : 1 ≤ k) (A : AffineBasis (Fin (d+1)) ℝ (E d))
    (hL : 1 ≤ L) :
    ∃ (P : InsertionConstants) (l : ℝ), 0 < l ∧ ∀ {K : Set (E d)}, IsCompact K →
      ∀ (G : Set (Host A L K)) (Λ ν a r : ℝ), 0 < Λ → 1 < ν → 0 < a → 1 ≤ r → r < ν →
      Windows G Λ ν a r → Achieved hd k G P l Λ ν := by
  obtain ⟨P,l,hl,go⟩ := stock hd hk A hL
  refine ⟨P,l,hl,?_⟩
  intro K _ G Λ ν a r hΛ hν ha _ hr hw
  exact select go hΛ hν ha hr hw

end RitzPk.Resolution.V09.Window
end
