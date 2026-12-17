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

def ratio (X : Host A L K) := Real.log (1/X.h) / X.t
def layers (X : Host A L K) := SuppliedScale.depth X.t
def sizeLog (X : Host A L K) (Y : OneHostReplacement X.R.mesh) :=
  1 + |Real.log Y.mesh.minDiameter|

theorem range (X : Host A L K) (hd : 2 ≤ d) :
    0 < X.h ∧ X.h ≤ X.H ∧ 0 < X.H :=
  ⟨(FixedChart.diameters_pos (by omega) _).1,(FixedChart.cell_diameter_bounds X.R.mesh X.i).1.trans
    (FixedChart.cell_diameter_bounds X.R.mesh X.i).2,(FixedChart.diameters_pos (by omega) _).2⟩

theorem sizes (X : Host A L K) (hu : X.H < 1) (Y : Work hd k P l X (layers X)) :
    X.t ≤ sizeLog X Y.Y ∧ sizeLog X Y.Y ≤
      Real.log (1/X.h) + (1-Real.log P.alpha) + (layers X:ℝ)*(-Real.log P.rho) := by
  obtain ⟨hm,h,hH⟩ := range X hd
  have hμ := (FixedChart.diameters_pos (by omega : 0 < d) Y.Y.mesh).1
  have hle := Y.Y.minimumUpper.trans h
  have hbound : P.alpha*X.h*P.rho^(layers X) ≤ Y.Y.mesh.minDiameter := by
    apply (le_min _ _).trans Y.minimum
    · exact (mul_le_of_le_one_right (mul_pos P.alpha_pos hm).le
        (pow_le_one₀ P.rho_pos.le P.rho_lt_one.le)).trans
        (mul_le_of_le_one_left hm.le P.alpha_le_one)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (FixedChart.cell_diameter_bounds X.R.mesh X.i).1 P.alpha_pos.le) (pow_pos P.rho_pos _).le
  have hh := Real.log_le_log (mul_pos (mul_pos P.alpha_pos hm) (pow_pos P.rho_pos _)) hbound
  rw [Real.log_mul (mul_pos P.alpha_pos hm).ne' (pow_pos P.rho_pos _).ne',
    Real.log_mul P.alpha_pos.ne' hm.ne',Real.log_pow] at hh
  rw [sizeLog,abs_of_nonpos (Real.log_nonpos hμ.le (hle.trans hu.le)),Host.t,
    one_div,Real.log_inv,one_div,Real.log_inv]
  constructor <;> linarith only [Real.log_le_log hμ hle,hh]

variable {X : ℕ → Host A L K}

theorem select_ratio (hd : 2 ≤ d) (P : InsertionConstants)
    (hf : Tendsto (fun i => (X i).H) atTop (𝓝 0))
    (hs : ∀ p : ℝ, 1 < p → ∀ N : ℕ, ∃ i, N ≤ i ∧ ratio (X i) ≤ p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => ratio (X (φ j))) atTop (𝓝 1) ∧
      ∀ j, j ≤ layers (X (φ j)) ∧ (X (φ j)).H < 1 ∧
        (layers (X (φ j)) : ℝ)*Real.log (2*P.normBase) ≤ (X (φ j)).t*(1/2) := by
  have ht : Tendsto (fun i => (X i).t) atTop atTop :=
    SuppliedScale.time_tendsto one_pos (fun i => (range (X i) hd).2.2) hf
  have hz := (SuppliedScale.depth_sublinear ht).mul_const (Real.log (2*P.normBase))
  rw [zero_mul] at hz
  have h (j : ℕ) : ∃ i, j ≤ i ∧ 1 ≤ ratio (X i) ∧ ratio (X i) ≤ 1 + 1/((j:ℝ)+1) ∧
      j ≤ layers (X i) ∧ (X i).H < 1 ∧
      (layers (X i) : ℝ)*Real.log (2*P.normBase) ≤ (X i).t*(1/2) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (((eventually_ge_atTop j).and
      (hf.eventually (gt_mem_nhds one_pos))).and (((SuppliedScale.depth_tendsto ht).eventually
        (eventually_ge_atTop j)).and (hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))))
    obtain ⟨i,hi,hi'⟩ := hs _ (lt_add_of_pos_right _ (by positivity : 0 < 1/((j:ℝ)+1))) N
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hN i hi
    obtain ⟨h5,h6,h7⟩ := range (X i) hd
    refine ⟨i,h1,(logRatio_bounds h5 h6 h2).1,hi',h3,h2,?_⟩
    have ht' : 0 < (X i).t := Real.log_pos ((one_lt_div h7).mpr h2)
    rw [mul_comm (X i).t,← div_le_iff₀ ht',mul_div_right_comm]
    exact le_of_lt h4
  choose ψ hψ lo up hn hu he using h
  obtain ⟨φ,hφ,hφ'⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hψ tendsto_id)
  have ht' : Tendsto (fun j : ℕ => 1 + 1/((j:ℝ)+1)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
  have hlim : Tendsto (fun j => ratio (X (ψ j))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' lo up
  exact ⟨ψ ∘ φ,hφ',hlim.comp hφ.tendsto_atTop,fun j => ⟨(hφ.id_le j).trans (hn _),hu _,he _⟩⟩

end RitzPk.Resolution.V09.Window
end
