import V09Audit.Cofinal
import V09Audit.Sparse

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

def Works (hd : 2 ≤ d) (k : ℕ) (P : InsertionConstants) (l : ℝ)
    (X : ℕ → Host A L K) :=
  ∃ Y : ∀ j, Work hd k P l (X j) (layers (X j)),
    (∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∀ᶠ j in atTop, Λ*(Y j).Y.mesh.maxDiameter^ν ≤ (Y j).Y.mesh.minDiameter) ∧
    Tendsto (fun j => sizeLog (X j) (Y j).Y / (X j).t) atTop (𝓝 1) ∧
    (∀ p : ℝ, Tendsto (fun j => response (X j) (Y j)/(sizeLog (X j) (Y j).Y)^p) atTop atTop) ∧
    (∀ᶠ j in atTop, let z := sizeLog (X j) (Y j).Y;
                     P.signal*Real.exp ((Real.log P.gamma/4)*z/Real.log (2+z)) ≤
                       response (X j) (Y j)) ∧
    (∀ j, j ≤ layers (X j) ∧ tsupport ((Y j).w : E d → ℝ) ⊆ K ∧
      (3 ≤ d → ‖H01_gradient (X j).D (H01_test _ (Y j).w)‖ ≤ P.energy*(1/2:ℝ)^j))

theorem build (hd : 2 ≤ d) (X : ℕ → Host A L K)
    (hf : Tendsto (fun i => (X i).H) atTop (𝓝 0))
    (hr : Tendsto (fun j => ratio (X j)) atTop (𝓝 1))
    (gate : ∀ j, j ≤ layers (X j) ∧ (X j).H < 1 ∧
        (layers (X j) : ℝ)*Real.log (2*P.normBase) ≤ (X j).t*(1/2))
    (go : ∀ (X : Host A L K) (n : ℕ), Nonempty (Work hd k P l X n)) :
    Works hd k P l X := by
  let Y := fun j => Classical.choice (go (X j) (layers (X j)))
  let z := fun j => sizeLog (X j) (Y j).Y
  have ht : Tendsto (fun i => (X i).t) atTop atTop :=
    SuppliedScale.time_tendsto one_pos (fun i => (range (X i) hd).2.2) hf
  have ht' (j) : 0 < (X j).t := Real.log_pos
    ((one_lt_div (range (X j) hd).2.2).mpr (gate j).2.1)
  have hz := limit hd hf hr Y
  have h2 : ∀ᶠ j in atTop, z j ≤ 2*(X j).t := by
    filter_upwards [hz.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with j hj
    exact (div_le_iff₀ (ht' j)).mp (le_of_lt hj)
  have h1 (j) : 1 ≤ z j := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨Y,fun _ _ => eventually_grade hd hf (fun j => (Y j).Y) hz,hz,?_,?_,?_⟩
  · have weak := SuppliedScale.weak_log_of_time_bound ht (by norm_num : (0:ℝ)<2) h1
      (h2.mono fun j hj => hj.trans (by linarith))
    intro p
    have hh := AvailableScales.all_log_powers_of_weak_log P.signal_pos P.gamma_gt_one
      (SuppliedScale.depth_tendsto ht) h1 weak (output := fun j => response (X j) (Y j))
      (fun j => (Y j).output.2) (max p 0) (le_max_right _ _)
    apply tendsto_atTop_mono _ hh
    intro j
    exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (h1 j)) _)
      (Real.rpow_le_rpow_of_exponent_le (h1 j) (le_max_left _ _))
  · filter_upwards [h2,eventually_ge_atTop 1] with j hj hj1
    have e := SuppliedScale.logarithmic_growth (ht' j) (sizes (X j) (gate j).2.1 (Y j)).1
      (by norm_num : (0:ℝ)<2) hj P.signal_pos P.gamma_gt_one (Y j).output.2
    have hγ := zero_lt_one.trans P.gamma_gt_one
    have hlinear : P.signal*P.gamma ≤ response (X j) (Y j) :=
      (mul_le_mul_of_nonneg_left (le_self_pow₀ P.gamma_gt_one.le
        (Nat.ne_of_gt (hj1.trans (gate j).1))) P.signal_pos.le).trans (Y j).output.2
    let t := (Real.log P.gamma/4)*z j/Real.log (2+z j)
    change P.signal * Real.exp t ≤ response (X j) (Y j)
    have ee : P.signal/P.gamma*Real.exp (t+t) ≤ response (X j) (Y j) := by
      rw [show t+t = Real.log P.gamma/2*z j/Real.log (2+z j) by dsimp [t]; ring]
      exact e
    have heq : (P.signal * Real.exp t)^2 =
        P.signal*P.gamma*(P.signal/P.gamma*Real.exp (t+t)) := by
      rw [Real.exp_add]
      field_simp
    have hs := mul_le_mul hlinear ee
      (mul_nonneg (div_pos P.signal_pos hγ).le (Real.exp_pos _).le) ENNReal.toReal_nonneg
    rw [← heq,← sq] at hs
    exact le_of_sq_le_sq hs ENNReal.toReal_nonneg
  intro j
  obtain ⟨hn,hu,he⟩ := gate j
  refine ⟨hn,(Y j).support.trans (interior_subset.trans (X j).localizes),?_⟩
  intro hd3
  have he' : (layers (X j) : ℝ)/(X j).t*Real.log (2*P.normBase) ≤ 1/2 := by
    rw [← mul_div_right_comm,div_le_iff₀ (ht' j),mul_comm (1/2:ℝ)]
    exact he
  apply (Y j).energy.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ P.energy_pos.le
  exact (decay hd3 (range (X j) hd).2.2 hu.le
    (FixedChart.cell_diameter_pos (by omega) _ (X j).i)
    (FixedChart.cell_diameter_bounds (X j).R.mesh (X j).i).2 (half_gate he')
    (le_of_eq (div_mul_cancel₀ _ (ht' j).ne').symm)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)

theorem sparse_iff (hd : 2 ≤ d) (hk : 1 ≤ k) (A : AffineBasis (Fin (d+1)) ℝ (E d))
    (hL : 1 ≤ L) :
    ∃ (P : InsertionConstants) (l : ℝ), 0 < l ∧
    ∀ {K : Set (E d)} (X : ℕ → Host A L K), IsCompact K →
      Tendsto (fun i => (X i).H) atTop (𝓝 0) →
      (Filter.liminf (fun j => ratio (X j)) atTop = 1 ↔
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Works hd k P l (X ∘ φ)) := by
  obtain ⟨P,l,hl,go⟩ := stock hd hk A hL
  refine ⟨P,l,hl,?_⟩
  intro K X _ hf
  have hlo : ∀ᶠ i in atTop, 1 ≤ ratio (X i) := by
    filter_upwards [hf.eventually (gt_mem_nhds one_pos)] with i hi
    exact (logRatio_bounds (range (X i) hd).1 (range (X i) hd).2.1 hi).1
  rw [real_liminf_one_iff _ hlo]
  constructor
  · intro hs
    obtain ⟨φ,hφ,hr,gate⟩ := select_ratio hd P hf hs
    exact ⟨φ,hφ,build hd (X ∘ φ) (hf.comp hφ.tendsto_atTop) hr gate go⟩
  rintro ⟨φ,hφ,Y,hg,_⟩
  exact necessary hd hf hφ.tendsto_atTop (fun j => (Y j).Y) hg

end RitzPk.Resolution.V09.Window
end
