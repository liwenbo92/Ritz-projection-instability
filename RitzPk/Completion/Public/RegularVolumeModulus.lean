import RitzPk.Completion.Core.PolynomialCriticalClock
import RitzPk.Completion.Geometry.CompactHolderBound
import RitzPk.Completion.Geometry.HostNullTransport

/-! Reuse the finite compactness argument at order one. The codomains of
ordinary and iterated derivatives differ. Their difference norms agree. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology Classical BigOperators
variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem first_difference_norm (f : E d → E d) (x y : E d) :
    ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y‖ =
      ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
  change ‖iteratedFDeriv ℝ (0+1) f x - iteratedFDeriv ℝ (0+1) f y‖ = _
  simp only [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_zero_eq_comp,
    Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map]

theorem oldDerivativeModulus_eq (R : FixedRealization Ω) :
    oldDerivativeModulus R = fullVolumeModulus R 1 := by
  funext t
  simp only [oldDerivativeModulus,fullVolumeModulus,first_difference_norm]

def first_extension {T : MappedCell d} (E₀ : RegularCellExtension T m) (hm : 1 ≤ m) :
    RegularCellExtension T 1 where
  neighborhood := E₀.neighborhood
  neighborhood_open := E₀.neighborhood_open
  contains := E₀.contains
  regular := E₀.regular.of_le (by exact_mod_cast hm)
  nonsingular := E₀.nonsingular

/-- The scale term survives even for charts with constant derivative. -/
theorem volumeVariation_lower_bound (R : FixedRealization Ω) (t : ℝ) :
    |t| ≤ oldDerivativeModulus R t := by
  unfold oldDerivativeModulus
  apply le_add_of_nonneg_right
  apply Real.sSup_nonneg
  rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
  exact norm_nonneg _

theorem volumeVariation_nonnegative (R : FixedRealization Ω) (t : ℝ) :
    0 ≤ oldDerivativeModulus R t :=
  (abs_nonneg t).trans (volumeVariation_lower_bound R t)

theorem volumeVariation_monotone (R : FixedRealization Ω)
    (hm : 1 ≤ m) (reg : ∀ i, RegularCellExtension (R.mesh.T i) m) :
    MonotoneOn (oldDerivativeModulus R) (Ici 0) := by
  rw [oldDerivativeModulus_eq]
  exact fullVolumeModulus_monotone R (fun i => first_extension (reg i) hm)

theorem volumeVariation_tends_zero (R : FixedRealization Ω)
    (hm : 1 ≤ m) (reg : ∀ i, RegularCellExtension (R.mesh.T i) m) :
    Tendsto (oldDerivativeModulus R) (𝓝 (0 : ℝ)) (𝓝 0) := by
  rw [oldDerivativeModulus_eq]
  exact fullVolumeModulus_tends_zero R (fun i => first_extension (reg i) hm)

theorem volumeVariation_linear (S : RegularRealization Ω m) :
    ∃ b : ℝ, 0 < b ∧ (2 ≤ m → ∀ t : ℝ, 0 ≤ t →
      oldDerivativeModulus S.toFixedRealization t ≤ b*t) := by
  by_cases hm : 2 ≤ m
  · have htop (i : Fin S.mesh.n) :
        TopDerivativeHolder 1 1 (S.mesh.T i).forward (S.mesh.T i).refCell := by
      let T := S.mesh.T i
      let A := S.regularCell i
      have hc : ContDiffOn ℝ 2 T.forward A.neighborhood := A.regular.of_le (by exact_mod_cast hm)
      have hd : ContinuousOn (fderiv ℝ T.forward) T.refCell :=
        (hc.continuousOn_fderiv_of_isOpen A.neighborhood_open (by norm_num)).mono A.contains
      have hg (x : E d) (hx : x ∈ T.refCell) :
          Geometry.HolderGerm 1 (fderiv ℝ T.forward) x :=
        (Geometry.HolderJet.of_C2 (hc.contDiffAt (A.neighborhood_open.mem_nhds (A.contains hx)))
          zero_lt_one le_rfl).2
      obtain ⟨L,hL,hl⟩ := Geometry.HolderGerm.on_compact zero_lt_one
        (Geometry.Host.chart_ref_compact T) hd hg
      refine ⟨L,hL,?_⟩
      intro x hx y hy
      rw [first_difference_norm]
      exact hl x hx y hy
    obtain ⟨C,hC,hw⟩ := fullVolumeModulus_oscillation_bound S.toFixedRealization zero_lt_one htop
    refine ⟨1+C,by linarith,?_⟩
    intro _ t ht
    rw [oldDerivativeModulus_eq,add_mul,one_mul]
    simpa only [abs_of_nonneg ht,Real.rpow_one] using hw t
  · exact ⟨1,zero_lt_one,fun h => False.elim (hm h)⟩

end RitzPk.Completion.Public
