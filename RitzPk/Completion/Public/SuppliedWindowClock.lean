import RitzPk.Completion.Public.SuppliedMeshesInterface
import RitzPk.Completion.Core.SuppliedScaleClock
import RitzPk.Completion.Geometry.FixedChartBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedWindow
open RitzMain.Analysis.Sobolev (E)
open Filter Set AvailableScales
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure Clock (B : SuppliedMappedFamily Ω) (ell Λ ν α a ρ β : ℝ) (onset : ℕ) where
  index : ℕ→ℕ
  ready : ∀J,onset≤ index J
  cofinal : Tendsto index atTop atTop
  time_nonneg : ∀J,0≤log₂ (ell/(B.mesh (index J)).maxDiameter)
  oldMinimum : ∀J,Λ*((B.mesh (index J)).maxDiameter)^ν≤
    (B.mesh (index J)).minDiameter
  hostMinimum : ∀J,Λ*((B.mesh (index J)).maxDiameter)^ν≤
    α*a*(B.mesh (index J)).maxDiameter*ρ^J
  energyGate : ∀J:ℕ,(max (log₂ β) 0+2)*(J : ℝ)≤
    log₂ (ell/(B.mesh (index J)).maxDiameter)
  linearConstant : ℝ
  linearConstant_pos : 0<linearConstant
  linearTime : ∀J,log₂ (ell/(B.mesh (index J)).maxDiameter)≤
    linearConstant*(1+(J : ℝ))

theorem exists_clock (hd : 2≤d) (B : SuppliedMappedFamily Ω)
    (ell Λ ν α a ρ β : ℝ) (hell : 0<ell) (hΛ : 0<Λ) (hν : 1<ν)
    (hα : 0<α) (ha : 0<a) (hρ : 0<ρ) (hβ : 0<β)
    (windows : UsefulWindows B ell) (onset : ℕ) :
    Nonempty (Clock B ell Λ ν α a ρ β onset) := by
  classical
  obtain ⟨K,A,T₀,hK,hA,hw⟩ := windows Λ ν hΛ hν
  let t : ℕ→ℝ := fun i => log₂ (ell/(B.mesh i).maxDiameter)
  let χ : ℝ := log₂ (Λ*ell^(ν-1)/(α*a))
  let offset : ℝ := 1+max T₀ 0+max (SuppliedScale.prefixBound t onset) 0+
    max (χ/(ν-1)) 0
  let slope : ℝ := 1+max (-log₂ ρ) 0/(ν-1)+(max (log₂ β) 0+2)
  have hv : 0<ν-1 := sub_pos.mpr hν
  have hoff : 0<offset := by
    dsimp only [offset]
    linarith [le_max_right T₀ 0,le_max_right (SuppliedScale.prefixBound t onset) 0,
      le_max_right (χ/(ν-1)) 0]
  have hslope : 1≤slope := by
    dsimp only [slope]
    linarith [div_nonneg (le_max_right (-log₂ ρ) 0) hv.le,le_max_right (log₂ β) 0]
  have hstart : T₀≤offset := by
    dsimp only [offset]
    linarith [le_max_left T₀ 0,le_max_right (SuppliedScale.prefixBound t onset) 0,
      le_max_right (χ/(ν-1)) 0]
  have hprefix : SuppliedScale.prefixBound t onset≤offset := by
    dsimp only [offset]
    linarith [le_max_right T₀ 0,le_max_left (SuppliedScale.prefixBound t onset) 0,
      le_max_right (χ/(ν-1)) 0]
  have hχ : χ≤(ν-1)*offset := by
    have hh : χ/(ν-1)≤offset := by
      dsimp only [offset]
      linarith [le_max_right T₀ 0,le_max_right (SuppliedScale.prefixBound t onset) 0,
        le_max_left (χ/(ν-1)) 0]
    nlinarith [(div_le_iff₀ hv).mp hh]
  have hrho : -log₂ ρ≤(ν-1)*slope := by
    have hh : max (-log₂ ρ) 0/(ν-1)≤slope := by
      dsimp only [slope]
      linarith [le_max_right (log₂ β) 0]
    have hh' := (div_le_iff₀ hv).mp hh
    nlinarith [le_max_left (-log₂ ρ) 0]
  have henergy : max (log₂ β) 0+2≤slope := by
    dsimp only [slope]
    linarith [div_nonneg (le_max_right (-log₂ ρ) 0) hv.le]
  have hselect : ∀J:ℕ,∃i:ℕ,
      offset+slope*J≤t i ∧ t i≤K*(offset+slope*J)+A ∧
      Λ*((B.mesh i).maxDiameter)^ν≤(B.mesh i).minDiameter := by
    intro J
    exact hw (offset+slope*J)
      (hstart.trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hslope)
        (Nat.cast_nonneg J))))
  choose index hlo hup hmin using hselect
  let C : ℝ := 1+|K*offset+A|+|K*slope|
  have hC : 0<C := by dsimp only [C]; positivity
  have htcofinal : Tendsto (fun J => t (index J)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro J
    have hh := mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg (α := ℝ) J)
    linarith [hlo J]
  refine ⟨{
    index := index
    ready := fun J => SuppliedScale.index_ge_of_time_ge_prefix
      (hprefix.trans ((le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hslope)
        (Nat.cast_nonneg J))).trans (hlo J)))
    cofinal := SuppliedScale.index_tendsto_of_time htcofinal
    time_nonneg := ?_
    oldMinimum := hmin
    hostMinimum := ?_
    energyGate := ?_
    linearConstant := C
    linearConstant_pos := hC
    linearTime := ?_ }⟩
  · intro J
    exact hoff.le.trans ((le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hslope)
      (Nat.cast_nonneg J))).trans (hlo J))
  · intro J
    have hH := (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (index J))).2
    have hbudget : log₂ (Λ*ell^(ν-1))-(ν-1)*t (index J)≤
        log₂ (α*a)+(J : ℝ)*log₂ ρ := by
      have hs := mul_le_mul_of_nonneg_left (hlo J) hv.le
      have hr := mul_le_mul_of_nonneg_right hrho (Nat.cast_nonneg (α := ℝ) J)
      have hχid : χ=log₂ (Λ*ell^(ν-1))-log₂ (α*a) := by
        dsimp only [χ,log₂]
        rw [Real.log_div (mul_pos hΛ (Real.rpow_pos_of_pos hell _)).ne'
          (mul_pos hα ha).ne']
        ring
      rw [hχid] at hχ
      nlinarith
    have hidentity : exp₂ (log₂ (α*a)+(J : ℝ)*log₂ ρ)=(α*a)*ρ^J := by
      rw [exp₂_add,exp₂_log₂ (mul_pos hα ha),exp₂_nat_mul,exp₂_log₂ hρ]
    calc
      _ = (B.mesh (index J)).maxDiameter*
          exp₂ (log₂ (Λ*ell^(ν-1))-(ν-1)*t (index J)) :=
        (polynomial_target_identity hell hH hΛ ν).symm
      _ ≤ (B.mesh (index J)).maxDiameter*exp₂ (log₂ (α*a)+(J : ℝ)*log₂ ρ) :=
        mul_le_mul_of_nonneg_left (exp₂_mono hbudget) hH.le
      _ = α*a*(B.mesh (index J)).maxDiameter*ρ^J := by rw [hidentity]; ring
  · intro J
    have he := mul_le_mul_of_nonneg_right henergy (Nat.cast_nonneg (α := ℝ) J)
    linarith [hlo J]
  · intro J
    have hn := Nat.cast_nonneg (α := ℝ) J
    have h0 := le_abs_self (K*offset+A)
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (K*slope)) hn
    have h2 := mul_nonneg (abs_nonneg (K*offset+A)) hn
    have h3 := abs_nonneg (K*slope)
    dsimp only [C]
    nlinarith [hup J]

/-- Grading controls the logarithm of the actual final minimum.
The original maximum and the final minimum occur in this SAME estimate. -/
theorem actual_log_from_grading {ell H μ Λ ν : ℝ}
    (hell : 0<ell) (hH : 0<H) (hΛ : 0<Λ) (hν : 0≤ν)
    (hsmall : H≤ell) (horder : μ≤H) (hgrade : Λ*H^ν≤μ) :
    logScale ell μ≤1+|Real.log Λ+(ν-1)*Real.log ell|+
      ν*Real.log 2*log₂ (ell/H) := by
  have hμ : 0<μ := (mul_pos hΛ (Real.rpow_pos_of_pos hH ν)).trans_le hgrade
  have hr : 0<μ/ell := div_pos hμ hell
  have hr1 : μ/ell≤1 := (div_le_one hell).mpr (horder.trans hsmall)
  have hlr : Real.log (μ/ell)≤0 := Real.log_nonpos hr.le hr1
  have hlog := Real.log_le_log (mul_pos hΛ (Real.rpow_pos_of_pos hH ν)) hgrade
  rw [Real.log_mul hΛ.ne' (Real.rpow_pos_of_pos hH ν).ne',
    Real.rpow_def_of_pos hH,Real.log_exp] at hlog
  rw [logScale,abs_of_nonpos hlr,Real.log_div hμ.ne' hell.ne']
  have ht : Real.log 2*log₂ (ell/H)=Real.log ell-Real.log H := by
    rw [log₂,Real.log_div hell.ne' hH.ne']
    field_simp [log_two_pos.ne']
  have htν : ν*(Real.log 2*log₂ (ell/H)) = ν*(Real.log ell-Real.log H) :=
    congrArg (fun z : ℝ => ν*z) ht
  linarith only [hlog,htν,neg_le_abs (Real.log Λ+(ν-1)*Real.log ell)]

theorem exists_linear_log_constant {ell Λ ν C : ℝ}
    (hell : 0<ell) (hΛ : 0<Λ) (hν : 0<ν) (hC : 0<C) :
    ∃L:ℝ,0<L ∧ ∀(J:ℕ)(H μ:ℝ),0<H → H≤ell → μ≤H →
      Λ*H^ν≤μ → log₂ (ell/H)≤C*(1+(J:ℝ)) →
      logScale ell μ≤L*(1+(J:ℝ)) := by
  let A : ℝ := 1+|Real.log Λ+(ν-1)*Real.log ell|
  let L : ℝ := A+ν*Real.log 2*C
  have hA : 0<A := by dsimp only [A]; positivity
  have hL : 0<L := add_pos hA (mul_pos (mul_pos hν log_two_pos) hC)
  refine ⟨L,hL,?_⟩
  intro J H μ hH hsmall horder hgrade htime
  have hlog := actual_log_from_grading hell hH hΛ hν.le hsmall horder hgrade
  have hmul := mul_le_mul_of_nonneg_left htime (mul_pos hν log_two_pos).le
  have hA' := mul_nonneg hA.le (Nat.cast_nonneg (α := ℝ) J)
  dsimp only [A,L] at *
  nlinarith

end RitzPk.Completion.Public.SuppliedWindow
