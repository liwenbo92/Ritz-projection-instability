import RitzPk.IntrinsicBank

/-!
# Selection when the host is only known to dominate the old minimum

We separate the exponent q of the available old minimum from the
exponent ν of the scale budget. This version of SuppliedWindow.Clock
uses a single power window. There is no uniform adjacent-size premise.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

def Windows (B : SuppliedMappedFamily Ω) (ell a q : ℝ) : Prop :=
  ∃ K A T₀ : ℝ, 1 ≤ K ∧ 0 ≤ A ∧ ∀ T : ℝ, T₀ ≤ T → ∃ i : ℕ,
    T ≤ log₂ (ell/(B.mesh i).maxDiameter) ∧
    log₂ (ell/(B.mesh i).maxDiameter) ≤ K*T+A ∧
    a*((B.mesh i).maxDiameter)^q ≤ (B.mesh i).minDiameter

structure Clock (B : SuppliedMappedFamily Ω) (ell Λ ν α a q ρ β : ℝ) (onset : ℕ) where
  index : ℕ→ℕ
  ready : ∀J,onset≤ index J
  cofinal : Tendsto index atTop atTop
  time_nonneg : ∀J,0≤log₂ (ell/(B.mesh (index J)).maxDiameter)
  oldMinimum : ∀J,a*((B.mesh (index J)).maxDiameter)^q≤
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
    (ell Λ ν α a q ρ β : ℝ) (hell : 0<ell) (hΛ : 0<Λ) (hν : 1<ν)
    (hα : 0<α) (ha : 0<a) (hρ : 0<ρ) (_hβ : 0<β)
    (windows : Windows B ell a q) (onset : ℕ) :
    Nonempty (Clock B ell Λ ν α a q ρ β onset) := by
  classical
  obtain ⟨K,A,T₀,hK,hA,hw⟩ := windows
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
  have hslope : 1≤ slope := by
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
    have hh : max (-log₂ ρ) 0/(ν-1)≤ slope := by
      dsimp only [slope]
      linarith [le_max_right (log₂ β) 0]
    have hh' := (div_le_iff₀ hv).mp hh
    nlinarith [le_max_left (-log₂ ρ) 0]
  have henergy : max (log₂ β) 0+2≤ slope := by
    dsimp only [slope]
    linarith [div_nonneg (le_max_right (-log₂ ρ) 0) hv.le]
  have hselect : ∀J:ℕ,∃i:ℕ,
      offset+slope*J≤t i ∧ t i≤K*(offset+slope*J)+A ∧
      a*((B.mesh i).maxDiameter)^q≤(B.mesh i).minDiameter := by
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
    have hH := (Completion.Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (index J))).2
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

theorem pay_minimum {H μ a Λ ν α q τ : ℝ} {j : ℕ} (hH : 0 < H) (hα : 0 < α)
    (hτ : 0 < τ) (hμ : a*H^q ≤ μ) (hp : Λ*H^(1+ν-q) ≤ α*a*H*τ^j) :
    Λ*H^ν ≤ α*μ*τ^j := by
  calc
    _ = Λ*H^(1+ν-q) * H^(q-1) := by
      rw [mul_assoc,← Real.rpow_add hH]
      congr 2
      ring
    _ ≤ α*a*H*τ^j * H^(q-1) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = α*(a*H^q)*τ^j := by
      have he : H * H^(q-1) = H^q := by
        nth_rw 1 [← Real.rpow_one H]
        rw [← Real.rpow_add hH]
        congr 1
        ring
      rw [← he]
      ring
    _ ≤ _ := by gcongr

end RitzPk.AffineInterior
