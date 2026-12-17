import RitzPk.Completion.Public.SuppliedWindowConstruction
import RitzPk.Completion.Public.SuppliedPowerClock
import RitzPk.Completion.Public.SuppliedNormalizedConstruction

/-! Useful subsequences need not have monotone times. A first crossing
also works after any finite transient. The one old multiplier and the
power-sized host are paid on the same index. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open Filter Set SuppliedNormalized AvailableScales SuppliedWindow
open RitzMain.Analysis.Sobolev
open scoped Topology Distributions ENNReal

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def backgroundTime (B : SuppliedMappedFamily Ω) (ell : ℝ) (i : ℕ) : ℝ :=
  log₂ (ell/(B.mesh i).maxDiameter)

def boundedLogGaps (t : ℕ → ℝ) : Prop :=
  ∃ K A : ℝ, 1 ≤ K ∧ 0 ≤ A ∧ ∀ᶠ i in atTop, t (i+1) ≤ K*t i + A

theorem first_time_crossing (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (gap : boundedLogGaps t) (good : ℕ → Prop) (hg : ∀ᶠ i in atTop, good i) :
    ∃ K A T₀ : ℝ, 1 ≤ K ∧ 0 ≤ A ∧ ∀ T : ℝ, T₀ ≤ T →
      ∃ i : ℕ, T ≤ t i ∧ t i ≤ K*T+A ∧ good i := by
  classical
  obtain ⟨K,A,hK,hA,hgap⟩ := gap
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hgap.and hg)
  refine ⟨K,A,t m + 1,hK,hA,?_⟩
  intro T hT
  have hex : ∃ i, m ≤ i ∧ T ≤ t i :=
    ((eventually_ge_atTop m).and (ht.eventually (eventually_ge_atTop T))).exists
  let i := Nat.find hex
  have hi : m ≤ i ∧ T ≤ t i := Nat.find_spec hex
  have hmi : m < i := lt_of_le_of_ne hi.1 (by
    intro eq
    rw [eq] at hT
    linarith [hi.2])
  have hp : t (i-1) < T := by
    apply lt_of_not_ge
    intro h
    exact Nat.find_min hex (show i-1 < i by omega) ⟨by omega,h⟩
  have hprev := (hm (i-1) (by omega)).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hprev
  exact ⟨i,hi.2,hprev.trans (add_le_add
    (mul_le_mul_of_nonneg_left hp.le (zero_le_one.trans hK)) le_rfl),(hm i hi.1).2⟩

theorem backgroundTime_tendsto (hd : 0 < d) (B : SuppliedMappedFamily Ω)
    {ell : ℝ} (hell : 0 < ell) : Tendsto (backgroundTime B ell) atTop atTop := by
  have h := SuppliedScale.time_tendsto hell
    (fun i => (Geometry.FixedChart.diameters_pos hd (B.mesh i)).2) B.fine
  apply tendsto_atTop.2
  intro x
  filter_upwards [h.eventually (eventually_ge_atTop (x*Real.log 2))] with i hi
  exact (le_div_iff₀ log_two_pos).mpr hi

namespace SuppliedWindow

/-- This is a one-pair statement. It makes no assertion about other
requests, and all geometric constants are already fixed in P. -/
theorem select_power (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (hd : 2 ≤ d) (P : InsertionBank B N k hd)
    {ell Λ ν r a : ℝ} (hell : 0 < ell) (hΛ : 0 < Λ) (hr : r < ν) (ha : 0 < a)
    (idx : ℕ → ℕ) (hidx : Tendsto idx atTop atTop)
    (hgaps : boundedLogGaps (backgroundTime B ell ∘ idx))
    (hold : ∀ᶠ i in atTop, Λ*((B.mesh (idx i)).maxDiameter)^ν ≤ (B.mesh (idx i)).minDiameter)
    (hhost : ∀ᶠ i in atTop,
      a*ell*((B.mesh (idx i)).maxDiameter/ell)^r ≤ hostSize B N (idx i)) :
    Nonempty (Selection B N hd P ell Λ ν) := by
  classical
  let t := backgroundTime B ell
  obtain ⟨K,A,T₀,hK,hA,hw⟩ := first_time_crossing (t ∘ idx)
    ((backgroundTime_tendsto (by omega) B hell).comp hidx)
    hgaps (fun i => P.onset ≤ idx i ∧
      Λ*((B.mesh (idx i)).maxDiameter)^ν ≤ (B.mesh (idx i)).minDiameter ∧
      a*ell*((B.mesh (idx i)).maxDiameter/ell)^r ≤ hostSize B N (idx i))
    ((hidx.eventually (eventually_ge_atTop P.onset)).and (hold.and hhost))
  let v := (ν-r)*Real.log 2
  let b := -Real.log P.constants.rho
  let c := SuppliedPower.hostCost ell Λ P.constants.alpha a ν
  let e := max (log₂ (P.constants.normBase^2)) 0 + 2
  have hv : 0 < v := mul_pos (sub_pos.mpr hr) log_two_pos
  have hb : 0 < b := neg_pos.mpr (Real.log_neg P.constants.rho_pos P.constants.rho_lt_one)
  have he : 0 < e := by unfold e; linarith [le_max_right (log₂ (P.constants.normBase^2)) 0]
  let u := 1+|T₀|+|c/v|
  let s := 1+b/v+e
  have hu : 0 < u := by unfold u; positivity
  have hstart : T₀ ≤ u := by unfold u; linarith [le_abs_self T₀,abs_nonneg (c/v)]
  have hc : c ≤ u*v := (div_le_iff₀ hv).mp
    (by unfold u; linarith [le_abs_self (c/v),abs_nonneg T₀])
  have hs : 1 ≤ s := by unfold s; linarith [div_pos hb hv]
  have hse : e ≤ s := by unfold s; linarith [div_pos hb hv]
  have hsb : b ≤ s*v := (div_le_iff₀ hv).mp (by unfold s; linarith)
  have hw' (J : ℕ) := hw (u+s*J)
    (hstart.trans (le_add_of_nonneg_right
      (mul_nonneg (zero_le_one.trans hs) (Nat.cast_nonneg J))))
  choose j hj using hw'
  have hlo (J : ℕ) := (hj J).1
  have hup (J : ℕ) := (hj J).2.1
  have hgood (J : ℕ) := (hj J).2.2
  let f : ℕ → ℕ := fun J => idx (j J)
  have htime (J : ℕ) : (J : ℝ) ≤ t (f J) := by
    apply le_trans _ (hlo J)
    linarith [mul_le_mul_of_nonneg_right hs ((Nat.cast_nonneg J : (0:ℝ) ≤ J))]
  have ht : Tendsto (fun J => t (f J)) atTop atTop :=
    tendsto_atTop_mono htime (tendsto_natCast_atTop_atTop (R := ℝ))
  let C := 1+|K*u+A|+|K*s|
  refine ⟨{
    index := f
    ready := fun J => (hgood J).1
    cofinal := SuppliedScale.index_tendsto_of_time (t := t) (index := f) ht
    time_nonneg := fun J => (Nat.cast_nonneg J).trans (htime J)
    oldMinimum := fun J => (hgood J).2.1
    hostMinimum := ?_
    energyGate := ?_
    linearConstant := C
    linearConstant_pos := by dsimp only [C]; positivity
    linearTime := ?_ }⟩
  · intro J
    have hH := (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (B.mesh (f J))).2
    have logid : t (f J)*v = (ν-r)*SuppliedScale.time ell (B.mesh (f J)).maxDiameter := by
      dsimp only [t,backgroundTime,log₂,v,SuppliedScale.time]
      field_simp [log_two_pos.ne'] <;> ring
    have hpaid : c+b*J ≤ (ν-r)*SuppliedScale.time ell (B.mesh (f J)).maxDiameter := by
      rw [← logid]
      have hl : u+s*J ≤ t (f J) := hlo J
      nlinarith [mul_le_mul_of_nonneg_right hl hv.le,
        mul_le_mul_of_nonneg_right hsb ((Nat.cast_nonneg J : (0:ℝ) ≤ J))]
    refine (SuppliedPower.host_budget (r := r) J hell hH hΛ P.constants.alpha_pos
      ha P.constants.rho_pos hpaid).trans ?_
    have hm := mul_le_mul_of_nonneg_left (hgood J).2.2 P.constants.alpha_pos.le
    apply mul_le_mul_of_nonneg_right _ (pow_pos P.constants.rho_pos J).le
    simpa only [mul_assoc] using hm
  · intro J
    have hl : u+s*J ≤ t (f J) := hlo J
    change e*J ≤ t (f J)
    linarith [mul_le_mul_of_nonneg_right hse ((Nat.cast_nonneg J : (0:ℝ) ≤ J))]
  · intro J
    have hh : t (f J) ≤ K*(u+s*J)+A := hup J
    change t (f J) ≤ C*(1+(J : ℝ))
    have hn := (Nat.cast_nonneg J : (0:ℝ) ≤ J)
    dsimp only [C]
    nlinarith [le_abs_self (K*u+A), mul_le_mul_of_nonneg_right (le_abs_self (K*s)) hn,
      mul_nonneg (abs_nonneg (K*u+A)) hn, abs_nonneg (K*s)]

end SuppliedWindow

def oldMargin (B : SuppliedMappedFamily Ω) (ell ν : ℝ) (i : ℕ) : ℝ :=
  ((B.mesh i).minDiameter/ell)/((B.mesh i).maxDiameter/ell)^ν

theorem margin_exact {H μ ell ν : ℝ} (hH : 0 < H) (hell : 0 < ell) :
    ((μ/ell)/(H/ell)^ν)*ell^(1-ν) = μ/H^ν := by
  rw [Real.div_rpow hH.le hell.le, Real.rpow_sub hell, Real.rpow_one]
  field_simp [hell.ne', (Real.rpow_pos_of_pos hell ν).ne',
    (Real.rpow_pos_of_pos hH ν).ne'] <;> ring

def EndpointResult (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d Ω) (ell Λ ν : ℝ) : Prop :=
  ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν, ∃ index : ℕ → ℕ,
    Tendsto index atTop atTop ∧ ∃ R : ∀ J, OneHostReplacement (B.mesh (index J)),
      (∀ J, F.stage J = .mapped (B.domain (index J)) (R J).mesh) ∧
      ∀ J, (R J).host = N.host (index J)

/-- Constants precede the power, multiplier, and choice of useful subsequence.
Each old margin is tested at exactly the requested exponent. -/
theorem M07_power_selection (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (ell : ℝ) (hell : 0 < ell) :
    ∃ C : StructuralConstants d Ω, ∀ (Λ ν r a : ℝ) (idx : ℕ → ℕ),
      0 < Λ → 1 < ν → r < ν → 0 < a → Tendsto idx atTop atTop →
      boundedLogGaps (backgroundTime B ell ∘ idx) →
      (∀ᶠ i in atTop, Λ ≤ oldMargin B ell ν (idx i)*ell^(1-ν)) →
      (∀ᶠ i in atTop, a*ell*((B.mesh (idx i)).maxDiameter/ell)^r ≤ hostSize B N (idx i)) →
      EndpointResult B N k hd C ell Λ ν := by
  obtain ⟨P⟩ := normalizedInsertionBank_exists hd k hk B N
  refine ⟨structuralConstants B N hd P ell,?_⟩
  intro Λ ν r a idx hΛ hν hr ha hi hg hm hh
  have hold : ∀ᶠ i in atTop,
      Λ*((B.mesh (idx i)).maxDiameter)^ν ≤ (B.mesh (idx i)).minDiameter := by
    filter_upwards [hm] with i h
    have hH := (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (B.mesh (idx i))).2
    rw [oldMargin,margin_exact hH hell] at h
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hH ν)).mp h
  obtain ⟨W⟩ := select_power B N hd P hell hΛ hr ha idx hi hg hold hh
  obtain ⟨F,R,hstage,hname⟩ := assemble_selection hd B N P ell Λ ν hell hΛ hν W
  exact ⟨F,W.index,W.cofinal,R,hstage,hname⟩

/-- Both alternatives use the same geometric constants. In the first
alternative equality at a positive bounded margin is allowed. -/
theorem M07_endpoint (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (ell : ℝ) (hell : 0 < ell) (idx : ℕ → ℕ) (hi : Tendsto idx atTop atTop)
    (hg : boundedLogGaps (backgroundTime B ell ∘ idx))
    (q r a : ℝ) (hq : 1 < q) (_hr : 1 ≤ r) (hgap : r < q) (ha : 0 < a)
    (hh : ∀ᶠ i in atTop, a*ell*((B.mesh (idx i)).maxDiameter/ell)^r ≤ hostSize B N (idx i)) :
    ∃ C : StructuralConstants d Ω,
      (∀ b : ℝ, 0 < b → (∀ᶠ i in atTop, b ≤ oldMargin B ell q (idx i)) →
        ∀ Λ : ℝ, 0 < Λ → Λ ≤ b*ell^(1-q) → EndpointResult B N k hd C ell Λ q) ∧
      (Tendsto (oldMargin B ell q ∘ idx) atTop atTop →
        ∀ Λ : ℝ, 0 < Λ → EndpointResult B N k hd C ell Λ q) := by
  obtain ⟨C,hC⟩ := M07_power_selection hd k hk B N ell hell
  have he := Real.rpow_pos_of_pos hell (1-q)
  refine ⟨C,?_,?_⟩
  · intro b _ hb Λ hΛ hsmall
    refine hC Λ q r a idx hΛ hq hgap ha hi hg ?_ hh
    filter_upwards [hb] with i h
    exact hsmall.trans (mul_le_mul_of_nonneg_right h he.le)
  · intro ht Λ hΛ
    refine hC Λ q r a idx hΛ hq hgap ha hi hg ?_ hh
    filter_upwards [ht.eventually (eventually_ge_atTop (Λ/ell^(1-q)))] with i h
    exact (div_le_iff₀ he).mp h

/-- A retained upper bound obstructs the same operation irrespective of
the insertion depth, provided the old maximum is exactly retained. -/
theorem M07_multiplier_obstruction {D : TopologicalSpace.Opens (E d)}
    (M : MappedMesh D) (R : OneHostReplacement M)
    (hmax : R.mesh.maxDiameter = M.maxDiameter) (hH : 0 < M.maxDiameter)
    {q C Λ : ℝ} (hupper : M.minDiameter ≤ C*M.maxDiameter^q)
    (hgrade : Λ*R.mesh.maxDiameter^q ≤ R.mesh.minDiameter) : Λ ≤ C := by
  rw [hmax] at hgrade
  exact le_of_mul_le_mul_right (hgrade.trans (R.minimumUpper.trans hupper))
    (Real.rpow_pos_of_pos hH q)

end RitzPk.Completion.Public
