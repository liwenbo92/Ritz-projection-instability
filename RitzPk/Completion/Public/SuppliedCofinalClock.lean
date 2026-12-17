import RitzPk.Completion.Public.SuppliedMeshesInterface
import RitzPk.Completion.Core.SuppliedScaleClock
import RitzPk.Completion.Geometry.FixedChartBounds

/-!
# One cofinal subpower selection, before all later grading pairs

At label j choose exponent 1+1/(j+1), then a sufficiently late original
index satisfying that exact original CofinalSubpower test. The actual
inserted depth is floor(t/log(2+t)), where t=log(ell/H). Its lower bound
by j is only used to weaken the displayed certificate and energy bound;
all mesh-relative growth estimates retain the full actual depth.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedCofinal
open RitzMain.Analysis.Sobolev (E)
open Filter Set AvailableScales
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def excess (j : ℕ) : ℝ := 1/(j+1 : ℝ)

theorem excess_pos (j : ℕ) : 0<excess j := by unfold excess; positivity

theorem excess_le_one (j : ℕ) : excess j≤1 := by
  unfold excess
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg j))

theorem excess_tendsto : Tendsto excess atTop (𝓝 0) := by
  simpa only [excess] using! tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

structure Clock (B : SuppliedMappedFamily Ω) (ell β : ℝ) (onset : ℕ) where
  index : ℕ→ℕ
  ready : ∀j,onset≤ index j
  aboveLabel : ∀j,j≤ index j
  cofinal : Tendsto index atTop atTop
  lowerTime : ∀j,1≤SuppliedScale.time ell (B.mesh (index j)).maxDiameter
  subpower : ∀j,((B.mesh (index j)).maxDiameter/ell)^(1+excess j)≤
    (B.mesh (index j)).minDiameter/ell
  depthAboveLabel : ∀j,j≤SuppliedScale.depth
    (SuppliedScale.time ell (B.mesh (index j)).maxDiameter)
  depthBelowTime : ∀j,(SuppliedScale.depth
    (SuppliedScale.time ell (B.mesh (index j)).maxDiameter) : ℝ)≤
      SuppliedScale.time ell (B.mesh (index j)).maxDiameter
  energyGate : ∀j,(max (log₂ β) 0+2)*
    (SuppliedScale.depth (SuppliedScale.time ell (B.mesh (index j)).maxDiameter) : ℝ)≤
      log₂ (ell/(B.mesh (index j)).maxDiameter)

namespace Clock
variable {B : SuppliedMappedFamily Ω} {ell β : ℝ} {onset : ℕ}

def time (W : Clock B ell β onset) (j : ℕ) : ℝ :=
  SuppliedScale.time ell (B.mesh (W.index j)).maxDiameter

def depth (W : Clock B ell β onset) (j : ℕ) : ℕ := SuppliedScale.depth (W.time j)

theorem time_tendsto (W : Clock B ell β onset) (hd : 2≤d) (hell : 0<ell) :
    Tendsto W.time atTop atTop :=
  (SuppliedScale.time_tendsto hell
    (fun i => (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh i)).2)
    B.fine).comp W.cofinal

theorem depth_tendsto (W : Clock B ell β onset) : Tendsto W.depth atTop atTop :=
  tendsto_atTop_mono W.depthAboveLabel tendsto_id

theorem subpower_log (W : Clock B ell β onset) (hd : 2≤d) (hell : 0<ell) (j : ℕ) :
    Real.log (ell/(B.mesh (W.index j)).minDiameter)≤(1+excess j)*W.time j := by
  have hp := Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (W.index j))
  have h := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hp.2 hell) (1+excess j))
    (W.subpower j)
  rw [Real.rpow_def_of_pos (div_pos hp.2 hell),Real.log_exp,
    Real.log_div hp.2.ne' hell.ne',Real.log_div hp.1.ne' hell.ne'] at h
  change Real.log (ell/(B.mesh (W.index j)).minDiameter)≤
    (1+excess j)*Real.log (ell/(B.mesh (W.index j)).maxDiameter)
  rw [Real.log_div hell.ne' hp.1.ne',Real.log_div hell.ne' hp.2.ne']
  nlinarith

end Clock

theorem exists_clock (hd : 2≤d) (B : SuppliedMappedFamily Ω)
    (ell β : ℝ) (hell : 0<ell) (hsub : CofinalSubpower B ell) (onset : ℕ) :
    Nonempty (Clock B ell β onset) := by
  classical
  let t : ℕ→ℝ := fun i => SuppliedScale.time ell (B.mesh i).maxDiameter
  have ht : Tendsto t atTop atTop := SuppliedScale.time_tendsto hell
    (fun i => (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh i)).2) B.fine
  have hn := SuppliedScale.depth_tendsto ht
  let E : ℝ := max (log₂ β) 0+2
  have hE : 0<E := by dsimp only [E]; linarith [le_max_right (log₂ β) 0]
  have hselected : ∀j:ℕ,∃i:ℕ,onset≤ i ∧ j≤ i ∧ 1≤t i ∧
      ((B.mesh i).maxDiameter/ell)^(1+excess j)≤(B.mesh i).minDiameter/ell ∧
      j≤SuppliedScale.depth (t i) ∧ (SuppliedScale.depth (t i):ℝ)≤t i ∧
      E*(SuppliedScale.depth (t i):ℝ)≤log₂ (ell/(B.mesh i).maxDiameter) := by
    intro j
    obtain ⟨M,hM⟩ := eventually_atTop.mp
      ((ht.eventually (eventually_ge_atTop (max 1 (max (Real.exp 1) (Real.exp (E*Real.log 2)))))).and
        (hn.eventually (eventually_ge_atTop j)))
    obtain ⟨i,hi,hpow⟩ := hsub (1+excess j) (by linarith [excess_pos j])
      (max onset (max j M))
    have hon : onset≤ i := (le_max_left _ _).trans hi
    have hji : j≤ i := (le_max_left j M).trans ((le_max_right _ _).trans hi)
    have hMi : M≤ i := (le_max_right j M).trans ((le_max_right _ _).trans hi)
    obtain ⟨hti,hni⟩ := hM i hMi
    have ht1 : 1≤t i := (le_max_left _ _).trans hti
    have hte : Real.exp 1≤t i := (le_max_left _ _).trans ((le_max_right _ _).trans hti)
    have htE : Real.exp (E*Real.log 2)≤t i :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hti)
    have hlog1 : 1≤Real.log (2+t i) := by
      have hh := Real.log_le_log (Real.exp_pos 1) (hte.trans (by linarith : t i≤2+t i))
      simpa only [Real.log_exp] using hh
    have hlogE : E*Real.log 2≤Real.log (2+t i) := by
      have hh := Real.log_le_log (Real.exp_pos (E*Real.log 2))
        (htE.trans (by linarith : t i≤2+t i))
      simpa only [Real.log_exp] using hh
    have htpos : 0<t i := zero_lt_one.trans_le ht1
    have hlogpos : 0<Real.log (2+t i) := zero_lt_one.trans_le hlog1
    have hdepth := SuppliedScale.depth_le htpos.le
    have hdepthTime : (SuppliedScale.depth (t i):ℝ)≤t i := by
      exact hdepth.trans ((div_le_self htpos.le hlog1))
    have hgate : E*(SuppliedScale.depth (t i):ℝ)≤t i/Real.log 2 := by
      have hbase : E*(t i/Real.log (2+t i))≤t i/Real.log 2 := by
        apply (le_div_iff₀ log_two_pos).mpr
        have hratio : E*Real.log 2/Real.log (2+t i)≤1 :=
          (div_le_one hlogpos).mpr hlogE
        have hmul := mul_le_mul_of_nonneg_right hratio htpos.le
        convert hmul using 1 <;> ring
      exact (mul_le_mul_of_nonneg_left hdepth hE.le).trans hbase
    exact ⟨i,hon,hji,ht1,hpow,hni,hdepthTime,hgate⟩
  choose index hready hlabel htime hsubpower hdepth hdepthTime hgate using hselected
  exact ⟨{
    index := index
    ready := hready
    aboveLabel := hlabel
    cofinal := tendsto_atTop_mono hlabel tendsto_id
    lowerTime := htime
    subpower := hsubpower
    depthAboveLabel := hdepth
    depthBelowTime := hdepthTime
    energyGate := hgate }⟩

/-- The excess loss combines the old-minimum shortage and the actual
host insertion loss. It is sublinear on the ONE selected sequence. -/
def loss {B : SuppliedMappedFamily Ω} {ell β : ℝ} {onset : ℕ}
    (W : Clock B ell β onset) (α ρ : ℝ) (j : ℕ) : ℝ :=
  -Real.log α+excess j*W.time j-(W.depth j:ℝ)*Real.log ρ

theorem loss_sublinear {B : SuppliedMappedFamily Ω} {ell β : ℝ} {onset : ℕ}
    (W : Clock B ell β onset) (hd : 2≤d) (hell : 0<ell) (α ρ : ℝ) :
    Tendsto (fun j => loss W α ρ j/W.time j) atTop (𝓝 0) := by
  have ht := W.time_tendsto hd hell
  have hc : Tendsto (fun j => -Real.log α/W.time j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using!
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ht).const_mul (-Real.log α)
  have hn := (SuppliedScale.depth_sublinear ht).mul_const (Real.log ρ)
  have hlim := (hc.add excess_tendsto).sub hn
  have heq : (fun j => loss W α ρ j/W.time j)=
      (fun j => -Real.log α/W.time j+excess j-
        ((W.depth j:ℝ)/W.time j)*Real.log ρ) := by
    funext j
    have hp : 0<W.time j := zero_lt_one.trans_le (W.lowerTime j)
    unfold loss
    field_simp [hp.ne']
  rw [heq]
  simpa only [zero_add,zero_mul,sub_zero] using! hlim

end RitzPk.Completion.Public.SuppliedCofinal
