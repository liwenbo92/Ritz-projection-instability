import RitzPk.Completion.Geometry.PersistentFrozenHistory
import RitzPk.Completion.Core.AffineSelection

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.ScaleSelection Set Filter
open scoped Topology

def tailClock (row N : ℕ) : RowClock := RowClock.sibling row N 2 (by norm_num)

@[simp] theorem tailClock_level (row N J : ℕ) :
    (tailClock row N).level J=2^(row+1)*(2*(2*J+N)+1) := rfl

@[simp] theorem tailClock_depth (row N J : ℕ) :
    (tailClock row N).depth J=2*J+N+1 := rfl

/-- Pure numerical row selection, independent of any later source
coefficient or desired mesh family conclusion. -/
def RowSlopeAdmissible (rho ν : ℝ) (row : ℕ) : Prop :=
  scaleSlope rho ν+1≤2*(2:ℝ)^(row+1)

private theorem index_le_two_power (n : ℕ) : n≤2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpos : 1≤2^n := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]
    omega

theorem rowSlopeThreshold_exists (rho ν : ℝ) :
    ∃ M : ℕ,∀ row : ℕ,M≤row → RowSlopeAdmissible rho ν row := by
  obtain ⟨M,hM⟩ := exists_nat_gt (scaleSlope rho ν+1)
  refine ⟨M,?_⟩
  intro row hrow
  have hi : row≤2^(row+1) :=
    (Nat.le_succ row).trans (index_le_two_power (row+1))
  have hpow : (0:ℝ)≤(2:ℝ)^(row+1) := by positivity
  have hm : (M:ℝ)≤(row:ℝ) := by exact_mod_cast hrow
  have hh : (row:ℝ)≤(2:ℝ)^(row+1) := by exact_mod_cast hi
  unfold RowSlopeAdmissible
  linarith

/-- Once the retained row has sufficient slope, every sufficiently
large tail offset dominates the original verified grading threshold. -/
theorem tail_grading_threshold {a b rho Λ ν : ℝ}
    (hrho : 0<rho) (hrho1 : rho<1) (hν : 1<ν)
    (mStar row : ℕ) (hrow : RowSlopeAdmissible rho ν row) :
    ∃ N₀ : ℕ,∀ N : ℕ,N₀≤N → ∀ J : ℕ,
      selectedScale a b rho Λ ν mStar ((tailClock row N).depth J)≤
        (tailClock row N).level J := by
  let P : ℝ := (2:ℝ)^(row+1)
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (scaleIntercept a b Λ ν mStar+P)
  refine ⟨N₀,?_⟩
  intro N hN J
  have hNreal : (N₀:ℝ)≤(N:ℝ) := by exact_mod_cast hN
  have hn : (N:ℝ)≤((tailClock row N).depth J:ℝ) := by
    simp only [tailClock_depth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    nlinarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)]
  have hdepth : (0:ℝ)≤((tailClock row N).depth J:ℝ) := Nat.cast_nonneg _
  have hs : scaleSlope rho ν+1≤2*P := hrow
  have hm : ((tailClock row N).level J:ℝ)=
      2*P*((tailClock row N).depth J:ℝ)-P := by
    simp only [tailClock_level,tailClock_depth,P,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  have hlinear := selectedScale_le_linear (a:=a) (b:=b) (Λ:=Λ)
    hrho hrho1 hν mStar ((tailClock row N).depth J)
  have hreal : (selectedScale a b rho Λ ν mStar
      ((tailClock row N).depth J):ℝ)≤((tailClock row N).level J:ℝ) := by
    rw [hm]
    nlinarith [mul_le_mul_of_nonneg_right hs hdepth]
  exact_mod_cast hreal

/-- Mesh grading and logarithmic control for the literal two-stride
row. This scalar consumer requires only diameter bounds, with the
source depth and absolute level left visible. -/
theorem tail_mesh_finish {a b rho Λ ν : ℝ}
    (ha : 0<a) (ha1 : a≤1) (hb : 0<b)
    (hrho : 0<rho) (hrho1 : rho<1) (hΛ : 0<Λ) (hν : 1<ν)
    (ell : ℝ) (hell : 0<ell) (mStar row N : ℕ)
    (hStar : b*dyadic mStar≤1/2)
    (hthreshold : ∀J,selectedScale a b rho Λ ν mStar
      ((tailClock row N).depth J)≤(tailClock row N).level J)
    (μ H : ℕ→ℝ)
    (hmesh : ∀J,μ J≤H J ∧
      a*dyadic ((tailClock row N).level J)*rho^((tailClock row N).depth J)≤μ J ∧
      H J≤b*dyadic ((tailClock row N).level J)) :
    ∃ L : ℝ,0<L ∧ ∀J,
      0<μ J ∧ Λ*(H J)^ν≤μ J ∧ logScale ell (μ J)≤L*(1+(J:ℝ)) := by
  let m₀ : ℕ := 2^(row+1)*(2*N+1)
  let M : ℕ := 4*2^(row+1)
  let n₀ : ℕ := N+1
  let A : ℝ := 2+Real.log (1/a)+(m₀:ℝ)*Real.log 2+(n₀:ℝ)*Real.log (1/rho)
  let B : ℝ := (M:ℝ)*Real.log 2+2*Real.log (1/rho)
  let L : ℝ := A+B
  have hloga : 0≤Real.log (1/a) :=
    Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using ha1))
  have hlogrho : 0≤Real.log (1/rho) :=
    Real.log_nonneg ((le_div_iff₀ hrho).mpr (by simpa using hrho1.le))
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : 0<A := by
    dsimp [A]
    linarith [mul_nonneg (Nat.cast_nonneg m₀) hlog2,
      mul_nonneg (Nat.cast_nonneg n₀) hlogrho]
  have hB : 0≤B := by
    dsimp [B]
    positivity
  have hL : 0<L := add_pos_of_pos_of_nonneg hA hB
  refine ⟨L+|Real.log ell|,add_pos_of_pos_of_nonneg hL (abs_nonneg _),?_⟩
  intro J
  obtain ⟨ho,hl,hu⟩ := hmesh J
  have hμ : 0<μ J :=
    (mul_pos (mul_pos ha (dyadic_pos _)) (pow_pos hrho _)).trans_le hl
  have hlev : mStar≤(tailClock row N).level J :=
    (selectedScale_ge_start a b rho Λ ν mStar ((tailClock row N).depth J)).trans
      (hthreshold J)
  have hh : H J≤1/2 :=
    hu.trans ((mul_le_mul_of_nonneg_left (dyadic_le_of_le hlev) hb.le).trans hStar)
  have he : (selectedScale a b rho Λ ν mStar ((tailClock row N).depth J):ℝ)*(ν-1)≤
      ((tailClock row N).level J:ℝ)*(ν-1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hthreshold J) (by linarith)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he
  have hg := (selectedScale_ratio_envelope ha hb hrho hΛ hν mStar
      ((tailClock row N).depth J)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
      (div_nonneg ha.le (Real.rpow_nonneg hb.le _))) (pow_nonneg hrho.le _))
  have hg' := hg.trans (diameter_ratio_envelope ν _ ((tailClock row N).depth J)
    ha hb hrho hν ho hl hu)
  have hl0 := log_diameter_bound ((tailClock row N).level J)
    ((tailClock row N).depth J) ha hrho (ho.trans (hh.trans (by norm_num))) hl
  have hm : ((tailClock row N).level J:ℝ)=(m₀:ℝ)+(M:ℝ)*(J:ℝ) := by
    simp only [tailClock_level,m₀,M,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  have hn : ((tailClock row N).depth J:ℝ)=(n₀:ℝ)+2*(J:ℝ) := by
    simp only [tailClock_depth,n₀,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  have hlog : 1+|Real.log (μ J)|≤L*(1+(J:ℝ)) := by
    rw [hm,hn] at hl0
    have hAJ : 0≤A*(J:ℝ) := mul_nonneg hA.le (Nat.cast_nonneg J)
    dsimp only [L,A,B] at *
    nlinarith
  exact ⟨hμ,(le_div_iff₀ (Real.rpow_pos_of_pos (hμ.trans_le ho) ν)).mp hg',
    logScale_change_unit (μ J) ell L J hμ hell hlog⟩

end RitzPk.Completion.Geometry.PersistentFrozen
