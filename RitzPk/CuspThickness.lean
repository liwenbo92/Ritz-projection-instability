import RitzPk.CuspDomains
import RitzPk.Completion.Geometry.P18ChartCones

/-!
# A volume obstruction for thin horns

At the origin the horn occupies at most a constant times r^(d+p-1).
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Cusp
open RitzMain.Analysis.Sobolev Set Metric MeasureTheory Completion Completion.Public
open scoped Topology

variable {n d : ℕ}

/-- The local form at the origin, allowing arbitrary subsets as well as
open domains and their complements. -/
def TipBalls (U : Set (E d)) : Prop :=
  ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
    ∃ z : E d, ball z (c*r) ⊆ U ∩ ball 0 r

private theorem strip_volume {U : Set (E (n+2))} {r p : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ U ∩ ball 0 r, |z Y| ≤ r^p) :
    volume.real (U ∩ ball 0 r) ≤ (2*r)^(n+2) * r^(p-1) := by
  let side := fun j : Fin (n+2) => if j = Y then r^(p-1) else (1:ℝ)
  let b := fun j => r * side j
  have hside : ∀ j, 0 ≤ side j := by
    intro j
    dsimp [side]
    split <;> positivity
  have hb : -b ≤ b := by
    intro j
    exact neg_le_self (mul_nonneg hr.le (hside j))
  have hsubset : U ∩ ball 0 r ⊆ WithLp.ofLp ⁻¹' Icc (-b) b := by
    intro z hz
    have ht (j : Fin (n+2)) : |z j| ≤ b j := by
      dsimp [b,side]
      split
      next hY =>
        subst j
        rw [mul_comm,← Real.rpow_add_one hr.ne',sub_add_cancel]
        exact h z hz
      next => simpa only [mul_one] using (coord_lt hz.2 j).le
    exact ⟨fun j => (abs_le.mp (ht j)).1,fun j => (abs_le.mp (ht j)).2⟩
  have hmp := PiLp.volume_preserving_ofLp (Fin (n+2))
  have hm := measurableSet_Icc (a := -b) (b := b)
  apply (measureReal_mono hsubset (by rw [hmp.measure_preimage hm.nullMeasurableSet]; exact isCompact_Icc.measure_ne_top)).trans
  rw [hmp.measureReal_preimage hm.nullMeasurableSet,measureReal_def,Real.volume_Icc_pi_toReal hb]
  have he (j) : b j - (-b) j = (2*r) * side j := by
    change r * side j - -(r * side j) = _
    ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hprod : ∏ j, side j = r^(p-1) := by
    simpa only [Finset.mem_univ,if_true] using
      Finset.prod_ite_eq' Finset.univ (Y : Fin (n+2)) (fun _ => r^(p-1))
  rw [hprod]

private theorem no_tipBalls_of_volume {U : Set (E (n+2))} {p : ℝ} (hp : 1 < p)
    (h : ∀ r : ℝ, 0 < r → r < 1 →
      volume.real (U ∩ ball 0 r) ≤ (2*r)^(n+2) * r^(p-1)) : ¬ TipBalls U := by
  rintro ⟨c,r₀,hc,hr₀,hball⟩
  let V := volume.real (ball (0 : E (n+2)) 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have he : ∀ᶠ r : ℝ in 𝓝 0, 2^(n+2) * r^(p-1) < c^(n+2) * V := by
    apply ContinuousAt.eventually_lt
      (continuousAt_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hp.le)).continuousAt)
      continuousAt_const
    change 2^(n+2) * (0:ℝ)^(p-1) < c^(n+2) * V
    simp only [Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero]
    positivity
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hr₀ (lt_min zero_lt_one hε))
  obtain ⟨h₁,h₂,h₃⟩ := (show r < r₀ ∧ r < 1 ∧ r < ε from by simpa only [lt_min_iff] using hr')
  obtain ⟨z,hz⟩ := hball r hr h₁
  have hvol : volume.real (ball z (c*r)) = (c*r)^(n+2) * V := by
    rw [measureReal_def,Measure.addHaar_ball volume z (mul_pos hc hr).le,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [E,V,measureReal_def]
  have hsmall := hε' (y := r) (by simpa [dist_zero_right,Real.norm_eq_abs,abs_of_pos hr])
  have hcontr : (c*r)^(n+2) * V < (c*r)^(n+2) * V := by
    calc
      _ = volume.real (ball z (c*r)) := hvol.symm
      _ ≤ volume.real (U ∩ ball 0 r) := measureReal_mono hz
        (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
      _ ≤ (2*r)^(n+2) * r^(p-1) := h r hr h₂
      _ = 2^(n+2) * r^(p-1) * r^(n+2) := by rw [mul_pow]; ring
      _ < (c^(n+2) * V) * r^(n+2) := mul_lt_mul_of_pos_right hsmall (by positivity)
      _ = _ := by rw [mul_pow]; ring
  exact lt_irrefl _ hcontr

theorem inward_volume (n : ℕ) {p : ℝ} (hp : 1 < p) {r : ℝ} (hr : 0 < r) :
    volume.real ((inward n p hp : Set (E (n+2))) ∩ ball 0 r) ≤ (2*r)^(n+2) * r^(p-1) := by
  apply strip_volume hr
  intro z hz
  obtain ⟨_,hx,hy⟩ := mem_inward.mp hz.1
  exact hy.le.trans (Real.rpow_le_rpow hx.le
    ((le_abs_self _).trans (coord_lt hz.2 X).le) (zero_le_one.trans hp.le))

theorem inward_no_tipBalls (n : ℕ) {p : ℝ} (hp : 1 < p) :
    ¬ TipBalls (inward n p hp : Set (E (n+2))) :=
  no_tipBalls_of_volume hp fun _ hr _ => inward_volume n hp hr

end RitzPk.Cusp
