import RitzPk.FitV8Modulus
noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Completion Completion.Public Set Metric Filter
open scoped Topology Classical

variable {N d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}
  {P : BoundaryPresentation Ω q}

namespace Refinement
variable (R : Refinement B P)
include R

theorem compare_modulus :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℝ, 0 ≤ t →
      commonBoundaryModulus P t ≤ (1+L^q)*B.modulus (L*t) := by
  let l (i : Fin P.count) := ‖(R.part i).label.linear.toContinuousLinearMap‖
  let L := 1 + ∑ i, l i
  have hn (i) : 0 ≤ l i := norm_nonneg _
  have hl : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hn i)
  have hl' (i) : l i ≤ L := (Finset.single_le_sum (fun i _ => hn i)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨L,hl,?_⟩
  intro t ht
  have hp := B.le_modulus (L*t)
  have hω : 0 ≤ B.modulus (L*t) := (abs_nonneg _).trans hp
  rw [add_mul,one_mul,mul_comm (L^q)]
  unfold commonBoundaryModulus
  apply add_le_add
  · rw [abs_of_nonneg ht]
    exact (le_mul_of_one_le_left ht hl).trans ((le_abs_self _).trans hp)
  apply Real.sSup_le
  · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
    let p := R.part i
    let A := p.label
    let T := B.patch p.σ p.mem
    let D z := iteratedFDeriv ℝ q T.map (A z)
    let M := A.linear.toContinuousLinearMap
    have he : iteratedFDeriv ℝ q (P.extension i).map x - iteratedFDeriv ℝ q (P.extension i).map y =
        (D x - D y).compContinuousLinearMap (fun _ : Fin q => M) := by
      rw [R.chart i,iterated_affine T.isOpen T.regular A x (T.contains (p.maps hx)),
        iterated_affine T.isOpen T.regular A y (T.contains (p.maps hy))]
      ext u
      rfl
    have hb : dist (A x) (A y) ≤ |L*t| := by
      rw [abs_of_nonneg ht] at hxy
      exact (aff_dist A x y).trans ((mul_le_mul (hl' i) hxy dist_nonneg
        (zero_le_one.trans hl)).trans (le_abs_self _))
    have hc : ‖D x - D y‖ ≤ B.modulus (L*t) :=
      (le_csSup (B.osc_bounded _) (show ‖D x - D y‖ ∈ B.oscSet (L*t) from
        Or.inr ⟨p.σ,p.mem,A x,p.maps hx,A y,p.maps hy,hb,rfl⟩)).trans
        (le_add_of_nonneg_left (abs_nonneg _))
    rw [he]
    refine le_trans ?_ (mul_le_mul hc (pow_le_pow_left₀ (hn i) (hl' i) q)
      (pow_nonneg (hn i) _) hω)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (D x - D y).norm_compContinuousLinearMap_le (fun _ : Fin q => M)
  · exact mul_nonneg hω (pow_nonneg (zero_le_one.trans hl) _)

theorem favorable (h : FavorableLowerDensity B.modulus) :
    FavorableLowerDensity (commonBoundaryModulus P) := by
  obtain ⟨L,hL,hb⟩ := R.compare_modulus
  have hl := zero_lt_one.trans_le hL
  have hw := (favorable_density_iff_windows_of_monotone B.modulus_mono).mp h
  have ht := FavorableSelection.scaled_windows B.modulus_mono hw
    (show 0 < 1+L^q by positivity) hl
  apply (favorable_density_iff_windows P).mpr
  intro ε he
  obtain ⟨A,hA,N,hN⟩ := ht ε he
  refine ⟨A,hA,N,?_⟩
  intro m hm
  obtain ⟨r,hr,hr',hr''⟩ := hN m hm
  exact ⟨r,hr,hr',(hb _ (by positivity)).trans hr''⟩

end Refinement
end RitzPk.Presentation
