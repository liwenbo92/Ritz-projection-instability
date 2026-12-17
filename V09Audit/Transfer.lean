import V09Audit.Compact
import V09Audit.Favorable
import RitzPk.Completion.Geometry.IntrinsicPresentation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev Set Metric Filter
open Completion Completion.Public Completion.Geometry
open scoped Topology Classical BigOperators
variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {α : Gauge}

def Controlled (R : FixedRealization Ω) (q : ℕ) (α : Gauge) : Prop :=
  ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
    ∀ t : ℝ, 0 ≤ t → fullVolumeModulus R q t ≤ A*α.ω (D*t)

theorem controlled (R : FixedRealization Ω)
    (h : ∀ i, ∀ x, Jet q α (R.mesh.T i).forward x) : Controlled R q α := by
  have hb (i : Fin R.mesh.n) := ModGerm.on_compact (Host.chart_ref_compact (R.mesh.T i))
    (f := iteratedFDeriv ℝ q (R.mesh.T i).forward)
    (by
      have he : ContDiff ℝ q (R.mesh.T i).forward := contDiff_iff_contDiffAt.mpr
        (fun x => (h i x).1)
      exact he.continuous_iteratedFDeriv'.continuousOn)
    (fun x _ => (h i x).2)
  choose C D hC hD hh using hb
  let a := ∑ i, C i
  let b := 1 + ∑ i, D i
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => hC i)
  have hl : 1 ≤ b := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hD i))
  have hpos := zero_lt_one.trans_le hl
  refine ⟨1+a,b,by positivity,hpos,?_⟩
  intro t ht
  have ht' : t ≤ b*t := le_mul_of_one_le_left ht hl
  have ht'' := ht'.trans (α.lower _ (ht.trans ht'))
  unfold fullVolumeModulus
  rw [abs_of_nonneg ht,add_mul,one_mul]
  apply add_le_add ht''
  apply Real.sSup_le _ (mul_nonneg ha (ht.trans ht''))
  rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
  have hci : C i ≤ a := Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i)
  have hdi : D i ≤ b := (Finset.single_le_sum (f := D) (fun j _ => hD j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  exact ((hh i x hx y hy).trans (inc α (hC i) (hD i) dist_nonneg hci hdi)).trans
    (mul_le_mul_of_nonneg_left (α.mono (mul_nonneg hpos.le dist_nonneg)
      (ht.trans ht') (mul_le_mul_of_nonneg_left hxy hpos.le)) ha)

theorem Controlled.windows {R : FixedRealization Ω}
    (h : Controlled R q α) (good : FavorablePowerWindows α.ω) :
    FavorablePowerWindows (fullVolumeModulus R q) := by
  obtain ⟨A,D,hA,hD,h⟩ := h
  intro ε hε
  obtain ⟨a,ha,N,hN⟩ := FavorableSelection.scaled_windows α.mono good hA hD ε hε
  refine ⟨a,ha,N,?_⟩
  intro m hm
  obtain ⟨r,hr,hu,hf⟩ := hN m hm
  exact ⟨r,hr,hu,(h _ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).le).trans hf⟩

end RitzPk.V09Audit
end
