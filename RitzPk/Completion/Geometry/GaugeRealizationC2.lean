import RitzPk.Completion.Geometry.GaugeRealization
import RitzPk.Completion.Geometry.CellwiseLiftC2

/-!
# The gauge realization with a protected ball and volume witnesses

The original r41b output forgets the order-two volume extension and the
identity region of the correction. Extract both facts at construction
time. The older gauge presentation remains available unchanged.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)

theorem protected_ball (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty) :
    ∃ (p : E d) (r : ℝ), 0 < r ∧ ball p r ⊆ (B.proxy : Set (E d)) ∧
      ∀ x ∈ ball p r, A.c*B.T/4 < |B.g x| := by
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty hd Ω hΩ hne
  have he := (A.edge z).mp hz
  have hz' : |A.f z| ≤ A.r := by rw [he,abs_zero]; exact A.r_pos.le
  have hs : |-B.T| ≤ 2*B.T := by
    rw [abs_neg,abs_of_pos B.time_pos]
    linarith only [B.time_pos]
  have ht : |(0:ℝ)| ≤ 2*B.T := by rw [abs_zero]; linarith only [B.time_pos]
  have hrise := B.rise_f hz' hs ht (neg_nonpos.mpr B.time_pos.le)
  rw [A.ray_zero,he,sub_neg_eq_add,zero_add] at hrise
  let p := A.ray z (-B.T)
  let V := {x | B.g x < -(A.c*B.T/4)}
  have hp : p ∈ V := by
    change B.g (A.ray z (-B.T)) < -(A.c*B.T/4)
    linarith only [hrise,(B.offset (A.ray z (-B.T))).2,mul_pos A.c_pos B.time_pos]
  have ho : IsOpen V := isOpen_lt B.smooth.continuous continuous_const
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  refine ⟨p,r,hr,?_,?_⟩
  · intro x hx
    rw [B.mem_proxy]
    have hg : B.g x < -(A.c*B.T/4) := hball hx
    linarith only [hg,mul_pos A.c_pos B.time_pos]
  · intro x hx
    have hg : B.g x < -(A.c*B.T/4) := hball hx
    have hneg : A.c*B.T/4 < -B.g x := by linarith only [hg]
    exact hneg.trans_le (neg_le_abs (B.g x))

theorem proxy_realization_C2 (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty) :
    ∃ R : BoundaryRegularRealization B.proxy 2, CellwiseLift.Volume2 R ∧ CellwiseLift.ProtectedBall R := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨δ,hδ,hsolve⟩ := B.correction_times hΩ
  obtain ⟨χ,ε,hχ,hε,hcut⟩ := B.lift_cutoff δ hδ
  obtain ⟨p,hc,M,ha,herr,hl,_,_,hreg⟩ := B.exists_affine_reference hΩ ε hε
  let D := negativeOpen p hc
  let u := fun x => χ (B.g x) * (p x - B.g x)
  obtain ⟨hu,hdist,hvan,hsign⟩ := hcut p (fun x => (herr x).2) hl
  obtain ⟨τ,hτ,ht,hfix,he,hlift⟩ := hsolve u hu hdist hvan
  obtain ⟨F,hF,hK,hJ⟩ := Collar.exists_halfLipschitz_ambientHomeomorph hlift
  have happly (x : E d) : F x = A.ray x (τ x) := hF x
  have hmem (x : E d) : F x ∈ (B.proxy : Set (E d)) ↔ x ∈ (D : Set (E d)) := by
    rw [B.mem_proxy,happly,he]
    exact hsign x
  have him : F '' (D : Set (E d)) = (B.proxy : Set (E d)) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (hmem x).mpr hx
    · intro y hy
      refine ⟨F.symm y,(hmem _).mp ?_,F.apply_symm_apply y⟩
      rwa [F.apply_symm_apply]
  have hn : (D : Set (E d)).Nonempty := by
    obtain ⟨z,hz⟩ := B.proxy_nonempty hd hΩ hne
    rw [← him] at hz
    obtain ⟨x,hx,_⟩ := hz
    exact ⟨x,hx⟩
  have hr : ∃ R : BoundaryRegularRealization B.proxy 2, CellwiseLift.RealizedBy R M F := by
    refine CellwiseLift.boundary_realization_C2 M hn hreg.symm F him hK hJ ?_
    intro s
    obtain ⟨a,haff⟩ := ha s
    have h₂ : ContDiff ℝ 2 (a : E d → ℝ) := by
      have eq : (a : E d → ℝ) = fun x => a.linear.toContinuousLinearMap x + a 0 := a.decomp
      rw [eq]
      exact a.linear.toContinuousLinearMap.contDiff.add contDiff_const
    obtain ⟨X,U,hU,hs,hX,hE⟩ := B.lift_extension_on
      (simplicialTopCellHull_isCompact M.complex s) hχ h₂ haff.symm hτ.continuousOn
      (fun y _ => ht y) (fun y _ => hfix y) (fun y _ => he y)
    exact ⟨X,U,hU,hs,hX,fun x hx => (hE hx).trans (happly x).symm⟩
  obtain ⟨R,hR⟩ := hr
  obtain ⟨z,r,hr,hball,hoff⟩ := B.protected_ball hd hΩ hne
  refine ⟨R,hR.volume2,z,r,hr,hball,?_⟩
  intro i x hx hy
  have hid : F ((R.mesh.T i).forward x) = (R.mesh.T i).forward x := by
    rw [happly,hfix _ (hoff _ hy),A.ray_zero]
  exact F.injective (hid.trans (hR.forward i hx))

end RitzPk.Completion.Geometry.P18.GaugeLevel
