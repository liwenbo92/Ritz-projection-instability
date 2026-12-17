import RitzPk.Completion.Geometry.GaugeGrid
import RitzPk.Completion.Geometry.GaugeCutoff
import RitzPk.Completion.Geometry.GaugeLiftTime
import RitzPk.Completion.Geometry.GaugeLiftExtension
import RitzPk.Completion.Geometry.GaugeProxy
import RitzPk.Completion.Geometry.CellwiseLift

/-!
# A finite C² boundary realization for the actual inner level

First choose a globally small graph change, then one reference mesh.
The change of variables identifies the entire open set by a sign test.
It is smooth separately up to each closed reference simplex. No family
of uniformly regular level cuts is required at this point.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)

theorem proxy_realization (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty) :
    Nonempty (BoundaryRegularRealization B.proxy 2) := by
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
  refine CellwiseLift.boundary_realization M hn hreg.symm F him hK hJ (by norm_num) ?_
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

end RitzPk.Completion.Geometry.P18.GaugeLevel
