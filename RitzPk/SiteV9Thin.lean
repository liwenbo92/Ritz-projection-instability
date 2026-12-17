import RitzPk.SiteV9Clock
noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion RitzPk.Completion.Public RitzPk.Completion.Geometry
open PersistentReference PersistentFixed PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.Twin RegularPhysical Inputs Set Metric Filter MeasureTheory
open scoped Classical Distributions Topology NNReal ENNReal
variable {n k m : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : ClosedFaces Ω m} {I : Grid.InitialReservoir P.realization}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

variable {C : StructuralConstants (n+1) Ω} {G : RegularGeometryConstants} {a b Λ' ν' : ℝ}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
theorem grade (X : LocalReconstruction P.realization m F G a b)
    (hΛ : 0 < Λ') (hl : Λ' ≤ Λ) (hν : 1 < ν) (hn : ν ≤ ν') :
    ∀ᶠ m : ℕ in atTop, ThinGrade F Λ' ν' m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (F.maximumTendsToZero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro J hJ
  have hi : 1 ≤ 2*J+m := by omega
  have hx : 0 < (F.stage (2*J+m)).maximum := by
    have hh := F.minimumPos (2*J+m) hi
    rw [X.stage] at hh ⊢
    exact hh.trans_le (X.mesh _).minDiameter_le_maxDiameter
  have hy : (F.stage (2*J+m)).maximum < 1 := hN (2*J+m) (by omega)
  have hp : (F.stage (2*J+m)).maximum ^ ν' ≤ (F.stage (2*J+m)).maximum ^ ν :=
    Real.rpow_le_rpow_of_exponent_ge' hx.le hy.le (zero_lt_one.trans hν).le hn
  exact (mul_le_mul_of_nonneg_left hp hΛ.le).trans
    ((mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hx.le _)).trans (F.grading _ hi))

def restrictions {M N : MappedMesh Ω} {f : E (n+1) → E (n+1)}
    (T : TransportedMeshRefinement M N f) : ChartRestrictions M N f :=
  ⟨T.parent,T.reference,T.referenceInto,T.forwardIdentity⟩

theorem skip (X : LocalReconstruction P.realization m F G a b) (hb : 0 < b)
    {K : AffineRealizationReservoir P.realization} (hK : X.Preserves K)
    {p : ℕ} (hg : ThinGrade F Λ' ν' p) :
    ∃ Y : LocalReconstruction P.realization m (thinFamily F hg) G a b, Y.Preserves K := by
  obtain ⟨_,hL,h⟩ := LocalReconstruction.layers hd P.realization C hb
  obtain ⟨V,hV⟩ := h X
  let T := X.complete hL V hV
  let f := fun j : ℕ => 2*j+p
  let Y : LocalReconstruction P.realization m (thinFamily F hg) G a b := {
    mesh := X.mesh ∘ f
    stage := fun j => X.stage (f j)
    compatible := fun j => X.compatible (f j)
    normalized := ⟨fun j => X.normalized.forwardRegular (f j),
      fun j => X.normalized.inverseRegular (f j),fun j => X.normalized.metric (f j),
      fun j => X.normalized.jacobian (f j),fun r hr hm j => X.normalized.forwardBound r hr hm (f j),
      fun r hr hm j => X.normalized.inverseBound r hr hm (f j)⟩
    vertex := fun j => X.vertex (f j)
    size := fun j hj => X.size (f j) (by unfold f; omega)
    changeMap := X.changeMap ∘ f
    start := restrictions (Classical.choice (T.initialSubdivision (f 0)))
    step := fun j => restrictions (Classical.choice (T.subdivision (f j) (f (j+1)) (by unfold f; omega)))
    positive := X.positive
    transportBound := X.transportBound
    value := fun j => X.value (f j)
    lip := fun j => X.lip (f j) }
  exact ⟨Y,hK.support,fun j => hK.fixed (f j)⟩
end RitzPk.PreparedV09
