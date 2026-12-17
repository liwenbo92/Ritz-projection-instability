import RitzPk.TraceLawV9Main
import RitzPk.FitV8Signed

noncomputable section
set_option autoImplicit false
namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Public.SuppliedLocalized
open Completion.Geometry.PersistentCommonInput Set Filter MeasureTheory
open scoped Classical Topology Distributions ENNReal

variable {d k : ℕ} {O : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {S : Data O} {H : HostSelection O (S.family (by omega))}
  {C : StructuralConstants d S.ambient} {G : P27CompletionConstants}
  {A : SuppliedNormalized.InsertionConstants} {Λ ν : ℝ}

set_option maxHeartbeats 3000000 in
private theorem packets (Y : Finished S hd H k C G A Λ ν) (hl : Localized Y)
    (hp : Paired Y) (hc : C.support = H.compact) (hd3 : 3 ≤ d) :
    ∃ D : DisjointPhysicalFamily S.ambient k, D.common = H.compact ∧
      D.c / D.reaction = C.signal ∧ D.γ = C.growth ∧
      (∀ i, D.stage i = Y.family.stage (i+1)) ∧
      ∀ i x, D.source i x = Y.family.source (i+1) x := by
  let B := S.family (by omega)
  let m := linearLevel Y.offset Y.slope
  let body (j : ℕ) := ((B.mesh (m j)).T (H.host (m j))).cell
  have hs : Nonempty (SeparatedHosts O H.compact body) := by
    have h := hl.1
    simp_rw [fun j => (Y.insert j).host_eq] at h
    exact h
  obtain ⟨sep⟩ := hs
  let p := fun j => Classical.choice (hp.2.2 j)
  let src (j : ℕ) := affineExtendTest (B.inside (m j)) (Y.insert j).certificate.input
  have hsrc (j : ℕ) : src j = affineExtendTest (Y.family.inner j) (Y.family.source j) := by
    ext x
    exact congrFun (Y.source j).symm x
  have hsupp (j : ℕ) : tsupport (src j : E d → ℝ) ⊆ body j :=
    (p j).input_support.trans interior_subset
  have hval (j : ℕ) (x : E d) : src j x = (p j).profile x := by
    change (Y.insert j).certificate.input x = _
    rw [(p j).input_eq]
    rfl
  have hi (j : ℕ) : body j ⊆ (B.domain (m j) : Set (E d)) := by
    have hi := Y.family.supportInside j
    rw [Y.stage,hc] at hi
    exact (sep.inside j).trans hi
  refine ⟨{
    locality := O
    localityBounded := S.bounded.subset S.originalInside
    localityInside := S.originalInside
    stage := fun i => .mapped (B.domain (m (i+1))) (Y.insert (i+1)).replacement.mesh
    inner := fun i => B.inside (m (i+1))
    source := fun i => src (i+1)
    dual := fun i => ⟨H01_inclusion (B.inside (m (i+1))) (Y.insert (i+1)).certificate.dual.val,
      ⟨_,(Y.insert (i+1)).certificate.dual.property,rfl⟩⟩
    host := fun i => body (i+1)
    disjoint := fun _ _ h => sep.disjoint (mt Nat.succ.inj h)
    hostCompact := fun i => sep.compact (i+1)
    hostInside := fun i => hi (i+1)
    common := H.compact
    commonCompact := H.compactness
    commonInside := H.insideOriginal.trans S.originalInside
    commonLocal := H.insideOriginal
    hostCommon := fun i => sep.inside (i+1)
    sourceSupport := fun i => hsupp (i+1)
    sourceGradient := ?_
    dualGradient := ?_
    sourceRange := fun i x => (hval (i+1) x).symm ▸ (p (i+1)).profile_range x
    sourcePeak := ?_
    accumulation := sep.limitPoint
    accumulationInside := S.originalInside sep.limitInside
    sourceAtAccumulation := ?_
    locallyFiniteOff := ?_
    c := A.signal
    γ := A.gamma
    reaction := A.reaction
    CE := C.sourceEnergy
    c_pos := A.signal_pos
    γ_gt_one := A.gamma_gt_one
    reaction_pos := A.reaction_pos
    CE_nonneg := C.sourceEnergy_nonneg
    energy := ?_
    signal := ?_
    fullReaction := ?_ },rfl,hp.1.symm,hp.2.1.symm,fun i => (Y.stage (i+1)).symm,
      fun i x => congrFun (Y.source (i+1)).symm x⟩
  · intro i
    let j := i+1
    unfold src
    rw [affineExtendTest_H01,H01_inclusion_gradient]
    filter_upwards [(p j).source_supported.gradientZero] with x hx
    exact fun he => hx fun hu => he (interior_subset hu)
  · intro i
    let j := i+1
    simp only [H01_inclusion_gradient]
    filter_upwards [(p j).dual_supported.gradientZero] with x hx
    exact fun he => hx fun hu => he (interior_subset hu)
  · intro i
    obtain ⟨x,hx⟩ := (p (i+1)).profile_peak
    exact ⟨x,(hval _ _).trans hx⟩
  · intro i
    by_contra hn
    exact sep.avoids (i+1) (hsupp _ (subset_tsupport _ hn))
  · intro x hx
    obtain ⟨U,hu,hx',hf⟩ := sep.locallyFinite x hx
    refine ⟨U,hu,hx',(hf.preimage (f := Nat.succ) Nat.succ_injective.injOn).subset ?_⟩
    rintro i ⟨y,hy,h⟩
    exact ⟨y,hy,hsupp (i+1) (subset_tsupport _ h)⟩
  · intro i
    rw [hsrc,affineExtendTest_H01,H01_inclusion_gradient]
    exact Y.family.energy hd3 _ (by omega)
  · intro i
    unfold src
    simp only [affineExtendTest_H01,H01_dirichlet,H01_inclusion_gradient]
    exact (Y.insert (i+1)).certificate.signal_bound
  · intro i v
    let j := i+1
    have hv : (v : H01 S.ambient) ∈ extendedTrial (B.domain (m j)) S.ambient (B.inside (m j))
        ((Y.insert j).replacement.mesh.pkStage k).V := v.property
    obtain ⟨u,hu,huv⟩ := hv
    change H01_inclusion (B.inside (m j)) u = (v : H01 S.ambient) at huv
    rw [← huv]
    simp only [H01_dirichlet,H01_inclusion_gradient]
    unfold physicalEssentialSup
    rw [inclusion_eLpNorm]
    exact (Y.insert j).certificate.allProbe ⟨u,hu⟩

/-- Coefficient i uses physical stage i+1, with no thinning or re-selection. -/
def SignedOn (Y : Finished S hd H k C G A Λ ν) : Prop :=
  ∀ (a : ℕ → ℝ) (M : ℝ), (∀ i, |a i| ≤ M) →
    ∃ u : H01 O, let v := fun x => ∑' i, a i * Y.family.source (i+1) x
                 HasSum (fun i => a i • H01_test S.ambient
                   (affineExtendTest (Y.family.inner (i+1)) (Y.family.source (i+1))))
                   (H01_inclusion S.originalInside u) ∧
                 H01_value O u =ᵐ[volume] v ∧ tsupport v ⊆ C.support ∧
                 (∀ x, |v x| ≤ M) ∧ (Tendsto a atTop (𝓝 0) → Continuous v) ∧
                 ∀ i, |a i| * C.signal * C.growth^(i+1) ≤
                   (physicalEssentialSup S.ambient ((Y.family.stage (i+1)).ambientOperator
                     S.ambient (Y.family.inner (i+1)) hd (H01_inclusion S.originalInside u))).toReal

private theorem same_operator {B : TopologicalSpace.Opens (E d)} (T U : PhysicalStage d k)
    (i : T.trial.D ≤ B) (j : U.trial.D ≤ B) (e : T = U) (hd : 2 ≤ d) :
    T.ambientOperator B i hd = U.ambientOperator B j hd := by subst U; rfl

set_option maxHeartbeats 1500000 in
theorem signed_on (Y : Finished S hd H k C G A Λ ν) (hl : Localized Y)
    (hp : Paired Y) (hc : C.support = H.compact) (hd3 : 3 ≤ d) : SignedOn Y := by
  obtain ⟨D,hD,hs,hg,hst,hw⟩ := packets Y hl hp hc hd3
  intro a M ha
  obtain ⟨u,hu⟩ := FitV8.restrict_input D hd a ha (S.bounded.subset S.originalInside)
    S.originalInside (hD.subset.trans H.insideOriginal)
  obtain ⟨hv,hct⟩ := FitV8.realize D hd a ha
  rw [← hu,H01_inclusion_value] at hv
  have he : (fun x => ∑' i, a i * Y.family.source (i+1) x) = D.value a := by
    funext x
    simp only [DisjointPhysicalFamily.value,hw]
  refine ⟨u,?_⟩
  dsimp only
  rw [he,hu]
  refine ⟨?_,hv,(D.value_support a).trans (hD.trans hc.symm).subset,?_,hct,?_⟩
  · have ht (i : ℕ) : affineExtendTest (Y.family.inner (i+1)) (Y.family.source (i+1)) =
        D.source i := by ext x; exact (hw i x).symm
    simp_rw [ht]
    exact (FitV8.summable D hd a ha).hasSum
  · intro x
    rw [congrFun he x]
    by_cases hz : ∀ i, D.source i x = 0
    · rw [D.value_at_zero a x hz,abs_zero]
      exact (abs_nonneg _).trans (ha 0)
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    rw [D.value_at_nonzero a x i hi,abs_mul,abs_of_nonneg (D.sourceRange i x).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (D.sourceRange i x).2).trans (ha i)
  · intro i
    have h := FitV8.signed_growth D hd a ha i
    unfold familyOutput at h
    rw [same_operator _ _ (D.inner i) (Y.family.inner (i+1)) (hst i) hd,hg] at h
    rw [← hs]
    exact le_trans (le_of_eq (by ring)) h

/-- Theorem 9.2 and the paragraph preceding Corollary 9.3 on one supplied family. -/
theorem Background.family_series (B : Background O) (hd : 2 ≤ d)
    (hne : (O : Set (E d)).Nonempty) :
    let S := B.supply hd
    ∃ H : HostSelection O (S.data.family (by omega)), ∀ k, 1 ≤ k →
      ∃ C : StructuralConstants d S.ambient, C.support = H.compact ∧
      ∃ G : P27CompletionConstants, ∃ A : SuppliedNormalized.InsertionConstants,
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ Y : Finished S.data hd H k C G A Λ ν, Localized Y ∧
          DomainV5.BothInputs S.originalInside Y.family ∧
          S.ActualBoundary Y.family G (linearLevel ((S.data.plan (by omega)).shift + Y.offset) Y.slope) ∧
          (3 ≤ d → SignedOn Y) := by
  intro S
  obtain ⟨H,_,_,_,hx,hb,h⟩ := radialSelection (by omega : 0 < d) hne S.data
  refine ⟨H,?_⟩
  intro k hk
  obtain ⟨C,hC,G,A,hY⟩ := M04_radial hd S.data H h hx hb k hk
  refine ⟨C,hC,G,A,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨Y,hL,hB,hP⟩ := hY Λ ν hΛ hν
  refine ⟨Y,hL,hB,OnReference.Actual.with_boundary S ?_,signed_on Y hL hP hC⟩
  rw [translated_linear]
  refine S.actual_of_jets _ (fun j => (Y.insert j).replacement) Y.stage Y.jets ?_ hL.2
  rw [hC]
  exact hL.1

end RitzPk.RawSupply
end
