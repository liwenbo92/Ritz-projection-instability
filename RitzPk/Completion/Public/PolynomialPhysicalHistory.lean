import RitzPk.Completion.Public.PersistentHistoryData
import RitzPk.Completion.Core.PolynomialLevelSelection
import RitzPk.Completion.Core.SignedCertificates
import RitzPk.Completion.Core.AffineSelection

/-! Matched history before any strong-family conclusion. Each comparison
is with the actual creation ancestor, even at the first returned index. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter Metric MeasureTheory
open scoped Topology Classical ENNReal Distributions NNReal

variable {d k q start gap : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {err : ℝ → ℝ} {H : PersistentHistoryConstants d k} {C : StructuralConstants d B}
  {W : Levels q err start gap} {β : ℝ}

structure History (Ω : TopologicalSpace.Opens (E d)) (C : StructuralConstants d B)
    (H : PersistentHistoryConstants d k) (W : Levels q err start gap) (β : ℝ) where
  domain : ℕ → TopologicalSpace.Opens (E d)
  mesh : ∀ J, MappedMesh (domain J)
  inner : ∀ J, domain J ≤ B
  supportInside : ∀ J, C.support ⊆ (domain J : Set (E d))
  shape : ∀ J, (mesh J).ShapeBound C.shape
  reaction : ℝ
  reaction_pos : 0 < reaction
  certificate : ∀ J, SignedStageCertificate ((mesh J).pkStage k) C.support
    (C.signal*C.growth^J*reaction) reaction
  positive : ∀ J x, 0 ≤ (certificate J).input x
  energySquared : ∀ J, ‖H01_gradient (domain J) (H01_test _ (certificate J).input)‖^2 ≤
    C.sourceEnergy^2 * dyadic (W.m J)^(d-2)*β^J
  reference : ℕ → MappedMesh Ω
  referenceNested : ∀ i j, i ≤ j → MappedSubdivision (fun _ : Fin (reference i).n => k) (reference i).T
    (fun _ : Fin (reference j).n => k) (reference j).T
  referenceParentSelf : ∀ J t, (referenceNested J J le_rfl).parent t = t
  referenceParentComp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l) t,
    (referenceNested i l (hij.trans hjl)).parent t =
      (referenceNested i j hij).parent ((referenceNested j l hjl).parent t)
  physicalCell : ∀ J, Fin (reference J).n ≃ Fin (mesh J).n
  physicalCellLower : ∀ J i, H.liftLower*Metric.diam ((reference J).T i).cell ≤
    Metric.diam ((mesh J).T (physicalCell J i)).cell
  boundaryWitness : ∀ J, ∃ i : Fin (mesh J).n,
    (((mesh J).T i).cell ∩ frontier (domain J : Set (E d))).Nonempty
  actualBoundaryScale : ∀ J i,
    (((mesh J).T i).cell ∩ frontier (domain J : Set (E d))).Nonempty →
    H.boundaryLower*(dyadic ∘ W.r) J ≤ Metric.diam ((mesh J).T i).cell ∧
      Metric.diam ((mesh J).T i).cell ≤ H.boundaryUpper*(dyadic ∘ W.r) J
  actualMaximum : ∀ J,
    H.coarseLower*(dyadic ∘ W.m) J ≤ (mesh J).maxDiameter ∧
      (mesh J).maxDiameter ≤ H.coarseUpper*(dyadic ∘ W.m) J
  birth : ∀ i, PersistentAmplifierBirth (reference i) H i
  birthCellLower : ∀ i t,
    H.creationLower*((dyadic ∘ W.m) i*H.rho^(i+1)) ≤
      Metric.diam ((reference i).T ((birth i).cell t)).cell
  creationStage : ∀ J, Fin (reference J).n → Fin (J+1)
  creationAncestor : ∀ J t, Fin (reference (creationStage J t).val).n
  ancestorParent : ∀ J t, creationAncestor J t =
    (referenceNested (creationStage J t).val J
      (Nat.le_of_lt_succ (creationStage J t).isLt)).parent t
  actualBirthStage : ∀ i t, (creationStage i ((birth i).cell t)).val = i
  otherCreationLower : ∀ J t,
    creationAncestor J t ∉ range (birth (creationStage J t).val).cell →
    H.creationLower*(dyadic ∘ W.r) (creationStage J t).val ≤
      Metric.diam ((reference (creationStage J t).val).T (creationAncestor J t)).cell
  -- Compare each descendant ONCE with its actual creation cell. There
  -- is no product of constants over successive refinement stages.
  descendantFromCreation : ∀ J t,
    H.descendantLower*((dyadic ∘ W.r) J/(dyadic ∘ W.r) (creationStage J t).val)*
      Metric.diam ((reference (creationStage J t).val).T (creationAncestor J t)).cell ≤
        Metric.diam ((reference J).T t).cell

namespace History
variable (T : History Ω C H W β)

theorem ancestor_lower (J : ℕ) (t : Fin (T.reference J).n) :
    H.creationLower * W.floor H.rho J ≤
      (dyadic (W.r J) / dyadic (W.r (T.creationStage J t).val)) *
       Metric.diam ((T.reference (T.creationStage J t).val).T (T.creationAncestor J t)).cell := by
  let i := (T.creationStage J t).val
  have hi : i ≤ J := Nat.le_of_lt_succ (T.creationStage J t).isLt
  let ratio := dyadic (W.r J) / dyadic (W.r i)
  have hr : 0 ≤ ratio := (div_pos (dyadic_pos _) (dyadic_pos _)).le
  by_cases ht : T.creationAncestor J t ∈ range (T.birth i).cell
  · obtain ⟨s,hs⟩ := ht
    have hb := T.birthCellLower i s
    rw [hs] at hb
    have hf : W.floor H.rho J ≤ ratio * (dyadic (W.m i)*H.rho^(i+1)) := by
      let sizes := fun n : ℕ =>
        (dyadic (W.r J)/dyadic (W.r n)) * (dyadic (W.m n)*H.rho^(n+1))
      have hfinite : (sizes '' Set.Iic J).Finite := (Set.finite_Iic J).image sizes
      have hmem : sizes i ∈ sizes '' Set.Iic J := ⟨i,hi,rfl⟩
      change min (dyadic (W.r J)) (sInf (sizes '' Set.Iic J)) ≤ sizes i
      exact (min_le_right _ _).trans (csInf_le hfinite.bddBelow hmem)
    calc
      _ ≤ H.creationLower * (ratio * (dyadic (W.m i)*H.rho^(i+1))) :=
        mul_le_mul_of_nonneg_left hf H.creationLower_pos.le
      _ = ratio * (H.creationLower * (dyadic (W.m i)*H.rho^(i+1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hr
  · have hf : W.floor H.rho J ≤ dyadic (W.r J) := min_le_left _ _
    calc
      _ ≤ H.creationLower * dyadic (W.r J) := mul_le_mul_of_nonneg_left hf H.creationLower_pos.le
      _ = ratio * (H.creationLower * dyadic (W.r i)) := by
        dsimp [ratio]
        field_simp [(dyadic_pos (W.r i)).ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (T.otherCreationLower J t ht) hr

theorem reference_lower (J : ℕ) (t : Fin (T.reference J).n) :
    H.descendantLower * (H.creationLower * W.floor H.rho J) ≤
      Metric.diam ((T.reference J).T t).cell := by
  have h := mul_le_mul_of_nonneg_left (T.ancestor_lower J t) H.descendantLower_pos.le
  rw [← mul_assoc H.descendantLower (dyadic _ / dyadic _)] at h
  exact h.trans (T.descendantFromCreation J t)

/-- The floor is a conclusion. A one-way injection into the physical mesh
would be insufficient here, since an unaccounted cell could be smaller. -/
theorem minimum (J : ℕ) :
    H.minimumPrefactor * W.floor H.rho J ≤ (T.mesh J).minDiameter := by
  apply le_csInf (T.mesh J).diameterValues_nonempty
  rintro _ ⟨s,rfl⟩
  obtain ⟨t,rfl⟩ := (T.physicalCell J).surjective s
  rw [H.minimumPrefactor_eq]
  simp only [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (T.reference_lower J t) H.liftLower_pos.le).trans
    (T.physicalCellLower J t)

theorem weak_minimum (J : ℕ) :
    H.minimumPrefactor * H.rho * dyadic (W.r J) * H.rho^J ≤ (T.mesh J).minDiameter := by
  calc
    _ = H.minimumPrefactor * (dyadic (W.r J)*H.rho^(J+1)) := by rw [pow_succ]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (W.weak H.rho_pos H.rho_lt_one.le J)
      H.minimumPrefactor_pos.le).trans (T.minimum J)

theorem minimum_pos (J : ℕ) : 0 < (T.mesh J).minDiameter :=
  (mul_pos (mul_pos (mul_pos H.minimumPrefactor_pos H.rho_pos) (dyadic_pos _))
    (pow_pos H.rho_pos J)).trans_le (T.weak_minimum J)

end History
end RitzPk.Completion.Public.PolynomialHistory
