import RitzPk.SuppliedHolder
import RitzPk.SuppliedRegular
noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public Metric
open scoped Topology Distributions NNReal
variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {α A : ℝ}

theorem all_mesh_power (R : FixedRealization Ω) (hA : 0 < A)
    (hp : 0 < α) (hu : α ≤ 1)
    (hreg : ∀ i, TopDerivativeHolder 1 α (R.mesh.T i).forward (R.mesh.T i).refCell) :
    ∃ B : ℝ, A ≤ B ∧ ∀ M : MappedMesh Ω, 0 < M.maxDiameter →
    let t := M.maxDiameter
    A*t*oldDerivativeModulus R (A*t) ≤ B*t^(1+α) ∧
    A*oldDerivativeModulus R (A*t) ≤ B*t^α := by
  obtain ⟨D,hD,h⟩ := fullVolumeModulus_oscillation_bound R hp hreg
  let L := max 1 (diam (closure (Ω : Set (E d))))
  let B := max A (A*(A*L+D*A^α))
  refine ⟨B,le_max_left _ _,?_⟩
  intro M ht t
  have htp : t ≤ L*t^α := by
    rcases le_total t 1 with ht1 | ht1
    · have ht' : t ≤ t^α := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' ht.le ht1 hp.le hu
      exact ht'.trans (le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) (le_max_left _ _))
    · have hl : t ≤ L := by
        apply le_trans _ (le_max_right _ _)
        apply csSup_le M.diameterValues_nonempty
        rintro _ ⟨i,rfl⟩
        apply diam_mono _ M.bounded.closure
        rw [M.cover]
        exact subset_iUnion (fun j => (M.T j).cell) i
      exact hl.trans (le_mul_of_one_le_right (ht.le.trans hl) (Real.one_le_rpow ht1 hp.le))
  have hu' : A*oldDerivativeModulus R (A*t) ≤ B*t^α := by
    have hb := h (A*t)
    rw [abs_of_pos (mul_pos hA ht),Real.mul_rpow hA.le ht.le] at hb
    rw [oldDerivativeModulus_eq]
    calc
      _ ≤ A*(A*t+D*(A^α*t^α)) := mul_le_mul_of_nonneg_left hb hA.le
      _ ≤ A*(A*(L*t^α)+D*(A^α*t^α)) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left htp hA.le) le_rfl) hA.le
      _ = A*(A*L+D*A^α)*t^α := by ring
      _ ≤ B*t^α := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)
  refine ⟨?_,hu'⟩
  rw [Real.rpow_add ht,Real.rpow_one]
  calc
    _ = t*(A*oldDerivativeModulus R (A*t)) := by ring
    _ ≤ t*(B*t^α) := mul_le_mul_of_nonneg_left hu' ht.le
    _ = _ := by ring

theorem budget (R : FixedRealization Ω) (G : RegularGeometryConstants) :
    ∃ D : ℝ → ℝ, (∀ β, 0 < D β) ∧
    ∀ β, VolumeExponent R β → ∀ M : MappedMesh Ω, 0 < M.maxDiameter →
      let t := M.maxDiameter
      G.transport*t*oldDerivativeModulus R (G.transport*t) ≤ D β*t^(1+β) ∧
      G.transport*oldDerivativeModulus R (G.transport*t) ≤ D β*t^β := by
  have h (β : ℝ) : ∃ B : ℝ, 0 < B ∧ (VolumeExponent R β →
      ∀ M : MappedMesh Ω, 0 < M.maxDiameter →
      let t := M.maxDiameter
      G.transport*t*oldDerivativeModulus R (G.transport*t) ≤ B*t^(1+β) ∧
      G.transport*oldDerivativeModulus R (G.transport*t) ≤ B*t^β) := by
    by_cases he : VolumeExponent R β
    · obtain ⟨B,hB,h⟩ := all_mesh_power R G.transport_pos he.1 he.2.1 he.2.2
      exact ⟨B,G.transport_pos.trans_le hB,fun _ => h⟩
    exact ⟨1,one_pos,fun h => (he h).elim⟩
  choose D hD huse using h
  exact ⟨D,hD,huse⟩
end RitzPk.PreparedV09
