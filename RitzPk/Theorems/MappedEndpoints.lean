import RitzPk.Geometry.HostCompletion
import RitzPk.Certificates.CanonicalSchedule

/-! Common mapped-domain numerical/physical finishing layer. Each producer
must provide an actual mapped mesh and its complete certificate. This
consumer does not assert all-degree seed existence, H §10 transport,
regular exact realization, boundary fitting or approximation by itself.
Compatible and intrinsic incompatible geometry are separate predicates.
Use the actual domain D(m) and cell maps on each stage; for moving/inner
ambient variants use the ambient Ritz wrapper, not illegal restriction. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set MeasureTheory Filter
open scoped ENNReal Distributions Topology
variable {d : ℕ}

structure MappedCompletion (D : TopologicalSpace.Opens (E d)) (k : ℕ)
    (K : Set (E d)) (s C κ : ℝ) where
  mesh : MappedMesh D
  certificate : PositiveStageCertificate (mesh.pkStage k) K s C
  shape : mesh.ShapeBound κ
  K_inside : K ⊆ (D : Set (E d))

structure MappedDyadicSupply (D : ℕ → TopologicalSpace.Opens (E d)) (k : ℕ) (K : Set (E d))
    (start : ℕ) (a b ρ B c γ C κ CE : ℝ) where
  complete : ∀ m, start ≤ m → ∀ J : ℕ, MappedCompletion (D m) k K (c*γ^J) C κ
  minmax : ∀ m (hm : start ≤ m) J,
    let M := (complete m hm J).mesh
    a*dyadic m*ρ^J ≤ M.minDiameter ∧ M.maxDiameter ≤ b*dyadic m
  energy : 3 ≤ d → ∀ m (hm : start ≤ m) J,
    ‖H01_gradient (D m) (H01_test _ (complete m hm J).certificate.input)‖^2 ≤ CE^2*dyadic m*B^J

/-- Literal linear-clock strong conclusion on the actual mapped stage
spaces. The geometry producer may give additional clauses (unchanged
charts, compatible maps, q-polynomial geometry, transport, etc.). None
is derived from a diameter envelope. -/
theorem mappedDyadicSupply_strong (hd : 2 ≤ d) (D : ℕ → TopologicalSpace.Opens (E d))
    (k : ℕ) (K : Set (E d)) (start : ℕ) (a b ρ B c γ C κ CE : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hB : 0 ≤ B) (hc : 0 < c) (hγ : 1 < γ) (hC : 0 < C) (hCE : 0 ≤ CE)
    (P : MappedDyadicSupply D k K start a b ρ B c γ C κ CE) (Λ ν : ℝ) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ (n₀ M : ℕ) (hready : ∀ J, start ≤ linearLevel n₀ M J) (L : ℝ), 2 ≤ M ∧ 0 < L ∧
      let S := fun J => P.complete (linearLevel n₀ M J) (hready J) J
      (∀ J, 1 ≤ J →
        0 < (S J).mesh.minDiameter ∧ Λ*((S J).mesh.maxDiameter)^ν ≤ (S J).mesh.minDiameter ∧
        1+|Real.log (S J).mesh.minDiameter| ≤ L*(1+(J:ℝ)) ∧
        (S J).certificate.output hd ≠ ⊤ ∧ (c/C)*γ^J ≤ ((S J).certificate.output hd).toReal ∧
        (3 ≤ d → ‖H01_gradient (D (linearLevel n₀ M J))
          (H01_test _ (S J).certificate.input)‖ ≤ CE*(1/2:ℝ)^J)) ∧
      Tendsto (fun J => (S J).mesh.maxDiameter) atTop (𝓝 0) ∧
      (∀ p : ℝ, 0 ≤ p → Tendsto (fun J => ((S J).certificate.output hd).toReal /
        (1+|Real.log (S J).mesh.minDiameter|)^p) atTop atTop ∧
        ∀ A : ℝ, 0 < A → ∀ᶠ J : ℕ in atTop, A*(1+|Real.log (S J).mesh.minDiameter|)^p < ((S J).certificate.output hd).toReal) := by
  obtain ⟨mStar,hmStar,hsmall⟩ := exists_admissible_start b start
  obtain ⟨n₀,M,hn,hM,hth,hE⟩ := linearLevel_exists ha hb hρ hρ1 hB hΛ hν mStar
  have hr (J : ℕ) : start ≤ linearLevel n₀ M J := hmStar.trans (hn.trans (Nat.le_add_right _ _))
  let S := fun J => P.complete (linearLevel n₀ M J) (hr J) J
  obtain ⟨L,hL,hgeom,href⟩ := linearLevel_mesh_finish ha ha1 hb hρ hρ1 hΛ hν mStar n₀ M hn hM hsmall hth
    (fun J => (S J).mesh.minDiameter) (fun J => (S J).mesh.maxDiameter)
    (fun J _ => ⟨(S J).mesh.minDiameter_le_maxDiameter,(P.minmax _ (hr J) J).1,(P.minmax _ (hr J) J).2⟩)
  refine ⟨n₀,M,hr,L,hM,hL,?_,href,?_⟩
  · intro J hJ
    obtain ⟨hmin,hgrade,hlog⟩ := hgeom J hJ
    obtain ⟨hfin,hout⟩ := (S J).certificate.output_bound hd hC
    have hg : (c/C)*γ^J ≤ ((S J).certificate.output hd).toReal := by convert hout using 1 <;> ring
    refine ⟨hmin,hgrade,hlog,hfin,hg,?_⟩
    intro hd3
    apply energy_norm_finish _ CE (norm_nonneg _) hCE J
    exact (P.energy hd3 _ (hr J) J).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hE J) (sq_nonneg CE))
  · exact positiveStageFamily_polylog hd (fun J => (S J).mesh.pkStage k)
      K c γ C L hc hγ hC hL (fun J => (S J).certificate) (fun J => (S J).mesh.minDiameter) (fun J hJ => (hgeom J hJ).2.2)

/-- Physical moving-domain or inner-domain certificate in a common
ambient space. This requires the actual containment and stage operator;
it does not assert energy convergence of transported fixed inputs. -/
theorem mappedCompletion_ambient (hd : 2 ≤ d) {D Ω : TopologicalSpace.Opens (E d)} (h : D ≤ Ω)
    {k : ℕ} {K : Set (E d)} {s C κ : ℝ} (P : MappedCompletion D k K s C κ) (hC : 0 < C) :
    let T := P.mesh.pkStage k
    physicalEssentialSup Ω (T.ambientRitz Ω h hd (H01_inclusion h (H01_test D P.certificate.input))) ≠ ⊤ ∧
    s/C ≤ (physicalEssentialSup Ω (T.ambientRitz Ω h hd (H01_inclusion h (H01_test D P.certificate.input)))).toReal :=
  P.certificate.ambient_output_bound hd hC Ω h

/-- P30/H §10: the old minimum and newly inserted host term are separate.
This simple lemma applies once the actual one-host operation has proved
its literal diameter comparisons. It does not require spare exterior
grading, and does not assert this comparison for other mesh operations. -/
theorem retained_minimum_grading (Λ ν μold HOld μnew HNew hostBudget : ℝ)
    (hΛ : 0 ≤ Λ) (hν : 0 ≤ ν) (hH : 0 ≤ HNew) (hH' : HNew ≤ HOld)
    (hold : Λ*HOld^ν ≤ μold) (hhost : Λ*HOld^ν ≤ hostBudget)
    (hmin : min μold hostBudget ≤ μnew) : Λ*HNew^ν ≤ μnew := by
  have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hH hH' hν) hΛ
  exact hh.trans ((le_min hold hhost).trans hmin)

/-- Necessary comparison for the specified operation in H Theorem 10.3.
No seed existence or output lower bound occurs in this implication. -/
theorem retained_minimum_converse (Λ ν μold HOld μnew HNew : ℝ)
    (hΛ : 0 ≤ Λ) (hν : 0 ≤ ν) (hH : 0 ≤ HOld)
    (hhalf : HOld/2 ≤ HNew) (hμ : μnew ≤ μold) (hgrade : Λ*HNew^ν ≤ μnew) :
    Λ*(HOld/2)^ν ≤ μold := by
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhalf hν) hΛ).trans (hgrade.trans hμ)
end RitzPk
