import RitzPk.Completion.Core.Domains
import RitzPk.Completion.Core.Seed
import RitzPk.Completion.Core.SignedCertificates
import RitzPk.Completion.Geometry.Approximation
import RitzPk.Geometry.HostCompletion
import RitzPk.Geometry.PhysicalMeshJoin

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped ENNReal Distributions Topology BigOperators

variable {d : ℕ}

structure IntrinsicStage (d : ℕ) where
  carrier : TopologicalSpace.Opens (E d)
  mesh : MappedMesh carrier
  domain : TopologicalSpace.Opens (E d)
  inside : domain ≤ carrier
  degree : Fin mesh.n → ℕ

namespace IntrinsicStage
variable (A : IntrinsicStage d)

theorem ae_cover : ∀ᵐ x ∂volume, x ∈ (A.domain : Set (E d)) →
    ∃ i, x ∈ (A.mesh.T i).cell := by
  filter_upwards [A.mesh.ae_cover] with x hx
  exact fun h => hx (A.inside h)

def trial : TrialStage d where
  D := A.domain
  bounded := A.mesh.bounded.subset A.inside
  V := fullMappedP A.domain A.degree A.mesh.T
  finite := fullMappedP_finite A.domain A.degree A.mesh.T A.ae_cover
  supFinite := fullMappedP_sup_ne_top A.domain A.degree A.mesh.T A.ae_cover

def minimum : ℝ := A.mesh.minDiameter
def maximum : ℝ := A.mesh.maxDiameter
def ShapeBound (κ : ℝ) : Prop := A.mesh.ShapeBound κ
def UniformDegree (k : ℕ) : Prop := ∀ i, A.degree i = k

def ofMesh {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D)
    (degree : Fin M.n → ℕ) : IntrinsicStage d :=
  ⟨D, M, D, le_rfl, degree⟩

def withDegree (degree : Fin A.mesh.n → ℕ) : IntrinsicStage d :=
  { A with degree := degree }

@[simp] theorem ofMesh_trial {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D)
    (degree : Fin M.n → ℕ) : (ofMesh M degree).trial = M.stage degree := by
  rfl

theorem mem_trial_iff (u : H01 A.domain) :
    u ∈ A.trial.V ↔ ∀ i, ∃ c : Coefficients d (A.degree i),
      H01_value A.domain u =ᵐ[volume.restrict (A.mesh.T i).cell]
        (A.mesh.T i).physicalPolynomial c :=
  mem_fullMappedP_iff A.domain A.degree A.mesh.T u

/-- Degree inclusion changes only the polynomial restriction. It does
not imply that a Ritz instability lower bound is monotone in degree. -/
theorem degree_mono (a b : Fin A.mesh.n → ℕ) (h : ∀ i, a i ≤ b i) :
    (A.withDegree a).trial.V ≤ (A.withDegree b).trial.V := by
  let S : MappedSubdivision a A.mesh.T b A.mesh.T :=
    { parent := id
      reference := fun _ => AffineMap.id ℝ (E d)
      subset := fun _ => Subset.rfl
      coordinate := by intro i x hx; rfl
      degree := h }
  exact S.fullSpace_le A.domain

theorem P1_le (h : ∀ i, 1 ≤ A.degree i) :
    (A.withDegree (fun _ => 1)).trial.V ≤ A.trial.V :=
  A.degree_mono (fun _ => 1) A.degree h

end IntrinsicStage

/-- Actual forward charts are retained. Physical face matching is not
assumed for an independently refined incompatible partition. -/
structure IntrinsicRefinement {D : TopologicalSpace.Opens (E d)}
    (old fine : MappedMesh D) where
  parent : Fin fine.n → Fin old.n
  reference : Fin fine.n → E d →ᵃ[ℝ] E d
  referenceInto : ∀ i, MapsTo (reference i) (fine.T i).refCell (old.T (parent i)).refCell
  unchanged : ∀ i, EqOn (fine.T i).forward
    ((old.T (parent i)).forward ∘ reference i) (fine.T i).refCell

namespace IntrinsicRefinement
variable {D : TopologicalSpace.Opens (E d)} {old fine : MappedMesh D}
  (R : IntrinsicRefinement old fine)

def subdivision (k : ℕ) : MappedSubdivision (fun _ => k) old.T (fun _ => k) fine.T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ R.parent R.reference R.referenceInto
    R.unchanged (fun _ => le_rfl)

include R in
/-- This inclusion is valid on each actual cut domain as well. It uses
literal affine inverse coordinates, not equality of face images. -/
theorem fullSpace_le (U : TopologicalSpace.Opens (E d)) (k : ℕ) :
    fullMappedP U (fun _ : Fin old.n => k) old.T ≤
      fullMappedP U (fun _ : Fin fine.n => k) fine.T :=
  (R.subdivision k).fullSpace_le U
end IntrinsicRefinement

/-- Only null capacity is needed. This is the inhomogeneous H1
neighborhood-cutoff definition on the actual whole-space H01 model.
The graph norm is equivalent to the usual sum norm, so its null sets
are the same. The test cutoff is not required to have compact support
when the set is unbounded or only relatively closed. -/
def H1CapacityNull (S : Set (E d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : H01 (⊤ : TopologicalSpace.Opens (E d)),
    ‖u‖ < ε ∧ ∃ U : Set (E d), IsOpen U ∧ S ⊆ U ∧
      ∀ᵐ x ∂volume.restrict U, 1 ≤ H01_value ⊤ u x

theorem H1CapacityNull.mono {S T : Set (E d)} (h : H1CapacityNull T) (hST : S ⊆ T) :
    H1CapacityNull S := by
  intro ε hε
  obtain ⟨u, hu, U, hU, hTU, hone⟩ := h ε hε
  exact ⟨u, hu, U, hU, hST.trans hTU, hone⟩


structure IntrinsicSchedule (Ω : TopologicalSpace.Opens (E d))
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ) where
  stage : ℕ → IntrinsicStage d
  inside : ∀ J, (stage J).domain ≤ Ω
  supportInside : ∀ J, C.support ⊆ ((stage J).domain : Set (E d))
  shape : ∀ J, (stage J).ShapeBound C.shape
  minimumPos : ∀ J, 1 ≤ J → 0 < (stage J).minimum
  grading : ∀ J, 1 ≤ J → Λ*((stage J).maximum)^ν ≤ (stage J).minimum
  maximumTendsToZero : Tendsto (fun J => (stage J).maximum) atTop (𝓝 0)
  logConstant : ℝ
  logConstant_pos : 0 < logConstant
  linearLog : ∀ J, 1 ≤ J → logScale ell (stage J).minimum ≤ logConstant*(1+(J:ℝ))

structure IntrinsicStrongFamily (Ω : TopologicalSpace.Opens (E d))
    (hd : 2 ≤ d) (sign : SourceSign) (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    extends IntrinsicSchedule Ω C ell Λ ν where
  source : ∀ J, TestFunction (stage J).domain ℝ ⊤
  support : ∀ J, tsupport (source J : E d → ℝ) ⊆ C.support
  sourceSign : sign = .nonnegative → ∀ J x, 0 ≤ source J x
  unit : ∀ J, eLpNorm (source J : E d → ℝ) ∞
    (volume.restrict ((stage J).domain : Set (E d))) = 1
  growth : ∀ J, 1 ≤ J → C.signal*C.growth^J ≤
    (physicalEssentialSup (stage J).domain
      ((stage J).trial.ritz hd (H01_test _ (source J)))).toReal
  energy : 3 ≤ d → ∀ J, 1 ≤ J →
    ‖H01_gradient (stage J).domain (H01_test _ (source J))‖ ≤
      C.sourceEnergy*(1/2 : ℝ)^J
  allLogPowers : ∀ p : ℝ, 0 ≤ p → Tendsto (fun J =>
    (physicalEssentialSup (stage J).domain
      ((stage J).trial.ritz hd (H01_test _ (source J)))).toReal /
        (logScale ell (stage J).minimum)^p) atTop atTop

/-- Producer output before the common variational finish. Every
certificate has a legal dual and an estimate for every full probe. -/
structure IntrinsicCertificateFamily (Ω : TopologicalSpace.Opens (E d))
    (sign : SourceSign) (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    extends IntrinsicSchedule Ω C ell Λ ν where
  reaction : ℝ
  reaction_pos : 0 < reaction
  certificate : ∀ J, SignedStageCertificate (stage J).trial C.support
    (C.signal*C.growth^J*reaction) reaction
  sourceSign : sign = .nonnegative → ∀ J x, 0 ≤ (certificate J).input x
  energy : 3 ≤ d → ∀ J, 1 ≤ J →
    ‖H01_gradient (stage J).domain (H01_test _ (certificate J).input)‖ ≤
      C.sourceEnergy*(1/2 : ℝ)^J

namespace IntrinsicCertificateFamily
variable {Ω : TopologicalSpace.Opens (E d)} {sign : SourceSign}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
  (P : IntrinsicCertificateFamily Ω sign C ell Λ ν)

theorem growth (hd : 2 ≤ d) (J : ℕ) :
    C.signal*C.growth^J ≤ ((P.certificate J).output hd).toReal := by
  have h := ((P.certificate J).output_bound hd P.reaction_pos).2
  simpa only [mul_div_cancel_right₀ _ P.reaction_pos.ne'] using h

def toStrongFamily (hd : 2 ≤ d) : IntrinsicStrongFamily Ω hd sign C ell Λ ν where
  toIntrinsicSchedule := P.toIntrinsicSchedule
  source := fun J => (P.certificate J).input
  support := fun J => (P.certificate J).support
  sourceSign := P.sourceSign
  unit := fun J => (P.certificate J).unit
  growth := fun J _ => P.growth hd J
  energy := P.energy
  allLogPowers := by
    intro p hp
    have h := RitzMain.Analysis.ScaleSelection.same_sequence_polylog
      (γ := C.growth) (c := C.signal) (B := P.logConstant)
      (hMin := fun J => (P.stage J).minimum/ell)
      (inputNorm := fun _ => 1) (outputNorm := fun J => ((P.certificate J).output hd).toReal)
      C.growth_gt_one C.signal_pos P.logConstant_pos (fun _ _ => rfl)
      P.linearLog (fun J _ => P.growth hd J) p hp
    simpa only [mul_one] using! h.1
end IntrinsicCertificateFamily

namespace IntrinsicStrongFamily
variable {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d} {sign : SourceSign}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
  (F : IntrinsicStrongFamily Ω hd sign C ell Λ ν)

def output (J : ℕ) : ℝ≥0∞ := physicalEssentialSup (F.stage J).domain
  ((F.stage J).trial.ritz hd (H01_test _ (F.source J)))

def Exact : Prop := ∀ J, (F.stage J).domain = Ω
def UniformDegree (k : ℕ) : Prop := ∀ J, (F.stage J).UniformDegree k

def H01Approximation : Prop := ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
  ∃ v : extendedTrial (F.stage J).domain Ω (F.inside J) (F.stage J).trial.V,
    ‖u-(v : H01 Ω)‖ < ε

def GradientConverges : Prop := ∀ u : H01 Ω, Tendsto (fun J =>
  ‖H01_gradient Ω (u-(F.stage J).trial.ambientRitz Ω (F.inside J) hd u)‖) atTop (𝓝 0)

def H01Converges : Prop := ∀ u : H01 Ω, Tendsto (fun J =>
  ‖u-(F.stage J).trial.ambientRitz Ω (F.inside J) hd u‖) atTop (𝓝 0)

theorem all_real_log_powers (p : ℝ) :
    Tendsto (fun J => (F.output J).toReal/(logScale ell (F.stage J).minimum)^p)
      atTop atTop := by
  by_cases hp : 0 ≤ p
  · exact F.allLogPowers p hp
  have hbase : Tendsto (fun J => (F.output J).toReal) atTop atTop := by
    simpa only [Real.rpow_zero, div_one] using! F.allLogPowers 0 (by norm_num)
  apply tendsto_atTop_mono' atTop (Eventually.of_forall ?_) hbase
  intro J
  have hlog := logScale_ge_one ell (F.stage J).minimum
  have hpos : 0 < (logScale ell (F.stage J).minimum)^p :=
    Real.rpow_pos_of_pos (by linarith) _
  have hpow : (logScale ell (F.stage J).minimum)^p ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hlog (le_of_lt (lt_of_not_ge hp))
  simpa only [div_one] using div_le_div_of_nonneg_left ENNReal.toReal_nonneg hpos hpow

theorem gradientConverges_of_approximation (h : F.H01Approximation) : F.GradientConverges := by
  intro u
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h u ε hε)
  refine ⟨N, ?_⟩
  intro J hJ
  obtain ⟨v, hv⟩ := hN J hJ
  letI := (F.stage J).trial.finite
  have hb := @innerFiniteTrialRitz_best_approximation d (F.stage J).domain Ω
    (F.inside J) (F.stage J).trial.V (F.stage J).trial.finite hd (F.stage J).trial.bounded u v
  have hg := (Geometry.gradient_le_graph_norm Ω (u-(v : H01 Ω))).trans_lt hv
  have herr : ‖H01_gradient Ω
      (u-(F.stage J).trial.ambientRitz Ω (F.inside J) hd u)‖ < ε := hb.trans_lt hg
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using herr

theorem H01Converges_of_approximation (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (h : F.H01Approximation) : F.H01Converges := by
  obtain ⟨K, hK, hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω hΩ
  intro u
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun J => (hbound (u-(F.stage J).trial.ambientRitz Ω (F.inside J) hd u)).2)
  simpa only [mul_zero] using (F.gradientConverges_of_approximation h u).const_mul K
end IntrinsicStrongFamily

/-- A geometric face-to-face partition is an explicit extra premise.
The original reference charts may have incompatible parametrizations. -/
structure AffineInteriorFamily (Ω : TopologicalSpace.Opens (E d)) (κ : ℝ) where
  mesh : ℕ → MappedMesh Ω
  faceToFace : ∀ J, (mesh J).FaceToFace
  chartBiLipschitz : ∀ J i, ∃ L : ℝ, ClosedCellBiLipschitz ((mesh J).T i) L
  shape : ∀ J, (mesh J).ShapeBound κ
  fine : Tendsto (fun J => (mesh J).maxDiameter) atTop (𝓝 0)
  eventuallyAffine : EventuallyAffineInterior mesh

def MeshApproximation {Ω : TopologicalSpace.Opens (E d)}
    (M : ℕ → MappedMesh Ω) (degree : ∀ J, Fin (M J).n → ℕ) : Prop :=
  ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
    ∃ v : ((M J).stage (degree J)).V, ‖u-(show H01 Ω from v.val)‖ < ε

def MeshRitzConverges {Ω : TopologicalSpace.Opens (E d)}
    (M : ℕ → MappedMesh Ω) (degree : ∀ J, Fin (M J).n → ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ u : H01 Ω, Tendsto (fun J => ‖u-(show H01 Ω from ((M J).stage (degree J)).ritz hd u)‖) atTop (𝓝 0)

theorem meshApproximation_degree_mono {Ω : TopologicalSpace.Opens (E d)}
    (M : ℕ → MappedMesh Ω) (a b : ∀ J, Fin (M J).n → ℕ)
    (h : ∀ J i, a J i ≤ b J i) (ha : MeshApproximation M a) : MeshApproximation M b := by
  intro u ε hε
  filter_upwards [ha u ε hε] with J hJ
  obtain ⟨v, hv⟩ := hJ
  refine ⟨⟨v.val, ?_⟩, hv⟩
  exact (IntrinsicStage.ofMesh (M J) (a J)).degree_mono (a J) (b J) (h J) v.property

theorem meshRitzConverges_of_approximation {Ω : TopologicalSpace.Opens (E d)}
    (M : ℕ → MappedMesh Ω) (degree : ∀ J, Fin (M J).n → ℕ) (hd : 2 ≤ d)
    (h : MeshApproximation M degree) : MeshRitzConverges M degree hd := by
  have hgrad : ∀ u : H01 Ω, Tendsto (fun J =>
      ‖H01_gradient Ω (u-(show H01 Ω from ((M J).stage (degree J)).ritz hd u))‖) atTop (𝓝 0) := by
    intro u
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h u ε hε)
    refine ⟨N, ?_⟩
    intro J hJ
    obtain ⟨v, hv⟩ := hN J hJ
    letI := ((M J).stage (degree J)).finite
    have hb := @finiteTrialRitz_best_approximation d Ω ((M J).stage (degree J)).V
      ((M J).stage (degree J)).finite hd (M J).bounded u v
    have herr : ‖H01_gradient Ω (u-(show H01 Ω from ((M J).stage (degree J)).ritz hd u))‖ < ε :=
      hb.trans_lt ((Geometry.gradient_le_graph_norm Ω (u-(show H01 Ω from v.val))).trans_lt hv)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using herr
  obtain ⟨K, hK, hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω (M 0).bounded
  intro u
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun J => (hbound (u-(show H01 Ω from ((M J).stage (degree J)).ritz hd u))).2)
  simpa only [mul_zero] using (hgrad u).const_mul K

/-- A fixed canonical reference simplex is used for host normalization.
Physical shape does not normalize an arbitrary supplied reference chart. -/
structure AffineHostData {Ω : TopologicalSpace.Opens (E d)} {κ : ℝ}
    (B : AffineInteriorFamily Ω κ) where
  referenceVertices : Fin (d+1) → E d
  referenceIndependent : AffineIndependent ℝ referenceVertices
  referenceHull : Set (E d)
  referenceHull_eq : referenceHull = convexHull ℝ (range referenceVertices)
  onset : ℕ
  compact : Set (E d)
  compactness : IsCompact compact
  inside : compact ⊆ (Ω : Set (E d))
  host : ∀ J, onset ≤ J → Fin (B.mesh J).n
  affine : ∀ J hJ, (B.mesh J).WholeMapAffine (host J hJ)
  hostInside : ∀ J hJ, ((B.mesh J).T (host J hJ)).cell ⊆ compact
  chart : ∀ J, onset ≤ J → E d ≃ᵃ[ℝ] E d
  chartImage : ∀ J hJ, chart J hJ '' referenceHull = ((B.mesh J).T (host J hJ)).cell
  normalizedConstant : ℝ
  positive : 0 < normalizedConstant
  normalized : ∀ J hJ x, x ∈ referenceHull → ∀ y, y ∈ referenceHull →
    (Metric.diam ((B.mesh J).T (host J hJ)).cell/normalizedConstant)*dist x y ≤
      dist (chart J hJ x) (chart J hJ y) ∧
    dist (chart J hJ x) (chart J hJ y) ≤
      normalizedConstant*Metric.diam ((B.mesh J).T (host J hJ)).cell*dist x y

structure IntrinsicOneHostReplacement {D : TopologicalSpace.Opens (E d)}
    (old : MappedMesh D) where
  host : Fin old.n
  mesh : MappedMesh D
  refinement : IntrinsicRefinement old mesh
  everyExterior : ∀ i, i ≠ host → ∃ j, mesh.T j = old.T i
  noExtraExterior : ∀ j, refinement.parent j ≠ host → mesh.T j = old.T (refinement.parent j)
  wholeOuterFacets : ∀ s : Finset (Fin (d+1)), s.card = d →
    ∃ j t, (mesh.T j).cell ⊆ (old.T host).cell ∧
      mesh.physicalFace j t = old.physicalFace host s
  faceToFace : mesh.FaceToFace
  maximumUpper : mesh.maxDiameter ≤ old.maxDiameter
  maximumLower : old.maxDiameter/2 ≤ mesh.maxDiameter
  minimumUpper : mesh.minDiameter ≤ old.minDiameter

namespace IntrinsicOneHostReplacement
variable {D : TopologicalSpace.Opens (E d)} {old : MappedMesh D}
  (R : IntrinsicOneHostReplacement old)

theorem fullSpace_le (k : ℕ) : (old.pkStage k).V ≤ (R.mesh.pkStage k).V :=
  R.refinement.fullSpace_le D k
end IntrinsicOneHostReplacement

/-- The protected carrier is a literal affine copy of a completed seed
mesh. Completed mesh means the entire amplifier, genuine cap and collar.
The global chart on every protected cell is retained literally. -/
structure ProtectedSeedPatch (A : IntrinsicStage d) (k : ℕ) where
  seed : EnclosedSeed d k
  depth : ℕ
  copy : ChildSimilarity d
  domain : TopologicalSpace.Opens (E d)
  domain_eq : domain = copy.imageOpen seed.geometry.outer
  mesh : MappedMesh domain
  inside : domain ≤ A.domain
  canonicalCell : simplicialTopCells (seed.geometry.completedMesh depth).complex ≃ Fin mesh.n
  completeCellImage : ∀ i,
    copy.apply '' simplicialTopCellHull (seed.geometry.completedMesh depth).complex i =
      (mesh.T (canonicalCell i)).cell
  affine : ∀ i, mesh.WholeMapAffine i
  globalIndex : Fin mesh.n ↪ Fin A.mesh.n
  chart_eq : ∀ i, A.mesh.T (globalIndex i) = mesh.T i
  noExteriorInterior : ∀ j, (∀ i, globalIndex i ≠ j) →
    Disjoint (A.mesh.T j).cell (domain : Set (E d))

namespace ProtectedSeedPatch
variable {A : IntrinsicStage d} {k : ℕ} (P : ProtectedSeedPatch A k)

def ProtectedDegree (degree : Fin A.mesh.n → ℕ) : Prop := ∀ i, degree (P.globalIndex i) = k

def extendedDual (z : (P.mesh.pkStage k).V) : H01 A.domain := H01_inclusion P.inside z.val

/-- One legal selected dual suffices. The restriction is the actual
physical value and gradient on the protected domain, with free trace. -/
structure ProbeRestriction (degree : Fin A.mesh.n → ℕ) where
  probe : (A.withDegree degree).trial.V → FreeMappedProbe P.mesh (fun _ => k)
  value_eq : ∀ v, (probe v).value = restrictL2 (P.domain : Set (E d)) (H01_value A.domain v.val)
  gradient_eq : ∀ v, (probe v).gradient =
    restrictL2 (P.domain : Set (E d)) (H01_gradient A.domain v.val)
  pair_eq : ∀ v z, freeMappedPair (probe v) z =
    H01_dirichlet A.domain v.val (H01_inclusion P.inside z)
  sup_le : ∀ v, freeMappedSup (probe v) ≤ physicalEssentialSup A.domain v.val

/-- Local analytic input. It assumes no global Ritz output lower bound.
The free-probe inequality covers arbitrary outer traces. -/
structure LocalCertificate (K : Set (E d)) (signal reaction : ℝ) where
  input : TestFunction A.domain ℝ ⊤
  support : tsupport (input : E d → ℝ) ⊆ K
  unit : eLpNorm (input : E d → ℝ) ∞ (volume.restrict (A.domain : Set (E d))) = 1
  dual : (P.mesh.pkStage k).V
  signal_bound : signal ≤ |H01_dirichlet A.domain (H01_test _ input) (P.extendedDual dual)|
  allFreeProbe : ∀ v : FreeMappedProbe P.mesh (fun _ => k), freeMappedSup v ≠ ⊤ →
    |freeMappedPair v dual.val| ≤ reaction*(freeMappedSup v).toReal

end ProtectedSeedPatch

end RitzPk.Completion
