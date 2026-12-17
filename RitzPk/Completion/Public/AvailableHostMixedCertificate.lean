import RitzPk.Completion.Public.AvailableHostMixedMesh
import RitzPk.Completion.Public.AvailableHostMappedCertificate
import RitzPk.Completion.Public.AvailableHostCertificates

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.AvailableHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open Set MeasureTheory
open scoped Classical ENNReal

variable {d : ℕ} {D U : TopologicalSpace.Opens (E d)}

/-- A complete old exterior cell cannot touch the actual affine host
interior. Face-to-face geometry makes any such contact a host simplex
face; an interior point would force that face to be the whole host,
contradicting the original AE-disjoint partition and positive host volume. -/
theorem exterior_disjoint_hostOpen (M : MappedMesh D) (host : Fin M.n)
    (haffine : M.WholeMapAffine host) (hface : M.FaceToFace)
    (i : Fin M.n) (hi : i≠host) :
    Disjoint (M.T i).cell (hostOpen M host : Set (E d)) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxHost
  obtain ⟨s,t,hinter,_⟩ := hface host i hi.symm
  have hxface : x ∈ convexHull ℝ
      (physicalBasis M host haffine '' (s : Set (Fin (d+1)))) := by
    rw [physicalBasis_face,← hinter]
    exact ⟨interior_subset hxHost,hxi⟩
  have hxpos : ∀ j, 0<(physicalBasis M host haffine).coord j x := by
    have hx : x ∈ interior (affineBasisHull (physicalBasis M host haffine)) := by
      rw [physicalBasis_hull]
      exact hxHost
    simpa only [affineBasisHull,(physicalBasis M host haffine).interior_convexHull,
      Set.mem_setOf_eq] using hx
  have hs : s=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    by_contra hj
    have hz := coord_eq_zero_on_vertex_face (physicalBasis M host haffine)
      (s : Set (Fin (d+1))) hxface hj
    exact (ne_of_gt (hxpos j)) hz
  have hwhole : (M.T host).cell ∩ (M.T i).cell=(M.T host).cell := by
    rw [hinter,← physicalBasis_face M host haffine s,hs,Finset.coe_univ,Set.image_univ]
    exact physicalBasis_hull M host haffine
  have hnull : volume (M.T host).cell=0 := by
    rw [← hwhole]
    exact M.aeDisjoint hi.symm
  exact (ne_of_gt ((isOpen_interior.measure_pos volume (M.interiorsNonempty host)).trans_le (measure_mono interior_subset))) hnull

section Submesh
variable (M : MappedMesh D) (host : Fin M.n)
  (N : BoundaryFittedMesh (hostOpen M host)) (haffine : M.WholeMapAffine host)
  (P : BoundaryFittedMesh U) (hPN : P.complex ≤ N.complex)

def mixedSubmeshIndex (s : simplicialTopCells P.complex) :
    Fin (mixedMesh M host N haffine).n :=
  mixedInsertedIndex M host N haffine (affineSubmeshTopCell P N hPN s)

theorem mixedSubmesh_cell (s : simplicialTopCells P.complex) :
    ((mixedMesh M host N haffine).T (mixedSubmeshIndex M host N haffine P hPN s)).cell=
      simplicialTopCellHull P.complex s := by
  simp only [mixedSubmeshIndex,mixedInserted_cell,identitySimplexCell,
    affineSubmeshTopCell_hull]

theorem mixedSubmesh_affine (s : simplicialTopCells P.complex) :
    (mixedMesh M host N haffine).WholeMapAffine (mixedSubmeshIndex M host N haffine P hPN s) :=
  mixedInserted_affine M host N haffine (affineSubmeshTopCell P N hPN s)

include hPN in
/-- The whole-cell/exterior dichotomy is proved for the constructed mesh;
it is not an assumption about the desired global output. -/
theorem mixedSubmesh_dichotomy (hface : M.FaceToFace) (hUHost : U ≤ hostOpen M host)
    (j : Fin (mixedMesh M host N haffine).n) :
    (∃ s : simplicialTopCells P.complex,
      ((mixedMesh M host N haffine).T j).cell=simplicialTopCellHull P.complex s ∧
        (mixedMesh M host N haffine).WholeMapAffine j) ∨
      Disjoint ((mixedMesh M host N haffine).T j).cell (U : Set (E d)) := by
  rcases mixedIndex_cases M host N haffine j with ⟨i,hi,rfl⟩ | ⟨t,rfl⟩
  · apply Or.inr
    rw [mixedExterior_cell]
    exact Set.disjoint_left.mpr (fun _ hxi hxU =>
      Set.disjoint_left.mp (exterior_disjoint_hostOpen M host haffine hface i hi) hxi (hUHost hxU))
  · rcases affineSubmesh_globalCell_dichotomy P N hPN t with ⟨s,hs⟩ | hmiss
    · exact Or.inl ⟨s,by simpa only [mixedInserted_cell,identitySimplexCell] using hs,
        mixedInserted_affine M host N haffine t⟩
    · exact Or.inr (by simpa only [mixedInserted_cell,identitySimplexCell] using hmiss)

end Submesh
end RitzPk.Completion.Public.AvailableHost

namespace RitzPk.Completion.EnclosedSeed.AvailableHostFilling
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open Public.AvailableHost
open scoped Classical Distributions ENNReal

variable {n k : ℕ} {S : EnclosedSeed (n+1) k} {hk : 0<k} {I : S.CanonicalInputs hk}
  {D : TopologicalSpace.Opens (E (n+1))} {M : MappedMesh D} {host : Fin M.n}
  {haffine : M.WholeMapAffine host} {center : E (n+1)} {ρ a b κ : ℝ}
  {hρ : 0<ρ} {N : ℕ} {hH : 0<Metric.diam (M.T host).cell}
  (F : S.AvailableHostFilling hk I M host haffine center ρ a b κ hρ N hH)

/-- The actual surrounding mixed mesh for this same host and generation. -/
def mappedMesh (J : ℕ) : MappedMesh D := mixedMesh M host (F.mesh J) haffine

def mappedPositiveCertificate (hface : M.FaceToFace) (hd : 2≤n+1) (J : ℕ) :
    PositiveStageCertificate ((F.mappedMesh J).pkStage k)
      (hostOpen M host : Set (E (n+1))) (I.signal*I.growth^J) I.reaction :=
  mappedCanonical_placedCertificate hd (I.input J) (F.convexCover J)
    F.placement F.scale_pos (F.mappedMesh J)
    (F.placed_open_inside.trans (hostOpen_inside M host))
    (mixedSubmeshIndex M host (F.mesh J) haffine
      (affinePlacedMesh (I.input J).mesh F.placement F.scale_pos) (F.placed_complex_le J))
    (mixedSubmesh_cell M host (F.mesh J) haffine
      (affinePlacedMesh (I.input J).mesh F.placement F.scale_pos) (F.placed_complex_le J))
    (mixedSubmesh_affine M host (F.mesh J) haffine
      (affinePlacedMesh (I.input J).mesh F.placement F.scale_pos) (F.placed_complex_le J))
    (mixedSubmesh_dichotomy M host (F.mesh J) haffine
      (affinePlacedMesh (I.input J).mesh F.placement F.scale_pos) (F.placed_complex_le J)
      hface F.placed_open_inside)
    (hostOpen M host : Set (E (n+1))) (F.source_inside J) (I.positive J)

/-- The original signed normalization changes only the actual dual,
inside the full trial space of this actual mixed surrounding mesh. -/
def mappedCertificate (hface : M.FaceToFace) (hd : 2≤n+1) (J : ℕ) :
    SignedStageCertificate ((F.mappedMesh J).pkStage k)
      (hostOpen M host : Set (E (n+1))) ((I.signal/I.reaction)*I.growth^J) 1 where
  input := (F.mappedPositiveCertificate hface hd J).input
  support := (F.mappedPositiveCertificate hface hd J).support
  unit := (F.mappedPositiveCertificate hface hd J).unit
  dual := I.reaction⁻¹ • (F.mappedPositiveCertificate hface hd J).dual
  signal_bound := by
    change _ ≤ |H01_dirichlet D (H01_test _ (F.mappedPositiveCertificate hface hd J).input)
      (I.reaction⁻¹ • ((F.mappedPositiveCertificate hface hd J).dual.val : H01 D))|
    rw [show H01_dirichlet D (H01_test _ (F.mappedPositiveCertificate hface hd J).input)
        (I.reaction⁻¹ • ((F.mappedPositiveCertificate hface hd J).dual.val : H01 D)) =
        I.reaction⁻¹ * H01_dirichlet D
          (H01_test _ (F.mappedPositiveCertificate hface hd J).input)
          (F.mappedPositiveCertificate hface hd J).dual.val by
      erw [H01_dirichlet,map_smul,real_inner_smul_right] <;> rfl,
      abs_mul,abs_of_pos (inv_pos.mpr I.reaction_pos)]
    have h := mul_le_mul_of_nonneg_left (F.mappedPositiveCertificate hface hd J).signal_bound
      (inv_pos.mpr I.reaction_pos).le
    convert! h using 1 <;> simp only [div_eq_mul_inv] <;> ring
  allProbe := by
    intro v
    change |H01_dirichlet D v.val
      (I.reaction⁻¹ • ((F.mappedPositiveCertificate hface hd J).dual.val : H01 D))| ≤ _
    rw [show H01_dirichlet D v.val
        (I.reaction⁻¹ • ((F.mappedPositiveCertificate hface hd J).dual.val : H01 D)) =
        I.reaction⁻¹ * H01_dirichlet D v.val (F.mappedPositiveCertificate hface hd J).dual.val by
      erw [H01_dirichlet,map_smul,real_inner_smul_right] <;> rfl,
      abs_mul,abs_of_pos (inv_pos.mpr I.reaction_pos)]
    have h := mul_le_mul_of_nonneg_left ((F.mappedPositiveCertificate hface hd J).allProbe v)
      (inv_pos.mpr I.reaction_pos).le
    simpa only [← mul_assoc,inv_mul_cancel₀ I.reaction_pos.ne',one_mul] using! h

/-- The global and local inputs are exactly the same physical source.
H01 inclusion changes its domain type but not its actual weak gradient. -/
theorem mappedCertificate_gradient_eq (hface : M.FaceToFace) (hd : 2≤n+1) (J : ℕ) :
    H01_gradient D (H01_test _ (F.mappedCertificate hface hd J).input)=
      H01_gradient (hostOpen M host) (H01_test _ (F.certificate hd J).input) := by
  change H01_gradient D (H01_test _ (affineExtendTest
      (F.placed_open_inside.trans (hostOpen_inside M host))
      (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1)))
        F.placement F.scale_pos.ne' S.geometry.outer (I.input J).w))) =
    H01_gradient (hostOpen M host) (H01_test _ (affineExtendTest F.placed_open_inside
      (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1)))
        F.placement F.scale_pos.ne' S.geometry.outer (I.input J).w)))
  rw [affineExtendTest_gradient,affineExtendTest_gradient]

theorem mappedCertificate_energy_generation (hface : M.FaceToFace) (hd : 2≤n+1) (J : ℕ) :
    let C₀ := I.sourceGradient *
      ‖compactIndicatorL2 (closure (S.geometry.outer : Set (E (n+1))))
        (I.input 0).bounded.isCompact_closure‖
    ‖H01_gradient D (H01_test _ (F.mappedCertificate hface hd J).input)‖^2 ≤
      (ρ^((n+1)-2)*(C₀/I.ratio^(2*I.intercept))^2) *
        (Metric.diam (M.T host).cell)^((n+1)-2) *
        (AffineInsertionScale.energyBase I.ratio I.slope)^J := by
  rw [F.mappedCertificate_gradient_eq hface hd J]
  exact F.certificate_energy_generation hd J

end RitzPk.Completion.EnclosedSeed.AvailableHostFilling
