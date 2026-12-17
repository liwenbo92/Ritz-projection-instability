import RitzPk.Certificates.FacetTransmission
import RitzPk.Seeds.TraceSpectrum

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped Distributions BigOperators
variable {m : ℕ}

@[simp] theorem flatProductCoordinates_normal (x : E (m+1)) :
    (WithLp.ofLp (flatProductCoordinates m x)).2 = x (Fin.last m) := by
  change x (finSumFinEquiv (Sum.inr (0 : Fin 1))) = _
  rfl

namespace FlatFacetChart
variable (C : FlatFacetChart m)

def tangentialProjection (_C : FlatFacetChart m) (x : E (m+1)) : FacetBase m :=
  (WithLp.ofLp (flatProductCoordinates m x)).1

theorem tangentialProjection_continuous : Continuous C.tangentialProjection :=
  continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 (FacetBase m) ℝ).comp
    (flatProductCoordinates m).continuous)

/-- Recover the exact normal-zero chart used by polynomial Cauchy
continuation, not merely a different plane of the same dimension. -/
theorem rigid_chart_on_plane (x : E (m+1)) (hx : x (Fin.last m) = 0) :
    rigidAffineChart ((flatProductCoordinates m).trans C.orthogonal) C.origin x =
      C.point (C.tangentialProjection x) 0 := by
  simp only [rigidAffineChart_apply,point,LinearIsometryEquiv.trans_apply]
  congr 2
  apply (WithLp.linearEquiv 2 ℝ (FacetBase m × ℝ)).injective
  exact Prod.ext rfl ((flatProductCoordinates_normal x).trans hx)

/-- An actual pair of physical polynomial cells is identical once its
open interior facet slab has been isolated. -/
theorem harmonic_cell_eq_of_two_sided_chart {ι : Type*} [Fintype ι]
    {degree : ι → ℕ} {cells : ι → Set (E (m+1))}
    (Ω : TopologicalSpace.Opens (E (m+1))) (U : TopologicalSpace.Opens (FacetBase m))
    (hne : (U : Set (FacetBase m)).Nonempty)
    (p : matchedLocalPk degree cells) (i j : ι) (hij : i ≠ j)
    (hmeas : ∀ s, MeasurableSet (cells s))
    (hdisj : Pairwise (fun s t => AEDisjoint volume (cells s) (cells t)))
    {δ : ℝ} (hδ : 0 < δ)
    (hminus : C.cylinder (U : Set (FacetBase m)) (-δ) 0 ⊆ cells i)
    (hplus : C.cylinder (U : Set (FacetBase m)) 0 δ ⊆ cells j)
    (hopen : C.cylinder (U : Set (FacetBase m)) (-δ) δ ⊆ (Ω : Set (E (m+1))))
    (hLi : polynomialLaplacian (p.val i).val = 0)
    (hLj : polynomialLaplacian (p.val j).val = 0)
    (htest : ∀ φ : TestFunction Ω ℝ ⊤, smoothMatchedPair (φ : E (m+1) → ℝ) p = 0) :
    (p.val i).val = (p.val j).val := by
  have hn := C.normal_jump_zero_of_matched_tests Ω U p i j hij hmeas hdisj hδ
    hminus hplus hopen hLi hLj htest
  let V : Set (E (m+1)) := C.tangentialProjection ⁻¹' (U : Set (FacetBase m))
  have hV : IsOpen V := U.isOpen.preimage C.tangentialProjection_continuous
  have hVne : ∃ x ∈ V, x (Fin.last m) = 0 := by
    obtain ⟨y,hy⟩ := hne
    let x := (flatProductCoordinates m).symm (WithLp.toLp 2 (y,(0:ℝ)))
    have hx : flatProductCoordinates m x = WithLp.toLp 2 (y,(0:ℝ)) :=
      (flatProductCoordinates m).apply_symm_apply _
    refine ⟨x,?_,?_⟩
    · change C.tangentialProjection x ∈ U
      simpa [tangentialProjection,hx] using hy
    · rw [← flatProductCoordinates_normal x,hx]
  apply harmonic_polynomials_eq_of_cauchy_in_rigid_chart
    ((flatProductCoordinates m).trans C.orthogonal) C.origin (Fin.last m)
    (p.val i).property (p.val j).property hLi hLj hV hVne
  · intro x hx hnormal
    rw [C.rigid_chart_on_plane x hnormal]
    have hy : C.tangentialProjection x ∈ U := hx
    apply p.property i j
    · exact hminus ⟨(C.tangentialProjection x,0),⟨hy,by simp [hδ.le]⟩,rfl⟩
    · exact hplus ⟨(C.tangentialProjection x,0),⟨hy,by simp [hδ.le]⟩,rfl⟩
  · intro x hx hnormal
    rw [C.rigid_chart_on_plane x hnormal]
    have hn' : ((flatProductCoordinates m).trans C.orthogonal)
        (EuclideanSpace.basisFun (Fin (m+1)) ℝ (Fin.last m)) = C.normal := C.basis_last
    rw [hn']
    exact hn _ hx
end FlatFacetChart

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry (m+1)) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)

include g in
/-- All-test annihilation implies a global harmonic representative when
the literal frame has an interior-facet connected graph. -/
theorem global_harmonic_of_all_tests_on_connected_facets
    (p : G.Fields k)
    (hconn : ∀ i j : G.Cell, Relation.ReflTransGen (InteriorFacetLink G.frame G.cells) i j)
    (htest : ∀ φ : TestFunction G.frame ℝ ⊤, smoothMatchedPair (φ : E (m+1) → ℝ) p = 0) :
    ∃ q : totalDegreeSpace (m+1) k, polynomialLaplacian q.val = 0 ∧
      ∀ s : G.Cell, (p.val s).val = q.val := by
  have hL := G.frame_cell_harmonic_of_all_smooth_tests k p htest
  have hfacet (i j : G.Cell) (h : InteriorFacetLink G.frame G.cells i j) : (p.val i).val = (p.val j).val := by
    obtain ⟨hij,C,U,δ,hne,hδ,hm,hp,ho⟩ := h
    exact C.harmonic_cell_eq_of_two_sided_chart G.frame U hne p i j hij
      (simplicialTopCellHull_measurableSet G.frameMesh.complex)
      (boundaryFittedTopCells_aeDisjoint G.frameMesh) hδ hm hp ho (hL i) (hL j) htest
  let i := g.rootCell g.anchor
  exact ⟨p.val i,hL i,fields_eq_along_connected_facets p _ hconn hfacet i⟩

variable (S : (G.meshResponseFrame g k hk).FixedResponse)

/-- H §5.1 analytic producer with exactly the remaining geometric
full-facet graph premise. No separately assumed nonzero observation. -/
theorem expanding_pair_detector_on_connected_facets (hd : 2 ≤ m+1)
    (hconn : ∀ i j : G.Cell, Relation.ReflTransGen (InteriorFacetLink G.frame G.cells) i j)
    (β : Fin G.count → ℝ)
    (hgate : ∑ i, (G.child i).ratio^((m+1)-2)*|β i| * (G.child i).ratio ≤ 1)
    (P : ExpandingPair (childSum ((G.meshResponseFrame g k hk).transfer S)
      (fun i => (G.meshResponseFrame g k hk).weight i*β i))) :
    ∃ ψ : TestFunction G.parent ℝ ⊤,
      tsupport (ψ : E (m+1) → ℝ) ⊆ (G.frame : Set (E (m+1))) ∧
      (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧ (∃ z, ψ z = 1) ∧
      0 < (G.frameObservation g k hk S ψ P.x)^2+(G.frameObservation g k hk S ψ P.y)^2 := by
  have hn : ∃ φ : TestFunction G.frame ℝ ⊤, G.frameTestPairLinear g k hk S P.x P.y φ ≠ 0 := by
    by_contra! h
    have hx : ∀ φ : TestFunction G.frame ℝ ⊤, smoothMatchedPair (φ : E (m+1) → ℝ)
        (G.stationaryFrameLinear g k hk S P.x) = 0 := fun φ => congrArg Prod.fst (h φ)
    have hy : ∀ φ : TestFunction G.frame ℝ ⊤, smoothMatchedPair (φ : E (m+1) → ℝ)
        (G.stationaryFrameLinear g k hk S P.y) = 0 := fun φ => congrArg Prod.snd (h φ)
    obtain ⟨p,hLp,hpx⟩ := G.global_harmonic_of_all_tests_on_connected_facets g k
      (G.stationaryFrameLinear g k hk S P.x) hconn hx
    obtain ⟨q,hLq,hqy⟩ := G.global_harmonic_of_all_tests_on_connected_facets g k
      (G.stationaryFrameLinear g k hk S P.y) hconn hy
    exact G.stationary_expanding_pair_not_global_harmonic g k hk S hd β hgate P
      p.property q.property hLp hLq hpx hqy
  obtain ⟨φ,hφ⟩ := hn
  exact G.normalized_frame_detector_of_observation g k hk S P.x P.y φ hφ

theorem observed_pair_of_frozenSeed_on_connected_facets (hd : 2 ≤ m+1)
    (hconn : ∀ i j : G.Cell, Relation.ReflTransGen (InteriorFacetLink G.frame G.cells) i j)
    (P : G.FrozenSeed g k) :
    ∃ Q : ExpandingPair (childSum ((G.meshResponseFrame g k hk).transfer
      (G.meshResponseFrame g k hk).stationaryResponse)
      (fun i => (G.meshResponseFrame g k hk).weight i*P.β i)),
      ∃ ψ : TestFunction G.parent ℝ ⊤,
        tsupport (ψ : E (m+1) → ℝ) ⊆ (G.frame : Set (E (m+1))) ∧
        (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧ (∃ z, ψ z = 1) ∧
        0 < (G.frameObservation g k hk (G.meshResponseFrame g k hk).stationaryResponse ψ Q.x)^2+
          (G.frameObservation g k hk (G.meshResponseFrame g k hk).stationaryResponse ψ Q.y)^2 := by
  obtain ⟨Q⟩ := G.mesh_expanding_of_frozenSeed g k hk P
  exact ⟨Q,G.expanding_pair_detector_on_connected_facets g k hk
    (G.meshResponseFrame g k hk).stationaryResponse hd hconn P.β P.derivativeGate Q⟩
end PhysicalFrameGeometry
end RitzPk
