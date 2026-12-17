import RitzPk.LocalDefectQualitative
import RitzPk.LocalDefectOptimization

/-! A coordinate gradient estimate on interior compact sets, uniform over
the smooth cutoff coordinates, full nodal interpolants and competitors on
every sufficiently late mesh of the given sequence. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Completion Completion.CoordinateNecessity Completion.Public
open Completion.CompatibleNodal Completion.InverseNeighbor
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A fixed compact plateau is chosen before all constants. The estimate
allows an exact error or any larger nonnegative value, including zero.
All derivatives and integration sets are the actual physical ones. -/
theorem quantitative (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (B : ℕ → FixedRealization Ω)
    (fine : Fine B) (reference : ReferenceGeometry B)
    (inverse : InverseControl B) (neighbors : NeighborControl B)
    (K U : Set (E d)) (hK : IsCompact K) (hU : IsCompact U)
    (hUΩ : U ⊆ (Ω : Set (E d))) (hKU : K ⊆ interior U) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop,
      ∀ (I : CompleteNodalInterpolation (B j).mesh k) (φ : Fin d → TestFunction Ω ℝ ⊤),
        (∀ a, EqOn (φ a : E d → ℝ) (fun x => x a) U) →
        ∀ (u : Fin d → ((B j).mesh.pkStage k).V) (η : ℝ), gradientError (B j).mesh k φ u ≤ η →
          I.coordinateDefectSquared K ≤ ENNReal.ofReal (A*(η^(4/((d:ℝ)+2)) + η^2)) := by
  obtain ⟨r,R,hr,hR,href⟩ := reference
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_cthickening_subset_open isOpen_interior hKU
  obtain ⟨L,hL,hInverse⟩ := inverse U hU hUΩ
  obtain ⟨Q,hQ,hNear⟩ := neighbors U hU hUΩ
  obtain ⟨C,N,hC,hN,hsum⟩ := exists_sum_bound hd k (by omega) hr hR hL hQ
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hV : 0 ≤ volume.real U := ENNReal.toReal_nonneg
  refine ⟨(d:ℝ)^2*C*volume.real U + (d:ℝ)*C*N,by positivity,?_⟩
  filter_upwards [fine.eventually (gt_mem_nhds (half_pos hδ)),hInverse,hNear]
    with j hj hInvj hNearj
  have hwhole : ∀ t, (((B j).mesh.T t).cell ∩ K).Nonempty → star (B j).mesh t ⊆ U :=
    fun t ht => (star_subset_cthickening (B j).mesh hj.le t ht).trans (hδU.trans interior_subset)
  have hKsub : K ⊆ U := hKU.trans interior_subset
  have hsizeK : ∀ t,(((B j).mesh.T t).cell∩K).Nonempty →
      ∀ i,VertexNeighbors (B j).mesh t i →
        diam ((B j).mesh.T t).cell/Q≤diam ((B j).mesh.T i).cell ∧
        diam ((B j).mesh.T i).cell≤Q*diam ((B j).mesh.T t).cell := by
    intro t ht i hi
    obtain ⟨x,hxt,hxK⟩ := ht
    exact hNearj t i ⟨x,hxt,hKsub hxK⟩ hi
  have hInvK : ∀ t,(((B j).mesh.T t).cell∩K).Nonempty →
      ∀ i,VertexNeighbors (B j).mesh t i →
        ∀ᵐ x ∂volume.restrict (((B j).mesh.T i).cell),
          diam ((B j).mesh.T i).cell*
            ‖fderiv ℝ ((B j).mesh.T i).inverse x‖≤L := by
    intro t ht i hi
    let a : Fin (d+1) := ⟨0,Nat.zero_lt_succ d⟩
    have hx := physicalVertex_mem (B j).mesh i a
    exact hInvj i ⟨physicalVertex (B j).mesh i a,hx,
      hwhole t ht (cell_subset_star (B j).mesh hi hx)⟩
  intro I φ hφ u η hη
  rw [I.coordinateDefectSquared_eq_cost (by omega)]
  exact sum_optimized (B j).mesh k φ u hC hN hU
    (fun τ hτ hτ1 => hsum τ hτ hτ1 Ω (B j) K U hUΩ hwhole (href j) hsizeK hInvK φ hφ u) hη

/-- A compactly supported smooth cutoff for each coordinate, fixed before
the mesh index. The plateau is an actual neighborhood of `K`. -/
theorem cutoff_plateau (Ω : TopologicalSpace.Opens (E d)) (K : Set (E d))
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∃ U : Set (E d), IsCompact U ∧ U ⊆ (Ω : Set (E d)) ∧ K ⊆ interior U ∧
      ∃ φ : Fin d → TestFunction Ω ℝ ⊤,
        ∀ a, EqOn (φ a : E d → ℝ) (fun x => x a) U := by
  obtain ⟨a,ha,hinside⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨b,hb,hcompact⟩ := hK.exists_isCompact_cthickening
  let δ := min a b
  have hδ : 0 < δ := lt_min ha hb
  let U := cthickening δ K
  have hU : IsCompact U := hcompact.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right _ _) _)
  have hUΩ : U ⊆ (Ω : Set (E d)) := (cthickening_mono (min_le_left _ _) _).trans hinside
  have hKU : K ⊆ interior U :=
    (self_subset_thickening hδ _).trans (thickening_subset_interior_cthickening _ _)
  obtain ⟨_,_,W,_,_,hUW,φ,hφ,_⟩ := exists_cutoff_coordinate_buffer Ω U hU hUΩ
  exact ⟨U,hU,hUΩ,hKU,φ,fun i => (hφ i).mono hUW⟩

/-- For every compact interior target, one common smooth vector of
cutoff coordinates suffices. These competitors need no convergence
assumption or chosen subsequence. -/
theorem quantitative_cutoff (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (B : ℕ → FixedRealization Ω)
    (fine : Fine B) (reference : ReferenceGeometry B)
    (inverse : InverseControl B) (neighbors : NeighborControl B)
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∃ U : Set (E d), IsCompact U ∧ U ⊆ (Ω : Set (E d)) ∧ K ⊆ interior U ∧
      ∃ φ : Fin d → TestFunction Ω ℝ ⊤, (∀ a, EqOn (φ a : E d → ℝ) (fun x => x a) U) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ (I : CompleteNodalInterpolation (B j).mesh k)
        (u : Fin d → ((B j).mesh.pkStage k).V) (η : ℝ), gradientError (B j).mesh k φ u ≤ η →
          I.coordinateDefectSquared K ≤ ENNReal.ofReal (A*(η^(4/((d:ℝ)+2)) + η^2)) := by
  obtain ⟨U,hU,hUΩ,hKU,φ,hφ⟩ := cutoff_plateau Ω K hK hKΩ
  obtain ⟨A,hA,hbound⟩ := quantitative hd k hk B fine reference inverse neighbors K U hK hU hUΩ hKU
  refine ⟨U,hU,hUΩ,hKU,φ,hφ,A,hA,?_⟩
  filter_upwards [hbound] with j hj
  exact fun I => hj I φ hφ

end RitzPk.LocalDefect
