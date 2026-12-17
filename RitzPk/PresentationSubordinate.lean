import RitzPk.PresentationHolder
import RitzPk.ResolvedDomainLift
import RitzPk.Polynomial.AffineSubstitution

/-!
# Genuine subordination of whole closed faces

A representative detects both weak signs on the entire simplex. For the
dimension argument, an affine branch of the forward flattening is selected
on all of its labels, including those of boundary points.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open AffineExpressions Completion Completion.Geometry Completion.HighDim.SourceRelative
variable {q g : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}

namespace Data.Flattening

variable (A : B.Flattening) (R : ResolvedDomain A.D A.tests)

theorem subordinate (K : Finset (Finset (Fin N))) (hK : carrier K ⊆ carrier B.facets)
    (s) (hs : s ∈ R.mesh.complex.faces)
    (h : convexHull ℝ (s : Set (E d)) ⊆ val A.P '' carrier K) :
    ∃ σ ∈ K, MapsTo (val A.L) (convexHull ℝ (s : Set (E d))) (face σ) := by
  obtain ⟨x,hx,hrep⟩ := R.representative s hs
  obtain ⟨σ,hσ,hxσ⟩ := mem_iUnion₂.mp (((A.criterion hK x).mp (h hx)).1)
  exact ⟨σ,hσ,fun y hy => A.sign.faces x y (hrep y hy) σ hxσ⟩

theorem facet_label (s) (hs : s ∈ R.mesh.complex.faces)
    (h : convexHull ℝ (s : Set (E d)) ⊆ frontier (A.D : Set (E d))) :
    ∃ σ ∈ B.facets, ∃ a : E d →ᵃ[ℝ] E N, EqOn (val A.L) a (convexHull ℝ (s : Set (E d))) ∧
      MapsTo a (convexHull ℝ (s : Set (E d))) (face σ) := by
  rw [A.frontier_eq] at h
  obtain ⟨σ,hσ,hL⟩ := A.subordinate R B.facets Subset.rfl s hs h
  obtain ⟨a,ha⟩ := A.affine_labels R s hs
  exact ⟨σ,hσ,a,ha,fun x hx => by rw [← ha hx]; exact hL hx⟩

theorem size_le (s) (hs : s ∈ R.mesh.complex.faces)
    (h : convexHull ℝ (s : Set (E d)) ⊆ frontier (A.D : Set (E d)))
    {τ : Finset (Fin N)} (ht : MapsTo (val A.L) (convexHull ℝ (s : Set (E d))) (face τ)) :
    s.card ≤ τ.card := by
  obtain ⟨a,ha⟩ := A.branch _ (R.uniform s hs)
  let V := τ.image (fun j => a (vertex j))
  have hV : convexHull ℝ (V : Set (E d)) = a '' face τ := by
    rw [← face_hull,AffineMap.image_convexHull,image_image]
    simp only [V,Finset.coe_image]
  have hsub : (s : Set (E d)) ⊆ convexHull ℝ (V : Set (E d)) := by
    rw [hV]
    intro x hx
    have hx' := subset_convexHull ℝ (s : Set (E d)) hx
    refine ⟨_,ht hx',?_⟩
    rw [← ha (mem_image_of_mem (val A.L) hx')]
    have he := ((A.frontier_criterion x).mp (h hx')).2
    rwa [A.comp,Function.comp_apply] at he
  exact ((R.mesh.complex.indep hs).card_le_card_of_subset_affineSpan
    (hsub.trans (convexHull_subset_affineSpan _))).trans Finset.card_image_le

theorem proper (J : B.Joins g) (s) (hs : s ∈ R.mesh.complex.faces) (hc : s.card = d) :
    ¬convexHull ℝ (s : Set (E d)) ⊆ val A.P '' carrier J.pieces := by
  intro h
  obtain ⟨τ,hτ,ht⟩ := A.subordinate R J.pieces (J.subset B) s hs h
  obtain ⟨σ,hσ,htσ⟩ := (B.mem_skeleton τ).mp (J.original hτ)
  have hf : convexHull ℝ (s : Set (E d)) ⊆ frontier (A.D : Set (E d)) := by
    rw [A.frontier_eq]
    exact h.trans (image_mono (J.subset B))
  have hle := A.size_le R s hs hf ht
  rw [hc,← B.size σ hσ] at hle
  exact (Finset.card_lt_card htσ).not_ge hle

theorem exact_trace (J : B.Joins g) (s) (hs : s ∈ R.mesh.complex.faces)
    (h : convexHull ℝ (s : Set (E d)) ⊆ val A.P '' carrier J.pieces) (j : Fin d) :
    ∃ p ∈ totalDegreeSpace d g, EqOn (fun x => A.F x j) p (convexHull ℝ (s : Set (E d))) := by
  obtain ⟨τ,hτ,ht⟩ := A.subordinate R J.pieces (J.subset B) s hs h
  obtain ⟨a,ha⟩ := A.affine_labels R s hs
  obtain ⟨p,hp,he⟩ := J.exact τ hτ j
  refine ⟨_,totalDegree_comp_affine hp a,?_⟩
  intro x hx
  have hf : x ∈ frontier (A.D : Set (E d)) := by
    rw [A.frontier_eq]
    exact image_mono (J.subset B) (h hx)
  change A.F x j = p (a x)
  rw [A.on_frontier hf,← ha hx]
  exact he (ht hx)

theorem actual_face (i : Fin (A.realization R).mesh.n) (s : Finset (Fin (d+1))) :
    (A.realization R).mesh.physicalFace i s = A.F '' (A.realization R).mesh.referenceFace i s :=
  ResolvedDomain.lift_physicalFace R.mesh A.nonempty A.F A.image A.lip (A.chart R) i s

theorem agrees (i : Fin (A.realization R).mesh.n) (s : Finset (Fin (d+1))) :
    EqOn ((A.realization R).mesh.T i).forward A.F ((A.realization R).mesh.referenceFace i s) :=
  (CellwiseLift.agrees R.mesh A.nonempty A.F A.image A.lip (A.chart R) i).mono
    (FixedChart.referenceFace_subset (A.realization R).mesh i s)

end Data.Flattening

end RitzPk.Presentation
