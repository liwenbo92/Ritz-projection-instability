import RitzPk.FitV8Cutoff
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Completion.Geometry Completion.Geometry.Chamber
open Completion.Geometry.Transition (Mesh Cell)
open Set Metric
open scoped NNReal Classical
variable {d a b : ℕ} {K : Mesh d} {s t : Finset (Point d)}

open Filter
open scoped Topology
open Transition (cell_subset box)

structure Subdivision (a b : ℕ) (M : ℝ) (L : Mesh d) : Prop where
  space : L.space = P d
  finite : L.faces.Finite
  pure : ∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = d+1
  boundary : restrictComplex L (frontier (P d)) =
    restrictComplex (orderedGridReferenceComplex (2^b) (by positivity)) (frontier (P d))
  sites : ∀ r ≤ 2, ∃ s ∈ L.faces, s.card = d+1 ∧ hull s = target d a r
  bounds : Bound a b M L

theorem deform_sites (h : Large d (2^a)) (hz : 20*dyadic a ≤ 1/((d:ℝ)+1))
    (H : Filling a b K) {g : Point d → Point d}
    (hg : LipschitzWith (1/2) g) (hc : OnCells K g)
    {R : ℝ} (hr : 4*dyadic a ≤ R)
    (hp : ∀ s ∈ K.faces, hull s ⊆ closedBall p R → ∀ x ∈ hull s, g x = shift d a)
    (r : ℕ) (hr' : r ≤ 2) :
    ∃ s ∈ (deform hg hc).faces, s.card = d+1 ∧ hull s = target d a r := by
  let s := basisCellVertices (gridCell h r hr')
  obtain ⟨hd,hx⟩ := deep h r hr' hz
  have hs : s ∈ K.faces := H.deep _ hd (Equiv.refl _)
  have hb : hull s ⊆ closedBall p R := by
    unfold s hull
    rw [coe_basisCellVertices]
    exact fun x ht => mem_closedBall.mpr ((hx x (cell_subset _ _ ht)).trans hr)
  refine ⟨s.image (move g),⟨s,hs,rfl⟩,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (move_inj hg)]
    letI : DecidableEq (Point d) := fun a b => Classical.propDecidable (a = b)
    unfold s basisCellVertices
    exact (Finset.card_image_of_injective _ (gridCell h r hr').ind.injective).trans
      (Finset.card_univ.trans (Fintype.card_fin _))
  · rw [(hc.image hs).1]
    have he : EqOn (move g) (fun x => x + shift d a) (hull s) :=
      fun x ht => congrArg (x + ·) (hp s hs hb x ht)
    exact he.image_eq.trans (translated h r hr')

theorem lemma_G1 (d : ℕ) (hd : 0 < d) :
    ∃ (a₀ : ℕ) (M : ℝ), 0 < M ∧ ∀ a b : ℕ, a₀ ≤ a → a ≤ b →
      ∃ L : Mesh d, Subdivision a b M L := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨M,hM,hshape⟩ := initial_shape d
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp isOpen_interior p (center_inside d)
  let R := r/3
  have hR : 0 < R := by unfold R; positivity
  have hsmall (c t : ℝ) (ht : 0 < t) : ∀ᶠ j in atTop, c * dyadic j ≤ t :=
    (dyadic_tendsto_zero.const_mul c).eventually (ge_mem_nhds (by rwa [mul_zero]))
  obtain ⟨N,hN⟩ := all_large d
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and
    ((hsmall 20 (1/((d:ℝ)+1)) (by positivity)).and
    ((hsmall 4 R hR).and ((hsmall (8*M^2) R hR).and (hsmall M R hR)))))
  refine ⟨A,2*M,by positivity,?_⟩
  intro a b ha hab
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hA a ha
  obtain ⟨K,H⟩ := exists_filling d hab
  have hb := hshape a b K H
  obtain ⟨g,hg,hz,hc,hp⟩ := perturb H hb hM hR (by rw [show 3*R = r by unfold R; ring]; exact hi)
    h₃ ((mul_comm _ _).trans_le h₄)
  refine ⟨deform hg hc,?_,H.finite.image _,?_,(deform_rim hg hc hz).trans H.rim,
    deform_sites (hN a h₀) h₁ H hg hc h₂ hp,push_shape hg hc hM hb⟩
  · rw [deform_space,H.space]
    exact move_image hg hz
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨t,ht,hst,hcard⟩ := H.pure hs
    exact ⟨t.image (move g),⟨t,ht,rfl⟩,Finset.image_mono (move g) hst,
      (Finset.card_image_of_injective _ (move_inj hg)).trans hcard⟩

end RitzPk.FitV8.Step
