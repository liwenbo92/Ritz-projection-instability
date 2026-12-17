import RitzPk.Completion.Public.PhysicalStaircase
import RitzPk.Completion.Geometry.MacroOwner
import RitzMain.Geometry.FirstOrderRemainder

/-!
# A smooth representative on each closed facet prism

A fine face is carried into a single original boundary face. Use its
ambient extension there and affine nodal data in the fine coordinates.
The resulting chart agrees on the entire product, even on the creases.
Its ambient derivatives can depend on the owner and the chosen extension.
The constants obtained here are local to the given prism.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzPk.Completion.Geometry
open scoped NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m : ℕ} {u : E d → ℝ} {L : ℝ≥0}
  (F : SurfaceFacet (P := P) Q m)

theorem compact_product : IsCompact F.product := by
  have hc : IsCompact ((Q.mesh m).referenceFace F.i F.s) :=
    (F.s.finite_toSet.image ((Q.mesh m).vertices F.i)).isCompact_convexHull ℝ
  exact hc.prod isCompact_Icc

theorem convex_product : Convex ℝ F.product := by
  have hc : Convex ℝ ((Q.mesh m).referenceFace F.i F.s) := convex_convexHull ℝ _
  exact hc.prod (convex_Icc (0 : ℝ) 1)

private theorem smooth_affine {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : E d →ᵃ[ℝ] Y) : ContDiff ℝ 2 (a : E d → Y) := by
  have he : (a : E d → Y) = fun x => a.linear.toContinuousLinearMap x + a 0 := a.decomp
  rw [he]
  exact a.linear.toContinuousLinearMap.contDiff.add contDiff_const

/-- Transfer boundary regularity alone. No derivative of the level
volume parametrization is taken, even at an interior point of the face. -/
theorem face_extension :
    Nonempty (RegularFaceExtension ((Q.mesh m).T F.i)
      ((Q.mesh m).referenceFace F.i F.s) 2) := by
  by_cases hn : ((Q.mesh m).referenceFace F.i F.s).Nonempty
  · obtain ⟨i,s,hs,A,hA,ha⟩ := Q.macro_owner m F.i F.s F.side hn
    let e := Q.initial.boundaryRegular i s hs
    have hA₂ := smooth_affine A
    refine ⟨{
      map := e.map ∘ A
      neighborhood := A ⁻¹' e.neighborhood
      neighborhood_open := e.neighborhood_open.preimage hA₂.continuous
      contains := fun _ hx => e.contains (hA hx)
      regular := e.regular.comp hA₂.contDiffOn (fun _ hx => hx)
      agrees := ?_ }⟩
    intro x hx
    exact (e.agrees (hA hx)).trans (ha hx)
  · exact ⟨{
      map := fun _ => 0
      neighborhood := univ
      neighborhood_open := isOpen_univ
      contains := subset_univ _
      regular := contDiffOn_const
      agrees := fun x hx => (hn ⟨x,hx⟩).elim }⟩

/-- The formula for the height is required only on this face. The time
coordinate of the extension is the product of two affine factors.
The final open set also enforces membership in the smooth flow region. -/
theorem smooth_extension_of_affine (j : Fin (2^m)) (H : P.ShortHeight u L)
    (a : E d →ᵃ[ℝ] ℝ)
    (ha : ∀ x ∈ (Q.mesh m).referenceFace F.i F.s, u (((Q.mesh m).T F.i).forward x) = a x) :
    ∃ g : E d × ℝ → E d, ∃ V : Set (E d × ℝ), IsOpen V ∧ F.product ⊆ V ∧
      ContDiffOn ℝ 2 g V ∧ EqOn g (F.chart u j) F.product := by
  obtain ⟨e⟩ := F.face_extension
  let U : Set (E d × ℝ) := Prod.fst ⁻¹' e.neighborhood
  have hu : IsOpen U := e.neighborhood_open.preimage continuous_fst
  let b : E d × ℝ → E d := fun x => e.map x.1
  let t : E d × ℝ → ℝ := fun x => (dyadicTime m j.val + x.2 * heightScale m) * a x.1
  let A : E d × ℝ → E d × ℝ := fun x => (b x,t x)
  have he : ContDiffOn ℝ 2 e.map e.neighborhood := by simpa using e.regular
  have hb : ContDiffOn ℝ 2 b U := he.comp contDiffOn_fst (fun _ hx => hx)
  have hf : ContDiff ℝ 2 (fun x : E d × ℝ => x.1) :=
    (ContinuousLinearMap.fst ℝ (E d) ℝ).contDiff
  have hs : ContDiff ℝ 2 (fun x : E d × ℝ => x.2) :=
    (ContinuousLinearMap.snd ℝ (E d) ℝ).contDiff
  have hτ : ContDiff ℝ 2 (fun x : E d × ℝ => dyadicTime m j.val + x.2 * heightScale m) :=
    contDiff_const.add (hs.mul contDiff_const)
  have ht : ContDiff ℝ 2 t := hτ.mul ((smooth_affine a).comp hf)
  have hA : ContDiffOn ℝ 2 A U := hb.prodMk ht.contDiffOn
  have hpoint {x : E d × ℝ} (hx : x ∈ F.product) :
      A x = ((F.place j x).1,(F.place j x).2 * u (F.place j x).1) := by
    change (e.map x.1,(dyadicTime m j.val + x.2 * heightScale m) * a x.1) =
      (((Q.mesh m).T F.i).forward x.1,
        (dyadicTime m j.val + x.2 * heightScale m) * u (((Q.mesh m).T F.i).forward x.1))
    rw [e.agrees hx.1,ha x.1 hx.1]
  let V := U ∩ A ⁻¹' P.smoothNeighborhood
  have hv : IsOpen V :=
    hA.continuousOn.isOpen_inter_preimage hu P.smoothNeighborhood_open
  have hsub : F.product ⊆ V := by
    intro x hx
    refine ⟨e.contains hx.1,?_⟩
    change A x ∈ P.smoothNeighborhood
    rw [hpoint hx]
    have hw := P.normalized_layer_subset m j (F.layer j hx)
    obtain ⟨hlo,hhi⟩ := H.normalized_times hw
    exact P.smoothNeighborhood_contains (P.strip_subset_tube
      ⟨hw.1,hlo,hhi.trans (H.range _ hw.1).2⟩)
  have hflow : ContDiffOn ℝ 2 P.flow P.smoothNeighborhood := P.smooth.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  refine ⟨P.flow ∘ A,V,hv,hsub,hflow.comp (hA.mono inter_subset_left) (fun _ hx => hx.2),?_⟩
  intro x hx
  exact congrArg P.flow (hpoint hx)

/-- An open-neighborhood representative for the shifted nodal height.
The shift is subtracted from the affine height before multiplying by
normalized time. In particular, the original bottom remains fixed. -/
theorem smooth_extension (j : Fin (2^m)) (shift : ℝ)
    (H : P.ShortHeight (fun x => Q.nodal m P.height x - shift) L) :
    ∃ g : E d × ℝ → E d, ∃ V : Set (E d × ℝ), IsOpen V ∧ F.product ⊆ V ∧
      ContDiffOn ℝ 2 g V ∧
      EqOn g (F.chart (fun x => Q.nodal m P.height x - shift) j) F.product := by
  obtain ⟨a,ha⟩ := (Q.affine m P.height).2 F.i F.s F.card F.side
  refine F.smooth_extension_of_affine j H (a - AffineMap.const ℝ (E d) shift) ?_
  intro x hx
  exact congrArg (fun r : ℝ => r - shift) (ha x hx)

/-- The derivative belongs to the smooth representative. The two chart
values in the Taylor estimate are the actual values used for the cells. -/
theorem chart_remainder (j : Fin (2^m)) (shift : ℝ)
    (H : P.ShortHeight (fun x => Q.nodal m P.height x - shift) L) :
    let f := F.chart (fun x => Q.nodal m P.height x - shift) j
    ∃ g : E d × ℝ → E d, ∃ K : ℝ≥0, EqOn g f F.product ∧
      (∀ x ∈ F.product, ContDiffAt ℝ 2 g x) ∧
      LipschitzOnWith K (fderiv ℝ g) F.product ∧
      ∀ x ∈ F.product, ∀ y ∈ F.product,
        ‖f y - f x - (fderiv ℝ g x) (y-x)‖ ≤ (K : ℝ) * ‖y-x‖^2 := by
  obtain ⟨g,V,hV,hsub,hg,he⟩ := F.smooth_extension j shift H
  obtain ⟨K,hK,hrem⟩ := exists_lipschitz_fderiv_and_quadratic_remainder
    hV F.compact_product F.convex_product hsub hg
  refine ⟨g,K,he,fun x hx => hg.contDiffAt (hV.mem_nhds (hsub hx)),hK,?_⟩
  intro x hx y hy
  have hr := hrem x hx y hy
  rw [he hy,he hx] at hr
  exact hr

/-- Pull back by a d-dimensional affine parametrization of a closed
simplex inside the prism. The curvature bound is finite on this simplex
and may depend on the parametrization, facet, level, layer and shift. -/
theorem simplex_extension (j : Fin (2^m)) (shift : ℝ)
    (H : P.ShortHeight (fun x => Q.nodal m P.height x - shift) L)
    {S : Set (E d)} (hc : IsCompact S) (hv : Convex ℝ S)
    (A : E d →ᵃ[ℝ] (E d × ℝ)) (ha : MapsTo A S F.product) :
    ∃ g : E d → E d, ∃ V : Set (E d), ∃ K : ℝ≥0,
      IsOpen V ∧ S ⊆ V ∧ ContDiffOn ℝ 2 g V ∧
      EqOn g (F.chart (fun x => Q.nodal m P.height x - shift) j ∘ A) S ∧
      LipschitzOnWith K (fderiv ℝ g) S ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖g y - g x - (fderiv ℝ g x) (y-x)‖ ≤ (K : ℝ) * ‖y-x‖^2 := by
  obtain ⟨g,V,hV,hsub,hg,he⟩ := F.smooth_extension j shift H
  have hA := smooth_affine A
  have hopen : IsOpen (A ⁻¹' V) := hV.preimage hA.continuous
  have hS : S ⊆ A ⁻¹' V := fun _ hx => hsub (ha hx)
  have hreg : ContDiffOn ℝ 2 (g ∘ A) (A ⁻¹' V) :=
    hg.comp hA.contDiffOn (fun _ hx => hx)
  obtain ⟨K,hK,hr⟩ := exists_lipschitz_fderiv_and_quadratic_remainder hopen hc hv hS hreg
  exact ⟨g ∘ A,A ⁻¹' V,K,hopen,hS,hreg,fun _ hx => he (ha hx),hK,hr⟩

end RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
