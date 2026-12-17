import RitzPk.Completion.Public.LipschitzR65Carriers
import RitzPk.Completion.Public.LipschitzR65Slope

/-!
# Absolute and relative time on the last macro layer

The time in the final layer of a level-m cut is 1-H_m*x_p.
Raw base-one strips therefore fall in precisely the closed intervals
where the stacked value is a single physical nodal interpolant.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular.Cut
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry FixedFlowHeight QualitativeFlow PersistentReference
open scoped NNReal Classical Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {h : E d → ℝ → ℝ} {K : ℝ}
  (c : Cut P Q m) (b : AffineBasis (Fin (d+1)) ℝ (E d))

local notation "β₀" => FixedGrid.canonicalBasis d
local notation "Δ" => orderedUnitSimplex (Equiv.refl (Fin d))

def point (x : E d) := c.place (nodal b β₀ x)

theorem point_mem {x} (hx : x ∈ affineBasisHull b) :
    c.point b x ∈ P.normalizedCylinder := c.inside (mapped b hx)

theorem macro_mem {x : Fin d → ℝ} (hx : x ∈ Δ) :
    macroReferenceMap b x ∈ affineBasisHull b :=
  (macroReferenceMap_image_orderedUnitSimplex b).subset (mem_image_of_mem _ hx)

theorem end_time (last : c.j.val+1 = 2^m) (x : Fin d → ℝ) :
    (c.point b (macroReferenceMap b x)).2 = 1-heightScale m*x c.pivot := by
  let r := (LinearMap.snd ℝ (E d) ℝ).toAffineMap.comp
    (c.p.param.comp ((nodal b β₀).comp (macroReferenceMap b)))
  have hr : r = AffineMap.const ℝ (Fin d → ℝ) (1:ℝ) -
      (LinearMap.proj (R := ℝ) c.pivot).toAffineMap := by
    apply AffineMap.ext_on (chainBasis (Equiv.refl (Fin d))).tot
    rintro _ ⟨i,rfl⟩
    rw [chainBasis_apply]
    change (c.p.param (nodal b β₀ (macroReferenceMap b (chainVertex (Equiv.refl (Fin d)) i)))).2 =
      1-chainVertex (Equiv.refl (Fin d)) i c.pivot
    rw [macroReferenceMap_chainVertex,nodal_vertex,c.time]
    simp only [chainVertex,Equiv.refl_symm,Equiv.refl_apply]
    split <;> norm_num
  have ht : dyadicTime m c.j.val + heightScale m = 1 := by
    rw [← dyadicTime_step,last,dyadicTime_end]
  have he : r x = 1-x c.pivot := DFunLike.congr_fun hr x
  change dyadicTime m c.j.val + r x * heightScale m = _
  rw [he]
  linarith only [ht]

theorem body_time (inner : c.j.val+1 < 2^m) {x} (hx : x ∈ affineBasisHull b) :
    (c.point b x).2 ∈ Icc 0 (1-heightScale m) := by
  have ht : dyadicTime m (c.j.val+1) + heightScale m ≤ 1 := by
    rw [← dyadicTime_step,← dyadicTime_end m]
    exact (dyadicTime_strict m).monotone inner
  exact ⟨(c.point_mem b hx).2.1,((c.layer (mapped b hx)).2.2).trans (le_sub_iff_add_le.mpr ht)⟩

theorem strip_time (last : c.j.val+1 = 2^m) (j : ℕ)
    (q : OrderedGridCellLabel d (2^(j+1)) (by positivity))
    (hq : (q.val.1 c.pivot).val = 1) {x}
    (hx : x ∈ affineBasisHull (macroGridBases b (2^(j+1)) (by positivity) q)) :
    (c.point b x).2 ∈ Icc (1-heightScale (m+j)) (1-heightScale (m+(j+1))) := by
  obtain ⟨y,_,rfl,hlo,hhi⟩ := local_depth (b := b) q c.pivot hx
  rw [hq,Nat.cast_one] at hlo hhi
  have he : (2:ℝ)^(j+1)*heightScale (j+1) = 1 := by
    rw [heightScale,← mul_pow]
    norm_num
  have h₁ : heightScale (j+1) ≤ y c.pivot :=
    le_of_mul_le_mul_left (he.trans_le hlo) (by positivity)
  have h₂ : y c.pivot ≤ heightScale j := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(j+1) by positivity)
    rw [heightScale_succ] at he
    linarith only [he,hhi]
  have eq (n : ℕ) : heightScale (m+n) = heightScale m * heightScale n := pow_add _ _ _
  rw [c.end_time b last,eq,eq]
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left h₂ (heightScale_pos m).le) _,
    sub_le_sub_left (mul_le_mul_of_nonneg_left h₁ (heightScale_pos m).le) _⟩

theorem depth_on_top (last : c.j.val+1 = 2^m) (T : Tail P Q m 1)
    (H : Reparam P h K) (V : Profile P Q m)
    (hv : ∀ p r, V.time p r = h p (1-heightScale m*r))
    (f : E d → E d) (hf : c.Represents b f) :
    Depth P Q m b (H.home ∘ f) c.pivot := by
  let p := fun x => (c.point b (macroReferenceMap b x)).1
  have hp (x) (hx : x ∈ Δ) := c.point_mem b (macro_mem b hx)
  refine V.depth T b c.pivot p _ (fun x hx => (hp x hx).1) ?_
  intro x hx
  rw [Function.comp_apply,hf (macro_mem b hx)]
  let z := c.point b (macroReferenceMap b x)
  change H.home (P.normalizedFlow P.height (z.1,z.2)) = P.flow (z.1,V.time z.1 (x c.pivot))
  rw [H.eval _ (hp x hx).1 _ (hp x hx).2,hv,show z.2 = _ from c.end_time b last x]

theorem inside_body (inner : c.j.val+1 < 2^m) (T : Tail P Q m 1)
    (H : Reparam P h K) (V : Profile P Q m)
    (hv : ∀ p r, V.time p r = h p (1-heightScale m*r))
    (f : E d → E d) (hf : c.Represents b f) :
    MapsTo (H.home ∘ f) (affineBasisHull b) (slab P Q m 0) := by
  obtain ⟨L,H₀⟩ := T.graph 0
  intro x hx
  let z := c.point b x
  have hz := c.point_mem b hx
  have ht := c.body_time b inner hx
  have h₁ : 1-heightScale m ∈ Icc (0:ℝ) 1 :=
    ⟨ht.1.trans ht.2,sub_le_self _ (heightScale_pos m).le⟩
  have hv' : h z.1 (1-heightScale m) = P.annularHeight Q (m+0) z.1 := by
    have e := V.dyadic z.1 hz.1 0
    rw [hv,show heightScale 0 = 1 by simp [heightScale],mul_one] at e
    exact e
  have hu := (H.mono _ hz.1 hz.2 h₁ ht.2).trans_eq hv'
  rw [Function.comp_apply,hf hx]
  change H.home (P.normalizedFlow P.height (z.1,z.2)) ∈ closure (domain P Q m 0)
  rw [H.eval _ hz.1 _ hz.2,domain,H₀.closure_eq]
  exact Or.inr ⟨(z.1,h z.1 z.2),⟨hz.1,(H.range_time _ hz.1 _ hz.2).1,hu⟩,rfl⟩

/-- On either kind of active region use the same angular projection.
Only the level of the scalar interpolant changes. -/
theorem sloped_of_samples (H : Reparam P h K) (f : E d → E d) (hf : c.Represents b f)
    (R : FixedRealization Ω) (i : Fin R.mesh.n)
    (hsub : (R.mesh.T i).refCell ⊆ affineBasisHull b)
    (he : (R.mesh.T i).forward = f) {a u : ℝ}
    (hs : Samples P R h a u)
    (ht : ∀ x ∈ (R.mesh.T i).refCell, (c.point b x).2 ∈ Icc a u) :
    BodySloped P Q (H.home ∘ f) (R.mesh.T i).refCell := by
  obtain ⟨g,hg⟩ := hs
  let v := c.p.toProjectedMap.foot.comp (nodal b β₀)
  let t := CompatibleNodal.referencePiece R.mesh g i
  have hv : MapsTo v (R.mesh.T i).refCell ((Q.mesh m).referenceFace c.F.i c.F.s) :=
    fun _ hx => (c.p.maps (mapped b (hsub hx))).1
  have eq (x) (hx : x ∈ (R.mesh.T i).refCell) :
      h (c.point b x).1 (c.point b x).2 = t x := by
    rw [hg _ (c.point_mem b (hsub hx)).1 _ (ht x hx)]
    change CompatibleNodal.interpolant R.mesh g (c.chart (nodal b β₀ x)) = t x
    have he' : (R.mesh.T i).forward x = c.chart (nodal b β₀ x) :=
      (congrFun he x).trans (hf (hsub hx))
    rw [← he']
    exact on_raw R g i x hx
  refine body_sloped c.F.i c.F.s c.F.side _ ⟨_,CompatibleNodal.reference_vertex_mem R.mesh i 0⟩
    _ v hv t ?_ ?_
  · intro x hx
    have hz := c.point_mem b (hsub hx)
    rw [← eq x hx]
    have hr := H.range_time _ hz.1 _ hz.2
    exact ⟨hr.1,hr.2.trans (P.heightRange _ hz.1).2⟩
  intro x hx
  have hz := c.point_mem b (hsub hx)
  rw [Function.comp_apply,hf (hsub hx),← eq x hx]
  exact H.eval _ hz.1 _ hz.2

end RitzPk.Completion.Public.Annular.Cut
