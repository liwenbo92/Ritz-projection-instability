import RitzPk.Completion.Public.StaircaseTile
import RitzPk.Completion.Public.FacetFlowExtension
import RitzPk.Completion.Public.FacetAtlas
import RitzPk.Completion.Geometry.SmallAffineChart

/-!
# Uniform second-order budget on the actual staircase pieces

Put the old reference point, time and nodal height in separate slots.
On a normalized simplex all three inputs are affine and oscillate by
O(H). The only nonlinearities are in finitely many fixed smooth maps.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {m : ℕ} {L : ℝ≥0}

def inputCost (Q : SurfaceP1Hierarchy P.proxy) (L : ℝ≥0) : ℝ≥0 :=
  ⟨max Q.macroScale (max 1 ((L:ℝ)*Q.b)), Q.macroScale_pos.le.trans (le_max_left _ _)⟩

private def triple (v : E d →ᵃ[ℝ] E d) (t a : E d →ᵃ[ℝ] ℝ) :
    E d →ᵃ[ℝ] (E d × ℝ × ℝ) where
  toFun x := (v x,t x,a x)
  linear := v.linear.prod (t.linear.prod a.linear)
  map_vadd' x w := Prod.ext (v.map_vadd x w) (Prod.ext (t.map_vadd x w) (a.map_vadd x w))

theorem atlas_coordinates (F : SurfaceFacet (P := P) Q m)
    (j : Fin (2^m)) (p : F.Idx) (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (shift : ℝ) (H : P.ShortHeight (fun x => Q.nodal m P.height x - shift) L) :
    ∃ z : Q.Flag, ∃ T : E d →ᵃ[ℝ] (E d × ℝ × ℝ),
      MapsTo T (convexHull ℝ (range b)) (P.atlasBox Q z) ∧
      (∀ x ∈ convexHull ℝ (range b), ∀ y ∈ convexHull ℝ (range b),
        dist (T x) (T y) ≤ (inputCost Q L:ℝ)*heightScale m) ∧
      EqOn (P.atlasMap Q z ∘ T)
        (F.chart (fun x => Q.nodal m P.height x - shift) j ∘ F.param p b)
        (convexHull ℝ (range b)) := by
  let u := fun x => Q.nodal m P.height x - shift
  let D := (Q.mesh m).referenceFace F.i F.s
  let S := convexHull ℝ (range b)
  let g := ((Q.mesh m).T F.i).forward
  let v := (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp (F.param p b)
  let w := (LinearMap.snd ℝ (E d) ℝ).toAffineMap.comp (F.param p b)
  let t := AffineMap.const ℝ (E d) (dyadicTime m j.val) + (heightScale m) • w
  have hv {x : E d} (hx : x ∈ S) : v x ∈ D := (F.param_mem p b hx).1
  have hw {x : E d} (hx : x ∈ S) : w x ∈ Icc (0:ℝ) 1 := (F.param_mem p b hx).2
  have ht (x : E d) : t x = (F.place j (F.param p b x)).2 := by
    change dyadicTime m j.val + heightScale m * (F.param p b x).2 =
      dyadicTime m j.val + (F.param p b x).2 * heightScale m
    rw [mul_comm (heightScale m)]
  have hside {x : E d} (hx : x ∈ S) : g (v x) ∈ frontier (P.proxy : Set (E d)) :=
    F.side ⟨v x,hv hx,rfl⟩
  have hn : D.Nonempty :=
    ⟨v (b 0),hv (subset_convexHull ℝ _ (mem_range_self _))⟩
  obtain ⟨i,s,hside₀,A,hA,hg⟩ := Q.macro_owner m F.i F.s F.side hn
  let z : Q.Flag := ⟨(i,s),hside₀⟩
  obtain ⟨a₀,ha₀⟩ := (Q.affine m P.height).2 F.i F.s F.card F.side
  let a := (a₀ - AffineMap.const ℝ (E d) shift).comp v
  have ha {x : E d} (hx : x ∈ S) : a x = u (g (v x)) :=
    congrArg (fun r : ℝ => r - shift) (ha₀ _ (hv hx)).symm
  let T := triple (A.comp v) t a
  refine ⟨z,T,?_,?_,?_⟩
  · intro x hx
    refine ⟨hA (hv hx),?_,?_⟩
    · change t x ∈ Icc (0:ℝ) 1
      rw [ht]
      exact (P.normalized_layer_subset m j (F.layer j (F.param_mem p b hx))).2
    · change a x ∈ Icc (P.lower/2) P.upper
      rw [ha hx]
      exact H.range _ (hside hx)
  · intro x hx y hy
    have h₁ : dist (A (v x)) (A (v y)) ≤ Q.macroScale * heightScale m :=
      Q.patch_distance m F.i F.s z A hA hg (hv hx) (hv hy)
    have h₂ : dist (t x) (t y) ≤ 1*heightScale m := by
      change dist (dyadicTime m j.val + heightScale m * w x)
        (dyadicTime m j.val + heightScale m * w y) ≤ _
      rw [dist_add_left,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (heightScale_pos m),
        one_mul]
      have hle : |w x-w y| ≤ 1 := abs_le.mpr (by
        constructor <;> linarith [(hw hx).1,(hw hx).2,(hw hy).1,(hw hy).2])
      exact (mul_le_mul_of_nonneg_left hle (heightScale_pos m).le).trans_eq (mul_one _)
    have hcell {x : E d} (h : x ∈ S) : g (v x) ∈ ((Q.mesh m).T F.i).cell :=
      ((Q.mesh m).T F.i).mapsForward (FixedChart.referenceFace_subset _ _ _ (hv h))
    have h₃ : dist (a x) (a y) ≤ (L:ℝ)*Q.b*heightScale m := by
      rw [ha hx,ha hy,mul_assoc]
      exact (H.lip.dist_le_mul _ (hside hx) _ (hside hy)).trans
        (mul_le_mul_of_nonneg_left
          ((dist_le_diam_of_mem ((Q.mesh m).T F.i).compactCell.isBounded (hcell hx) (hcell hy)).trans
            (Q.sizes m F.i).2) L.coe_nonneg)
    change dist (A (v x),t x,a x) (A (v y),t y,a y) ≤
      max Q.macroScale (max 1 ((L:ℝ)*Q.b))*heightScale m
    simp only [Prod.dist_eq]
    have hp := (heightScale_pos m).le
    exact max_le (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp))
      (max_le (h₂.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hp))
        (h₃.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hp)))
  · intro x hx
    change P.atlasMap Q z (A (v x),t x,a x) = P.flow (g (v x),
      (F.place j (F.param p b x)).2 * u (g (v x)))
    have hf : (Q.initial.mesh.T z.val.1).forward (A (v x)) = g (v x) := hg (hv hx)
    rw [P.atlas_eval Q z _ (hA (hv hx)),hf,ht x,ha hx]

/-- One scaled derivative budget for all late and early admissible
shifts, all facets, all slabs, and all pivot choices. -/
theorem uniform_charts (Q : SurfaceP1Hierarchy P.proxy) (L : ℝ≥0)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (shift : ℝ),
      P.ShortHeight (fun x => Q.nodal m P.height x - shift) L →
      ∀ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
        ∃ f : E d → E d, (∀ x ∈ convexHull ℝ (range b), ContDiffAt ℝ 2 f x) ∧
          EqOn f (F.chart (fun x => Q.nodal m P.height x - shift) j ∘ F.param p b)
            (convexHull ℝ (range b)) ∧
          LipschitzOnWith (C * prismScale m ^ 2) (fderiv ℝ f) (convexHull ℝ (range b)) ∧
          ∃ K : ℝ≥0, LipschitzOnWith K f (convexHull ℝ (range b)) := by
  obtain ⟨K,hK⟩ := P.atlas_uniform Q
  obtain ⟨C,hC⟩ := Prism.small_affine_chart (Z := E d × ℝ × ℝ) b (inputCost Q L) K
  refine ⟨C,?_⟩
  intro m shift H F j p
  obtain ⟨z,T,hT,hdiam,he⟩ := F.atlas_coordinates j p b shift H
  obtain ⟨hs,hl,hf⟩ := hC (prismScale m) T (P.atlasMap Q z) (P.atlasBox Q z)
    hT hdiam (hK z).1 (hK z).2
  exact ⟨_,hs,he,hl,hf⟩

end RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
