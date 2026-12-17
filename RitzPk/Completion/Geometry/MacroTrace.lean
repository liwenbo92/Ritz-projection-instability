import RitzPk.Completion.Core.ExactBestErrorSelection
import RitzPk.Completion.Geometry.MacroModulus
import RitzPk.Completion.Geometry.MacroTail
import RitzPk.Completion.Geometry.MacroOwner
import RitzPk.Completion.Geometry.FixedChartBounds

/-!
# Same-macro Taylor estimates for the literal best boundary error

A fine facet is placed in one closed macro face by an affine map.
Subtract the Taylor polynomial on that face before using the convex
hull. Different macro owners need not have matching normal derivatives.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.SurfaceP1Hierarchy
open RitzMain.Analysis.Sobolev Set Metric Filter FixedChart
open scoped Topology Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} (Q : SurfaceP1Hierarchy D)

abbrev Flag := {z : Fin Q.initial.mesh.n × Finset (Fin (d+1)) //
  Q.initial.mesh.physicalFace z.1 z.2 ⊆ frontier (D : Set (E d))}

def patch (z : Q.Flag) : Set (E d) :=
  Q.initial.mesh.referenceFace z.val.1 z.val.2

theorem patch_compact (z : Q.Flag) : IsCompact (Q.patch z) :=
  (z.val.2.finite_toSet.image (Q.initial.mesh.vertices z.val.1)).isCompact_convexHull ℝ

theorem patch_convex (z : Q.Flag) : Convex ℝ (Q.patch z) := convex_convexHull ℝ _

def macroScale : ℝ := max 1 (Q.b*commonChartBound Q.initial.toFixedRealization)

theorem macroScale_one : 1 ≤ Q.macroScale := le_max_left _ _
theorem macroScale_pos : 0 < Q.macroScale := zero_lt_one.trans_le Q.macroScale_one

/-- Only a closed cell estimate is used. All dimensions of macro face
are permitted, including a lower-dimensional owner of a point. -/
theorem patch_distance (m : ℕ) (i : Fin (Q.mesh m).n) (s : Finset (Fin (d+1)))
    (z : Q.Flag) (A : E d →ᵃ[ℝ] E d)
    (hA : MapsTo A ((Q.mesh m).referenceFace i s) (Q.patch z))
    (ha : EqOn ((Q.initial.mesh.T z.val.1).forward ∘ A) ((Q.mesh m).T i).forward
      ((Q.mesh m).referenceFace i s))
    {x y : E d} (hx : x ∈ (Q.mesh m).referenceFace i s)
    (hy : y ∈ (Q.mesh m).referenceFace i s) :
    dist (A x) (A y) ≤ Q.macroScale*heightScale m := by
  let R := Q.initial.toFixedRealization
  have h := common_biLipschitz R z.val.1
  have hxy := (h.2 _ (referenceFace_subset R.mesh z.val.1 z.val.2 (hA hx))
    _ (referenceFace_subset R.mesh z.val.1 z.val.2 (hA hy))).1
  have hdist := dist_le_diam_of_mem ((Q.mesh m).T i).compactCell.isBounded
    (((Q.mesh m).T i).mapsForward (referenceFace_subset (Q.mesh m) i s hx))
    (((Q.mesh m).T i).mapsForward (referenceFace_subset (Q.mesh m) i s hy))
  have hup : dist (A x) (A y)/commonChartBound R ≤ Q.b*heightScale m := by
    apply hxy.trans
    change dist (((Q.initial.mesh.T z.val.1).forward ∘ A) x)
      (((Q.initial.mesh.T z.val.1).forward ∘ A) y) ≤ _
    rw [ha hx,ha hy]
    exact hdist.trans (Q.sizes m i).2
  calc
    _ ≤ Q.b*heightScale m*commonChartBound R := (div_le_iff₀ h.1).mp hup
    _ = Q.b*commonChartBound R*heightScale m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (heightScale_pos m).le

def ExtendsHeight (b : E d → ℝ) (g : Q.Flag → E d → ℝ) : Prop :=
  ∀ z x, x ∈ Q.patch z → g z x = b ((Q.initial.mesh.T z.val.1).forward x)

/-- Affine cancellation holds before any supremum or infimum is taken. -/
theorem bestError_of_remainders (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d))))
    (g : Q.Flag → E d → ℝ) (hg : Q.ExtendsHeight b g) (m : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hr : ∀ z x, x ∈ Q.patch z → ∀ y ∈ Q.patch z,
      dist x y ≤ Q.macroScale*heightScale m →
      |g z y - g z x - fderiv ℝ (g z) x (y-x)| ≤ δ) :
    Q.bestError b m ≤ δ := by
  apply Q.bestError_of_facet_bound b hb m δ hδ
  intro i s hs hf
  rintro _ ⟨x,hx,rfl⟩
  let M := Q.mesh m
  let F := (M.T i).forward
  obtain ⟨j,t,ht,A,hA,ha⟩ := Q.macro_owner m i s hf ⟨x,hx⟩
  let z : Q.Flag := ⟨(j,t),ht⟩
  have hv (y : E d) (hy : y ∈ M.referenceFace i s) : g z (A y) = b (F y) :=
    (hg z _ (hA hy)).trans (congrArg b (ha hy))
  obtain ⟨a,haff⟩ := (Q.affine m b).2 i s hs hf
  let L := fderiv ℝ (g z) (A x)
  let r : E d →ᵃ[ℝ] ℝ := a - AffineMap.const ℝ (E d) (b (F x)) -
    L.toLinearMap.toAffineMap.comp A + AffineMap.const ℝ (E d) (L (A x))
  have hrval (y : E d) : r y = a y - b (F x) - L (A y-A x) := by
    rw [map_sub]
    change a y - b (F x) - L (A y) + L (A x) = _
    ring
  have hvert : r '' (M.vertices i '' (s : Set (Fin (d+1)))) ⊆ Icc (-δ) δ := by
    rintro _ ⟨_,⟨v,hv',rfl⟩,rfl⟩
    let y := M.vertices i v
    have hy : y ∈ M.referenceFace i s := subset_convexHull ℝ _ (mem_image_of_mem _ hv')
    have heq : a y = b (F y) := (haff y hy).symm.trans
      (Q.nodalValues m b i v (hf ⟨y,hy,rfl⟩))
    have hh := hr z _ (hA hx) _ (hA hy) (Q.patch_distance m i s z A hA ha hx hy)
    rw [hv y hy,hv x hx] at hh
    change r y ∈ Icc (-δ) δ
    rw [hrval,heq]
    exact abs_le.mp hh
  have hull : r '' M.referenceFace i s ⊆ Icc (-δ) δ := by
    rw [MappedMesh.referenceFace,r.image_convexHull]
    exact convexHull_min hvert (convex_Icc _ _)
  have h := hull (mem_image_of_mem r hx)
  rw [hrval,sub_self,map_zero,sub_zero] at h
  change Q.nodal m b (F x) ∈ Icc (b (F x)-δ) (b (F x)+δ)
  have hxval : Q.nodal m b (F x) = a x := haff x hx
  rw [hxval]
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem macro_c1_rate (hD : Bornology.IsBounded (D : Set (E d)))
    (hne : (D : Set (E d)).Nonempty) (hd : 0 < d) (b : E d → ℝ)
    (hb : ContinuousOn b (frontier (D : Set (E d))))
    (g : Q.Flag → E d → ℝ) (hg : Q.ExtendsHeight b g)
    (hreg : ∀ z x, x ∈ Q.patch z → ContDiffAt ℝ 1 (g z) x) :
    ∃ ω : ℝ → ℝ, Monotone ω ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ ω t) ∧ ∃ A : ℝ, 0 < A ∧ ∀ m,
        Q.surplusTail b m + (heightScale m)^2 ≤ A*(heightScale m*ω (heightScale m)) := by
  obtain ⟨w,hm,ht,hl,hr⟩ := MacroModulus.c1 Q.patch g Q.patch_compact Q.patch_convex hreg
  let T := Q.macroScale
  have hp : 0 < T := Q.macroScale_pos
  let ω := fun t : ℝ => w (T*t)
  have hmono : Monotone ω := fun _ _ h => hm (mul_le_mul_of_nonneg_left h hp.le)
  have hlo (t : ℝ) (h : 0 < t) : t ≤ ω t :=
    (le_mul_of_one_le_left h.le Q.macroScale_one).trans (hl _ (mul_pos hp h))
  have hmul : Tendsto (fun t : ℝ => T*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hid.const_mul T
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact mul_pos hp ht'
  refine ⟨ω,hmono,ht.comp hmul,hlo,?_⟩
  obtain ⟨hs,hc⟩ := modulus_height_scale ω hmono hlo
  apply Q.surplusTail_rate hD hne hd b hb (fun m => heightScale m*ω (heightScale m))
    hs hc T hp
  intro m
  have hH := heightScale_pos m
  apply Q.bestError_of_remainders b hb g hg m (T*(heightScale m*ω (heightScale m)))
    (mul_nonneg hp.le (mul_nonneg hH.le (hH.le.trans (hlo _ hH))))
  intro z x hx y hy hxy
  exact (hr z x hx y hy _ (mul_pos hp hH).le hxy).trans_eq
    (show w (T*heightScale m)*(T*heightScale m) = T*(heightScale m*ω (heightScale m)) by
      unfold ω
      ring)

theorem macro_holder_rate (hD : Bornology.IsBounded (D : Set (E d)))
    (hne : (D : Set (E d)).Nonempty) (hd : 0 < d) (b : E d → ℝ)
    (hb : ContinuousOn b (frontier (D : Set (E d))))
    (g : Q.Flag → E d → ℝ) (hg : Q.ExtendsHeight b g)
    (hreg : ∀ z x, x ∈ Q.patch z → ContDiffAt ℝ 1 (g z) x)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hhold : ∀ z, ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ Q.patch z, ∀ y ∈ Q.patch z,
      ‖fderiv ℝ (g z) x-fderiv ℝ (g z) y‖ ≤ A*(dist x y)^α) :
    ∃ A : ℝ, 0 < A ∧ ∀ m,
      Q.surplusTail b m + (heightScale m)^2 ≤ A*(heightScale m)^(1+α) := by
  obtain ⟨K,hK,hr⟩ := MacroModulus.holder Q.patch g Q.patch_compact Q.patch_convex hreg
    α hα hhold
  obtain ⟨hs,hc⟩ := holder_height_scale α hα hα1
  let T := Q.macroScale
  have hp : 0 < T := Q.macroScale_pos
  have hT : 0 < K*T^α*T := by positivity
  apply Q.surplusTail_rate hD hne hd b hb (fun m => (heightScale m)^(1+α))
    hs hc (K*T^α*T) hT
  intro m
  have hH := heightScale_pos m
  apply Q.bestError_of_remainders b hb g hg m (K*T^α*T*(heightScale m)^(1+α))
    (mul_nonneg hT.le (Real.rpow_pos_of_pos hH _).le)
  intro z x hx y hy hxy
  refine (hr z x hx y hy _ (mul_pos hp hH).le hxy).trans_eq ?_
  change K*(T*heightScale m)^α*(T*heightScale m) = K*T^α*T*(heightScale m)^(1+α)
  rw [Real.mul_rpow hp.le hH.le, Real.rpow_add hH,Real.rpow_one]
  ring

end RitzPk.Completion.Geometry.SurfaceP1Hierarchy
