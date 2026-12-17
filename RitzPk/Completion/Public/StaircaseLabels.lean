import RitzPk.Completion.Public.StaircaseCap
import RitzPk.Completion.Geometry.OrderedVertexSeparator

/-!
# Separating missing vertices by compatible affine tests

The pair of a global physical rank and a layer index labels a vertex.
Every scalar test of the form f(rank) + a * layer has a single value on
a physical overlap. This follows by proxy interpolation and equality of
normalized time. No geometric affine independence of the physical
boundary vertices is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement Set
open RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism CompatibleNodal
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m : ℕ} {u : E d → ℝ} {L : ℝ≥0}

private theorem same_value (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) (f : E d → ℝ)
    (i j : Fin (Q.mesh m).n)
    {x y : E d} (hx : x ∈ ((Q.mesh m).T i).refCell) (hy : y ∈ ((Q.mesh m).T j).refCell)
    (he : ((Q.mesh m).T i).forward x = ((Q.mesh m).T j).forward y) :
    referencePiece (Q.mesh m) f i x = referencePiece (Q.mesh m) f j y := by
  let N := Q.mesh m
  by_cases hij : i = j
  · subst j
    rw [FixedChart.forward_injOn N i hx hy he]
  obtain ⟨s,t,hs,ht⟩ := (Q.unchanged m).faceToFace i j hij
  obtain ⟨A,hA,hg⟩ := (Q.unchanged m).compatible i j hij s t hs.symm ht.symm
  have heq : EqOn (referencePiece N f i) ((referencePiece N f j).comp A)
      (N.referenceFace i s) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,_,hab,hv⟩ := Prism.shared_vertex N hA hg a ha
    change referencePiece N f i (N.vertices i a) = referencePiece N f j (A (N.vertices i a))
    rw [referencePiece_vertex,hab,referencePiece_vertex,hv]
  have hxi : (N.T i).forward x ∈ N.physicalFace i s := by
    rw [← hs]
    exact ⟨(N.T i).mapsForward hx,he.symm ▸ (N.T j).mapsForward hy⟩
  obtain ⟨z,hz,hzx⟩ := hxi
  have hzx' := FixedChart.forward_injOn N i (referenceFace_subset N i s hz) hx hzx
  subst z
  have hxy := FixedChart.forward_injOn N j (referenceFace_subset N j t (hA.mapsTo hz)) hy
    ((hg hz).trans he)
  exact (heq hz).trans (congrArg (referencePiece N f j) hxy)

variable (F : SurfaceFacet (P := P) Q m) (p : F.Idx)

def foot (i : Fin (d+1)) : F.Idx := (F.labels i).getD p

def loc (i : Fin (d+1)) : E d := ((Q.mesh m).T F.i).forward (F.base (F.foot p i))

def rankLabel (i : Fin (d+1)) := FixedChart.physicalVertexRank (Q.mesh m) (F.loc p i)

def levelLabel (j : Fin (2^m)) (i : Fin (d+1)) :=
  match F.labels i with
  | none => j.val+1
  | some a => if a < p then j.val+1 else j.val

theorem labels_ordered (j : Fin (2^m)) :
    Staircase.OrderedLabels (F.rankLabel p) (F.levelLabel p j) := by
  intro i k
  have hi : F.levelLabel p j = fun a =>
      if F.labels a = none ∨ F.foot p a < p then j.val+1 else j.val := by
    funext a
    unfold levelLabel foot
    cases F.labels a <;> simp
  have himp : F.rankLabel p i < F.rankLabel p k → F.foot p i < F.foot p k :=
    fun h => F.ranks.lt_iff_lt.mp h
  have ht (a : Fin (d+1)) (ha : F.labels a = none) : F.foot p a = p := by
    simp [foot,ha]
  rw [hi]
  dsimp only
  constructor
  · split <;> split <;> omega
  · intro hr
    have hh := himp hr
    by_cases hk : F.labels k = none ∨ F.foot p k < p
    · have hle : F.foot p k ≤ p := hk.elim (fun h => (ht k h).le) (fun h => h.le)
      have hi' : F.labels i = none ∨ F.foot p i < p := Or.inr (hh.trans_le hle)
      simp only [if_pos hk,if_pos hi',le_refl]
    · rw [if_neg hk]
      split <;> omega

theorem loc_mem (i : Fin (d+1)) :
    F.loc p i ∈ finiteVertexUnion (FixedChart.physicalVertex (Q.mesh m)) := by
  unfold loc base
  rw [FixedChart.orderedReferenceBasis_apply]
  exact mem_finiteVertexUnion _ _ _

theorem endpoints (b : AffineBasis (Fin (d+1)) ℝ (E d)) (j : Fin (2^m)) (i : Fin (d+1)) :
    (F.param p b (b i)).1 = F.base (F.foot p i) ∧
    (F.place j (F.param p b (b i))).2 = dyadicTime m (F.levelLabel p j i) := by
  rw [param,nodal_vertex,Function.comp_apply]
  unfold place foot levelLabel
  cases F.labels i with
  | none => simp [Staircase.vertex,dyadicTime_step]
  | some a =>
    by_cases h : a < p <;> simp [Staircase.vertex,h,dyadicTime_step]

def test (b : AffineBasis (Fin (d+1)) ℝ (E d)) (j : Fin (2^m)) (f : ℕ → ℝ) (a : ℝ) :
    E d →ᵃ[ℝ] ℝ :=
  (referencePiece (Q.mesh m) (f ∘ FixedChart.physicalVertexRank (Q.mesh m)) F.i).comp
    ((LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp (F.param p b)) +
    (a / heightScale m) • (F.tileTime j p b)

theorem test_formula (b : AffineBasis (Fin (d+1)) ℝ (E d)) (j : Fin (2^m))
    (f : ℕ → ℝ) (a : ℝ) (x : E d) :
    F.test p b j f a x =
      referencePiece (Q.mesh m) (f ∘ FixedChart.physicalVertexRank (Q.mesh m))
        F.i (F.param p b x).1 + (a / heightScale m) * (F.place j (F.param p b x)).2 := by
  rw [← tileTime_eq] <;> rfl

theorem test_vertex (b : AffineBasis (Fin (d+1)) ℝ (E d)) (j : Fin (2^m))
    (f : ℕ → ℝ) (a : ℝ) (i : Fin (d+1)) :
    F.test p b j f a (b i) = f (F.rankLabel p i) + a*(F.levelLabel p j i:ℝ) := by
  obtain ⟨h₁,h₂⟩ := F.endpoints p b j i
  rw [test_formula,h₁,h₂]
  congr 1
  · unfold rankLabel loc base
    rw [FixedChart.orderedReferenceBasis_apply,referencePiece_vertex] <;> rfl
  · rw [dyadicTime,mul_comm (↑(F.levelLabel p j i) : ℝ) (heightScale m),
      ← mul_assoc,div_mul_cancel₀ _ (heightScale_pos m).ne']

variable {F p} {G : SurfaceFacet (P := P) Q m} {q : G.Idx} {j l : Fin (2^m)}
  {b c : AffineBasis (Fin (d+1)) ℝ (E d)} {X Y : Tile d}

theorem Models.same_vertex (h : F.Models u j p b X) (g : G.Models u l q c Y)
    {i k : Fin (d+1)} (hr : F.rankLabel p i = G.rankLabel q k)
    (ht : F.levelLabel p j i = G.levelLabel q l k) :
    X.T.forward (X.basis i) = Y.T.forward (Y.basis k) := by
  have hl : F.loc p i = G.loc q k := vertexRank_injOn _ (F.loc_mem p i) (G.loc_mem q k) hr
  rw [h.basis,g.basis,h.eq (subset_convexHull ℝ _ (mem_range_self i)),
    g.eq (subset_convexHull ℝ _ (mem_range_self k)),Function.comp_apply,Function.comp_apply]
  apply congrArg (P.normalizedFlow u)
  apply Prod.ext
  · change ((Q.mesh m).T F.i).forward (F.param p b (b i)).1 =
      ((Q.mesh m).T G.i).forward (G.param q c (c k)).1
    rw [(F.endpoints p b j i).1,(G.endpoints q c l k).1]
    exact hl
  · rw [(F.endpoints p b j i).2,(G.endpoints q c l k).2,ht]

theorem Models.test_agree (h : F.Models u j p b X) (g : G.Models u l q c Y)
    (H : P.ShortHeight u L) {x y : E d} (hx : x ∈ X.T.refCell) (hy : y ∈ Y.T.refCell)
    (he : X.T.forward x = Y.T.forward y) (f : ℕ → ℝ) (a : ℝ) :
    F.test p b j f a x = G.test q c l f a y := by
  have h₁ := h.in_cylinder hx
  have h₂ := g.in_cylinder hy
  rw [h.ref_eq] at hx
  rw [g.ref_eq] at hy
  rw [h.eq hx,g.eq hy] at he
  have hxy := H.normalized_injective h₁ h₂ he
  rw [test_formula,test_formula,congrArg Prod.snd hxy]
  have hbase : ((Q.mesh m).T F.i).forward (F.param p b x).1 =
      ((Q.mesh m).T G.i).forward (G.param q c y).1 := congrArg Prod.fst hxy
  rw [same_value Q m _ F.i G.i
    (referenceFace_subset _ _ _ (F.param_mem p b hx).1)
    (referenceFace_subset _ _ _ (G.param_mem q c hy).1) hbase]

end RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
