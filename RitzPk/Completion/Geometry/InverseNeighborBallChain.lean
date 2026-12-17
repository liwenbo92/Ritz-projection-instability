import RitzPk.Completion.Core.InverseNeighborTube
import RitzPk.Completion.Geometry.FixedChartBounds
import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open Geometry.Host Public CompatibleNodal
open scoped Classical BigOperators NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def normalizePoint (z : E d) (h : ℝ) (x : E d) : E d := h⁻¹ • (x-z)

theorem normalizePoint_dist (z : E d) {h : ℝ} (hh : 0<h) (x y : E d) :
    dist (normalizePoint z h x) (normalizePoint z h y)=dist x y/h := by
  have he : normalizePoint z h x-normalizePoint z h y=h⁻¹ • (x-y) := by
    simp only [normalizePoint,← smul_sub]
    congr 1
    abel
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
    dist_eq_norm,div_eq_mul_inv,mul_comm]

/-- The cardinal bound is fixed before S and h.  Every selected
center belongs to S, and the entire S is covered. -/
theorem exists_uniform_internal_ball_cover (ρ : ℝ) (hρ : 0<ρ) :
    ∃ N : ℕ,∀ (S : Set (E d)),IsCompact S → S.Nonempty →
      ∀ h : ℝ,0<h → diam S≤ h →
      ∃ s : Finset (E d),s.Nonempty ∧ (s:Set (E d))⊆S ∧ s.card≤ N ∧
        ∀ x∈S,∃ z∈s,dist x z≤ρ*h := by
  let ε : ℝ≥0 := ⟨ρ/2,(half_pos hρ).le⟩
  have hε : ε≠0 := by
    apply ne_of_gt
    exact_mod_cast half_pos hρ
  obtain ⟨A,hA,hAfin,hcover⟩ := Metric.exists_finite_isCover_of_isCompact hε
    (isCompact_closedBall (0:E d) 1)
  letI : Fintype A := hAfin.fintype
  refine ⟨Fintype.card A,?_⟩
  intro S hS hne h hh hdiam
  obtain ⟨z₀,hz₀⟩ := hne
  let ν := normalizePoint z₀ h
  have hunit (x : E d) (hx : x∈S) : ν x∈closedBall (0:E d) 1 := by
    have hd : dist x z₀≤ h := (dist_le_diam_of_mem hS.isBounded hx hz₀).trans hdiam
    have he : ν z₀=0 := by simp only [ν,normalizePoint,sub_self,smul_zero]
    rw [mem_closedBall,← he,normalizePoint_dist z₀ hh]
    exact (div_le_one hh).mpr hd
  have hcover' (x : E d) (hx : x∈S) : ∃ a:A,dist (ν x) a.val≤ρ/2 := by
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (hcover.subset_iUnion_closedBall (hunit x hx))
    exact ⟨⟨a,ha⟩,hxa⟩
  let I := {a:A // ∃ x∈S,dist (ν x) a.val≤ρ/2}
  have hpick (a : I) : ∃ x∈S,dist (ν x) a.val.val≤ρ/2 := a.property
  choose p hpS hpdist using hpick
  let s : Finset (E d) := Finset.univ.image p
  have hsS : (s:Set (E d))⊆S := by
    rintro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact hpS a
  have hscard : s.card≤ Fintype.card A := by
    exact Finset.card_image_le.trans (by
      simpa only [Finset.card_univ] using Fintype.card_subtype_le
        (p := fun a:A => ∃ x∈S,dist (ν x) a.val≤ρ/2))
  have hscover (x : E d) (hx : x∈S) : ∃ z∈s,dist x z≤ρ*h := by
    obtain ⟨a,ha⟩ := hcover' x hx
    let i : I := ⟨a,x,hx,ha⟩
    refine ⟨p i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,?_⟩
    have hdist : dist (ν x) (ν (p i))≤ρ := by
      have ht := dist_triangle (ν x) a.val (ν (p i))
      have hp := hpdist i
      rw [dist_comm (ν (p i)) a.val] at hp
      linarith
    rw [normalizePoint_dist z₀ hh] at hdist
    exact (div_le_iff₀ hh).mp hdist
  obtain ⟨a,ha,_⟩ := hscover z₀ hz₀
  exact ⟨s,⟨a,ha⟩,hsS,hscard,hscover⟩

def ballCoverGraph (s : Finset (E d)) (r : ℝ) : SimpleGraph s where
  Adj a b := a≠b ∧ dist a.val b.val≤2*r
  symm := by
    constructor
    intro a b hab
    exact ⟨hab.1.symm,by simpa only [dist_comm] using hab.2⟩
  loopless := by constructor; intro a h; exact h.1 rfl

theorem ballCoverGraph_preconnected (S : Set (E d)) (hconn : IsPreconnected S)
    (s : Finset (E d)) {r : ℝ} (hr : 0<r)
    (hsS : (s:Set (E d))⊆S)
    (hcover : ∀ x∈S,∃ z∈s,dist x z≤ r) :
    (ballCoverGraph s r).Preconnected := by
  have hpath := facetPath_of_preconnected_finite_closed_cover S
    (fun a:s => closedBall a.val r) (ballCoverGraph s r).Adj hconn
    (fun _ => isClosed_closedBall)
    (by
      intro x hx
      obtain ⟨z,hz,hxz⟩ := hcover x hx
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,hxz⟩)
    (fun a => ⟨a.val,hsS a.property,mem_closedBall_self hr.le⟩)
    (by
      intro a b hab
      by_cases he : a=b
      · subst b
        exact Relation.ReflTransGen.refl
      · obtain ⟨x,_,hxa,hxb⟩ := hab
        apply Relation.ReflTransGen.single
        refine ⟨he,?_⟩
        have ht := dist_triangle a.val x b.val
        have ha := hxa
        rw [mem_closedBall,dist_comm x a.val] at ha
        change dist x b.val≤ r at hxb
        linarith)
  intro a b
  exact (SimpleGraph.reachable_iff_reflTransGen a b).mpr (hpath a b)

theorem walk_scalar_oscillation {I : Type*} (G : SimpleGraph I) (f : I → ℝ)
    {B : ℝ} (hB : 0≤ B) (hstep : ∀ a b,G.Adj a b → |f a-f b|≤ B)
    {a b : I} (p : G.Walk a b) : |f a-f b|≤(p.length:ℝ)*B := by
  induction p with
  | nil => simp only [sub_self,abs_zero,SimpleGraph.Walk.length_nil,Nat.cast_zero,zero_mul,le_refl]
  | @cons a b c hab p ih =>
      have ht := abs_add_le (f a-f b) (f b-f c)
      have he : (f a-f b)+(f b-f c)=f a-f c := by ring
      rw [he] at ht
      calc
        _ ≤ |f a-f b|+|f b-f c| := ht
        _ ≤ B+(p.length:ℝ)*B := add_le_add (hstep a b hab) ih
        _ = _ := by simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]; ring

/-- The one scalar gauge is the value at any selected center.  All
points of S are controlled, so no restriction to vertices occurs. -/
theorem whole_set_oscillation_of_ball_cover
    (S : Set (E d)) (hconn : IsPreconnected S)
    (s : Finset (E d)) (hs : s.Nonempty) {r B : ℝ} (hr : 0<r) (hB : 0≤ B)
    (hsS : (s:Set (E d))⊆S)
    (hcover : ∀ x∈S,∃ z∈s,dist x z≤ r)
    (f : E d → ℝ)
    (hball : ∀ z∈s,∀ x∈closedBall z (2*r),∀ y∈closedBall z (2*r),
      |f x-f y|≤ B) :
    ∃ c : ℝ,∀ x∈S,|f x-c|≤((s.card:ℝ)+1)*B := by
  obtain ⟨z₀,hz₀⟩ := hs
  let a₀ : s := ⟨z₀,hz₀⟩
  let G := ballCoverGraph s r
  have hG : G.Preconnected := ballCoverGraph_preconnected S hconn s hr hsS hcover
  refine ⟨f z₀,?_⟩
  intro x hx
  obtain ⟨z,hz,hxz⟩ := hcover x hx
  let a : s := ⟨z,hz⟩
  obtain ⟨p,hp⟩ := (hG a a₀).exists_isPath
  have hstep : ∀ b c,G.Adj b c → |f b.val-f c.val|≤ B := by
    intro b c hbc
    exact hball b.val b.property b.val (mem_closedBall_self (by linarith)) c.val
      (by simpa only [mem_closedBall,dist_comm] using hbc.2)
  have hcenters := walk_scalar_oscillation G (fun b:s => f b.val) hB hstep p
  have hlen : p.length≤ s.card := by
    have hlt := hp.length_lt
    simpa only [Fintype.card_coe] using hlt.le
  have hxc : |f x-f z|≤ B := hball z hz x
    (hxz.trans (by linarith)) z (mem_closedBall_self (by linarith))
  have ht := abs_add_le (f x-f z) (f z-f z₀)
  have he : (f x-f z)+(f z-f z₀)=f x-f z₀ := by ring
  rw [he] at ht
  have hc : |f z-f z₀|≤(s.card:ℝ)*B :=
    hcenters.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hB)
  nlinarith

theorem physical_cell_preconnected (M : MappedMesh Ω) (i : Fin M.n) :
    IsPreconnected (M.T i).cell := by
  rw [← Geometry.Host.chart_forward_image (M.T i)]
  refine IsPreconnected.image ?_ (M.T i).forward (M.T i).forwardCont
  rw [M.refSimplex i]
  exact (convex_convexHull ℝ _).isPreconnected

end RitzPk.Completion.InverseNeighbor
