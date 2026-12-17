import RitzPk.Completion.Geometry.CompactExtension
import RitzPk.Completion.Geometry.HolderJet

/-!
# Finite gluing of scalar C¹,α trace extensions

Update the current function by a smooth cutoff times the discrepancy
from a local lift. The result still agrees on all previous plateaus
along the compact set. No compatibility of the lifts off the set and
no derivative estimate for a quotient are needed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology

namespace HolderJet
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {α : ℝ} {x : X}

/-- Shrink to the interior of the set on which a two-point bound holds. -/
theorem eventually_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} (hf : HolderJet α f x) : ∀ᶠ y in 𝓝 x, HolderJet α f y := by
  obtain ⟨hc,C,hC,U,hU,hbound⟩ := hf
  have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y :=
    hc.eventually (fun heq => ENat.one_ne_top (WithTop.coe_injective heq))
  have hi : interior U ∈ 𝓝 x :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)
  filter_upwards [hd,hi] with y hy hyU
  exact ⟨hy,C,hC,U,mem_interior_iff_mem_nhds.mp hyU,hbound⟩

theorem mul_real {f g : X → ℝ} (hf : HolderJet α f x) (hg : HolderJet α g x)
    (hα : 0 < α) (hα1 : α ≤ 1) : HolderJet α (fun y => f y * g y) x := by
  let pair : X → ℝ × ℝ := fun y => (f y,g y)
  have hp : HolderJet α pair x := hf.prodMk hg
  have hm : ContDiffAt ℝ 2 (fun w : ℝ × ℝ => w.1 * w.2) (pair x) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.mul
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt
  exact (HolderJet.of_C2 hm hα hα1).comp hp hα

end HolderJet

/-- The extension is defined everywhere. The two-point derivative
estimates remain local, with constants allowed to depend on the point. -/
theorem compact_holder_extension_global {d : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {s : Set (E d)} (hs : IsCompact s) (f : E d → ℝ)
    (h : ∀ x ∈ s, ∃ g : E d → ℝ, HolderJet α g x ∧ g =ᶠ[𝓝[s] x] f) :
    ∃ g : E d → ℝ, (∀ y, HolderJet α g y) ∧ EqOn g f s := by
  classical
  have hlocal : ∀ i : s, ∃ (g : E d → ℝ) (r : ℝ), 0 < r ∧
      ∀ y ∈ ball i.val r, HolderJet α g y ∧ (y ∈ s → g y = f y) := by
    intro i
    obtain ⟨g,hg,he⟩ := h i.val i.property
    have ha : ∀ᶠ y in 𝓝 i.val, y ∈ s → g y = f y := eventually_nhdsWithin_iff.mp he
    have hn : {y | HolderJet α g y ∧ (y ∈ s → g y = f y)} ∈ 𝓝 i.val :=
      hg.eventually_jet.and ha
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
    exact ⟨g,r,hr,fun _ hy => hb hy⟩
  choose g r hr hg using hlocal
  let b : ∀ i : s, ContDiffBump i.val := fun i =>
    ⟨r i / 4,r i / 2,by linarith [hr i],by linarith [hr i]⟩
  let V (i : s) := ball i.val (r i / 4)
  have hstep : ∀ t : Finset s, ∃ u : E d → ℝ, (∀ x, HolderJet α u x) ∧
      ∀ x ∈ s, (∃ i ∈ t, x ∈ V i) → u x = f x := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0,fun _ => HolderJet.of_C2 contDiffAt_const hα hα1,?_⟩
      rintro x _ ⟨i,hi,_⟩
      simp at hi
    | @insert i t _hi ih =>
      obtain ⟨u,hu,he⟩ := ih
      let v (x : E d) := u x + b i x * (g i x - u x)
      have hstay {x : E d} (hx : x ∉ ball i.val (r i)) : v =ᶠ[𝓝 x] u := by
        have hnot : x ∉ closedBall i.val (r i / 2) :=
          fun hm => hx (closedBall_subset_ball (half_lt_self (hr i)) hm)
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with y hy
        change ¬ dist y i.val ≤ r i / 2 at hy
        have hb : b i y = 0 := (b i).zero_of_le_dist (lt_of_not_ge hy).le
        simp only [v,hb,zero_mul,add_zero]
      refine ⟨v,?_,?_⟩
      · intro x
        by_cases hx : x ∈ ball i.val (r i)
        · have hb : HolderJet α (b i : E d → ℝ) x :=
            HolderJet.of_C2 (b i).contDiffAt hα hα1
          exact (hu x).add (hb.mul_real ((hg i x hx).1.sub (hu x)) hα hα1)
        · exact (hu x).congr (hstay hx)
      · intro x hx hcover
        by_cases hix : x ∈ V i
        · have hone : b i x = 1 := (b i).one_of_mem_closedBall (ball_subset_closedBall hix)
          have hin : x ∈ ball i.val (r i) :=
            ball_subset_ball (show r i / 4 ≤ r i by linarith [hr i]) hix
          unfold v
          rw [hone,one_mul,(hg i x hin).2 hx,add_comm,sub_add_cancel]
        · have hold : u x = f x := by
            apply he x hx
            obtain ⟨j,hj,hxj⟩ := hcover
            rcases Finset.mem_insert.mp hj with hj | hj
            · subst j
              exact (hix hxj).elim
            · exact ⟨j,hj,hxj⟩
          by_cases hin : x ∈ ball i.val (r i)
          · unfold v
            rw [hold,(hg i x hin).2 hx,sub_self,mul_zero,add_zero]
          · exact (hstay hin).eq_of_nhds.trans hold
  have hcover : s ⊆ ⋃ i, V i := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    exact mem_ball_self (div_pos (hr ⟨x,hx⟩) (by norm_num))
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover V (fun _ => isOpen_ball) hcover
  obtain ⟨u,hu,he⟩ := hstep t
  refine ⟨u,hu,?_⟩
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (ht hx)
  exact he x hx ⟨i,hi,hxi⟩

theorem compact_holder_extension {d : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {s : Set (E d)} (hs : IsCompact s) (f : E d → ℝ)
    (h : ∀ x ∈ s, ∃ g : E d → ℝ, HolderJet α g x ∧ g =ᶠ[𝓝[s] x] f) :
    ∃ g : E d → ℝ, ∃ U : Set (E d), IsOpen U ∧ s ⊆ U ∧
      (∀ y ∈ U, HolderJet α g y) ∧ EqOn g f s := by
  obtain ⟨g,hg,he⟩ := compact_holder_extension_global hα hα1 hs f h
  exact ⟨g,univ,isOpen_univ,subset_univ _,fun y _ => hg y,he⟩

end RitzPk.Completion.Geometry
