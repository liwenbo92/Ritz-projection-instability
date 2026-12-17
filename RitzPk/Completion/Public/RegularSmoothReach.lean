import RitzPk.Completion.Public.RegularSmoothCompare
import RitzPk.Completion.Public.RegularSmoothHigh
import RitzPk.Completion.Public.RegularSmoothSchedule

/-!
# Uniformity over all correction histories on a raw child

Reach remembers an arbitrary history of j regular corrections of the
same filter degree. Only marked cells have to pay a lower size bound
in the finite prefix of the schedule. Each large-degree comparison
uses a fixed-degree bound one derivative higher on the incoming data.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev Set Metric Filter
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open RegularPhysical PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (P : ClosedFaces Ω 1)
  {κ B C δ : ℝ} {n r j : ℕ} {s : Set ℝ}

def Reach (T : RawSubdivision P.realization) (n : ℕ) (i : Fin T.mesh.n) :
    ℕ → (E d → E d) → Prop
  | 0, v => v = Prism.referenceSecant T.mesh i
  | j+1, v => Regular P T i v ∧
    ∃ (a : Fin P.count) (e : Fin T.mesh.n → E d → E d) (u : E d → E d),
      Reach T n i j u ∧
      (∀ x ∈ (T.mesh.T i).refCell, u x = (T.mesh.T i).forward x + e i x) ∧
      ∀ x ∈ (T.mesh.T i).refCell, v x = (T.mesh.T i).forward x +
        clearFace T.mesh (wall P a) e n i x

theorem reach_reg (T : RawSubdivision P.realization) (n j : ℕ) (i : Fin T.mesh.n)
    (u : E d → E d) (h : Reach P T n i j u) : Regular P T i u := by
  cases j with
  | zero =>
    rw [Reach] at h
    rw [h]
    exact regular_base P T i
  | succ j =>
    rw [Reach] at h
    exact h.1

theorem reach_advances (T : RawSubdivision P.realization) (n : ℕ) :
    Advances P T n (fun j i => Reach P T n i j) := by
  intro j a i e u hu _ he
  obtain ⟨v,hv,hv'⟩ := regular_advance P T n a i e u (reach_reg P T n j i u hu) he
  refine ⟨v,?_,hv'⟩
  change Reach P T n i (j+1) v
  rw [Reach]
  exact ⟨hv,a,e,u,hu,he,hv'⟩

def ReachBound (κ : ℝ) (n j r : ℕ) (s : Set ℝ) (B : ℝ) : Prop :=
  ∀ (T : RawSubdivision P.realization), RefShape T.mesh κ → ∀ i,
    (∀ a, (marked T.mesh (wall P a) i).Nonempty → diam (T.mesh.T i).refCell ∈ s) →
    ∀ u, Reach P T n i j u → AtOrder r (T.mesh.T i).refCell B u

theorem reach_mono {s' : Set ℝ} (h : ReachBound P κ n j r s B) (hsub : s' ⊆ s)
    (hBC : B ≤ C) : ReachBound P κ n j r s' C := by
  intro T hs i hd u hu
  have hv := h T hs i (fun a ha => hsub (hd a ha)) u hu
  exact ⟨hv.1,fun x hx => (hv.2 x hx).trans hBC⟩

theorem reach_zero (hr : 2 ≤ r) :
    ReachBound P κ n 0 r s 1 := by
  intro T _ i _ u hu
  rw [Reach] at hu
  rw [hu]
  refine ⟨fun _ _ => ((FaceJet.affine_smooth (Prism.referenceSecant T.mesh i)).of_le le_top).contDiffAt,?_⟩
  intro x _
  rw [affine_higher_zero _ hr,norm_zero]
  exact zero_le_one

theorem reach_extend (hg : P.GlobalSmooth) {D : ℝ} {l : ℕ}
    (h : ReachBound P κ n j r s B) (h' : ReachBound P κ n j l s D)
    (hs : SmoothStep P κ n r B D C s l) :
    ReachBound P κ n (j+1) r s (max B C) := by
  intro T ht i hsize v hv
  rw [Reach] at hv
  obtain ⟨hv,a,e,u,hu,he,he'⟩ := hv
  have hb := h T ht i hsize u hu
  have hv' := through P hg hv r
  refine ⟨hv',?_⟩
  by_cases hne : (marked T.mesh (wall P a) i).Nonempty
  · have hc := hs T ht a i e u v hne (hsize a hne) hb (h' T ht i hsize u hu)
      (reach_reg P T n j i u hu) hv he he'
    exact fun x hx => (hc.2 x hx).trans (le_max_right _ _)
  · have hm := Finset.not_nonempty_iff_eq_empty.mp hne
    have hEq : EqOn v u (T.mesh.T i).refCell := by
      intro x hx
      rw [he' x hx,empty_mark T.mesh (wall P a) e n i hm,he x hx]
    intro x hx
    rw [closed_eq (FixedHost.referenceOpen_closure T.mesh i).symm.subset hv' hb.1 hEq x hx]
    exact (hb.2 x hx).trans (le_max_left _ _)

theorem reach_fixed (hg : P.GlobalSmooth) (hd : 0 < d) (hk : 0 < κ)
    (j : ℕ) (hr : 2 ≤ r) (hn : r ≤ n+1) :
    ∃ C : ℝ, 0 < C ∧ ReachBound P κ n j r univ C := by
  induction j with
  | zero => exact ⟨1,zero_lt_one,reach_zero P hr⟩
  | succ j ih =>
    obtain ⟨B,hb,h⟩ := ih
    obtain ⟨C,_,hc⟩ := smooth_fixed P hg hd hk hr hn hb
    refine ⟨max B C,hb.trans_le (le_max_left _ _),reach_extend P hg h h ?_⟩
    intro T hs a i e u v _ _ hu _ _ hv he he'
    exact hc T hs a i e u v hu (through P hg hv r) he he'

theorem reach_early (hg : P.GlobalSmooth) (hd : 0 < d) (hk : 0 < κ)
    (j : ℕ) (hδ : 0 < δ) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ReachBound P κ n j r (Ici δ) C := by
  induction j generalizing r with
  | zero => exact ⟨1,zero_lt_one,reach_zero P hr⟩
  | succ j ih =>
    by_cases hr' : r ≤ n+1
    · obtain ⟨C,hC,h⟩ := reach_fixed P hg hd hk (j+1) hr hr'
      exact ⟨C,hC,reach_mono P h (subset_univ _) le_rfl⟩
    obtain ⟨B,hB,h⟩ := ih hr
    obtain ⟨D,hD,h'⟩ := ih (show 2 ≤ r-1 by omega)
    obtain ⟨C,_,hc⟩ := smooth_high P hg hd hk hδ hn (lt_of_not_ge hr') hB hD
    exact ⟨max B C,hB.trans_le (le_max_left _ _),reach_extend P hg h h' hc⟩

theorem reach_late (hg : P.GlobalSmooth) (hd : 0 < d) (hk : 0 < κ)
    (j : ℕ) (hr : 2 ≤ r) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, r ≤ n → ∃ δ : ℝ, 0 < δ ∧ ReachBound P κ n j r (Iic δ) B := by
  induction j with
  | zero => exact ⟨1,zero_lt_one,fun _ _ => ⟨1,zero_lt_one,reach_zero P hr⟩⟩
  | succ j ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨C,_,hc⟩ := smooth_late P hg hd hk hr hB
    refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
    intro n hn
    obtain ⟨η,hη,h₁⟩ := h n hn
    obtain ⟨D,hD,h₂⟩ := reach_fixed P hg hd hk j (show 2 ≤ r+1 by omega)
      (Nat.succ_le_succ hn)
    obtain ⟨δ,hδ,hs⟩ := hc n hn D hD
    refine ⟨min η δ,lt_min hη hδ,reach_extend P hg
      (reach_mono P h₁ (show Iic (min η δ) ⊆ Iic η from fun _ hz => le_trans hz (min_le_left η δ)) le_rfl)
      (reach_mono P h₂ (subset_univ _) le_rfl) ?_⟩
    intro T ht a i e u v hne hδ' hu hu' hru hrv he he'
    exact hs T ht a i e u v hne (le_trans hδ' (min_le_right η δ)) hu hu' hru hrv he he'

/-- The functions l and u are structural reference size limits for
marked cells. There is no condition at all on unmarked diameters. -/
theorem reach_schedule (hg : P.GlobalSmooth) (hd : 0 < d) (hk : 0 < κ)
    (l u : ℕ → ℝ) (hl : ∀ p, 0 < l p) (hu : Tendsto u atTop (𝓝 0)) :
    ∃ f : ℕ → ℕ, (∀ p, 2 ≤ f p) ∧ ∃ H : ℕ → ℝ, (∀ r, 0 < H r) ∧
      ∀ p r, 2 ≤ r → ReachBound P κ (f p) P.count r (Icc (l p) (u p)) (H r) := by
  apply smooth_schedule (fun p n r => ReachBound P κ n P.count r (Icc (l p) (u p)))
  · intro p n r B C hBC h
    exact reach_mono P h (Subset.refl _) hBC
  · intro p n r hn hr
    obtain ⟨C,hC,h⟩ := reach_early P hg hd hk P.count (hl p) hn hr
    exact ⟨C,hC,reach_mono P h (fun _ hx => hx.1) le_rfl⟩
  · intro r hr
    obtain ⟨B,hB,h⟩ := reach_late P hg hd hk P.count hr
    refine ⟨B,hB,?_⟩
    intro n hn
    obtain ⟨δ,hδ,hd'⟩ := h n hn
    filter_upwards [hu.eventually (gt_mem_nhds hδ)] with p hp
    exact reach_mono P hd' (fun _ hx => hx.2.trans (le_of_lt hp)) le_rfl

end RitzPk.Completion.Public.FilteredLift
