import RitzPk.ObstacleTransverse

/-! Exact chart realization of the oscillatory domain. The facet
enumeration follows P18, retaining the literal volume extensions. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open Filter Metric RitzMain.Analysis.Sobolev RitzMain.Geometry RitzPk.Completion
open RitzPk.Completion.Geometry P18
open scoped NNReal

variable {A : RoughGauge oscDomain} (B : GaugeLevel A) {x : E 2}

theorem hit_jet (hx : x ∈ B.active) : Jet sample B.hit x := by
  let F := fun p : E 2 × ℝ => sample.level (A.ray p.1 p.2)
  have hj : Jet sample F (x,B.hit x) :=
    (sample.level_jet _).comp (Jet.of_C2 (A.ray_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).contDiffAt)
  obtain ⟨G,hG⟩ := domain_spec.2.2.1 _ ((A.edge _).mpr (B.hit_spec hx).2)
  have hh := (B.hit_regular (by decide : 1 ≤ 1) hx G hG).1
  refine implicit_jet hj (transverse sample B hx) hh rfl ?_
  filter_upwards [B.active_open.mem_nhds hx] with y hy
  exact (profile.frontier_iff (show (0:Fin 2) ≠ 1 by decide)).mp
    ((A.edge _).mpr (B.hit_spec hy).2)

theorem gauge_jet (y : E 2) : Jet sample B.level y := by
  have hg : Jet sample B.g y := Jet.of_C2 (B.smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).contDiffAt
  rcases B.active_or_outer y with hy|hy
  · have hh := hit_jet B hy
    have hw : Jet sample B.weight y := Jet.of_C2 (B.weight_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).contDiffAt
    have hc : ContDiff ℝ 2 (fun u : ℝ × ℝ × ℝ =>
        u.1 * (-u.2.1) + (1-u.1) * u.2.2) :=
      (contDiff_fst.mul ((contDiff_fst.comp contDiff_snd).neg)).add
        ((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
    exact (Jet.of_C2 (W:=sample) hc.contDiffAt).comp (hw.prodMk (hh.prodMk hg))
  · exact hg.congr hy

theorem extension_jet (a : E 2 →ᵃ[ℝ] ℝ) (y : E 2) : Jet sample (B.extension a) y := by
  let H := fun p : E 2 × ℝ => A.ray p.1 (B.weight p.1 * (a p.1-p.2))
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) H :=
    A.ray_smooth.comp (contDiff_fst.prodMk ((B.weight_smooth.comp contDiff_fst).mul
      (((GaugeLevel.affine_smooth a).comp contDiff_fst).sub contDiff_snd)))
  have hi : Jet sample (id : E 2 → E 2) y := Jet.of_C2 contDiffAt_id
  exact (Jet.of_C2 (W:=sample) (hc.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).contDiffAt).comp (hi.prodMk (gauge_jet B y))

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem present (hd : 2 ≤ d) (q : ℕ)
    (U : BoundaryRegularRealization Ω 1)
    (hne : (Ω : Set (E d)).Nonempty)
    (hlip : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    (hf : ∀ j, ContDiff ℝ q (U.mesh.T j).forward)
    (n : E d → E d)
    (hn : ∀ x ∈ frontier (Ω : Set (E d)), IsOutwardNormal Ω x (n x))
    (hc : ContinuousOn n (frontier (Ω : Set (E d)))) :
    ∃ P : BoundaryPresentation Ω q, P.realization = U ∧
      (∃ J : P.MixedJoins q, J.selected = ∅) ∧
      ∀ i, (P.extension i).map = (P.realization.mesh.T (P.cell i)).forward := by
  have hd' : 0 < d := by omega
  let N := U.mesh
  have hl : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (N.T i).forward (N.T i).refCell := by
    intro i
    obtain ⟨hp,hh⟩ := U.chartBiLipschitz i
    exact ⟨⟨_,hp.le⟩,LipschitzOnWith.of_dist_le_mul (fun x hx y hy => (hh x hx y hy).2)⟩
  let I := {a : Fin N.n × Finset (Fin (d+1)) //
    a.2.card = d ∧ N.physicalFace a.1 a.2 ⊆ frontier (Ω : Set (E d))}
  have hcover : ∀ x ∈ frontier (Ω : Set (E d)), ∃ a : I, x ∈ N.physicalFace a.val.1 a.val.2 := by
    intro x hx
    obtain ⟨i,s,hs,ht,hx'⟩ := SurfaceChart.actual_boundary_facet hd hlip N U.boundaryFitted hl x hx
    exact ⟨⟨(i,s),hs,ht⟩,hx'⟩
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty hd' Ω U.mesh.bounded hne
  obtain ⟨j,_⟩ := hcover z hz
  letI : Fintype I := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let P : BoundaryPresentation Ω q :=
    { realization := U
      oneSided := hlip
      count := Fintype.card I
      count_pos := Fintype.card_pos_iff.mpr ⟨j⟩
      cell := fun i => (e i).val.1
      face := fun i => (e i).val.2
      facet := fun i => (e i).property.1
      cover := by
        ext x
        constructor
        · intro hx
          obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          exact (e i).property.2 hi
        · intro hx
          obtain ⟨i,hi⟩ := hcover x hx
          refine mem_iUnion.mpr ⟨e.symm i,?_⟩
          simpa only [Equiv.apply_symm_apply] using hi
      extension := fun i =>
        { map := (N.T (e i).val.1).forward
          neighborhood := univ
          neighborhood_open := isOpen_univ
          contains := subset_univ _
          regular := (hf (e i).val.1).contDiffOn
          agrees := fun x _ => rfl } }
  refine ⟨P,rfl,?_,?_⟩
  · let J : P.MixedJoins q :=
      { selected := ∅
        closed := isClosed_empty
        original := ⟨∅,by simp,by simp⟩
        exact := by
          intro i s hs hem j
          refine ⟨0,Submodule.zero_mem _,?_⟩
          intro x hx
          exact (hem ⟨x,hx,rfl⟩).elim
        normal := n
        normalValid := fun x hx => hn x hx.1
        normalContinuous := hc.mono sdiff_subset }
    exact ⟨J,rfl⟩
  · exact fun _ => rfl

theorem atlas :
    ∃ P : BoundaryPresentation oscDomain 1,
      (∃ J : P.MixedJoins 1, J.selected = ∅) ∧
      (∀ i, (P.extension i).map = (P.realization.mesh.T (P.cell i)).forward) ∧
      ∀ j x, Jet sample (P.realization.mesh.T j).forward x := by
  obtain ⟨hne,hb,hreg,hlip,hc,hn⟩ := domain_spec
  obtain ⟨A⟩ := P18.roughGauge_exists (by decide : 0 < 2) hb hne hlip
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨R,_,_,hcharts⟩ := B.exact_initialization (by decide) (by decide : 1 ≤ 1) hb hne hreg
  choose b he using hcharts
  have hf (j : Fin R.mesh.n) : ContDiff ℝ (↑(1:ℕ)) (R.mesh.T j).forward := by
    rw [he j]
    exact B.extension_regular (by decide) hreg _
  obtain ⟨P,hP,hJ,he'⟩ := present (by decide : 2 ≤ 2) 1 R hne hlip hf n hn hc
  refine ⟨P,hJ,he',?_⟩
  rw [hP]
  intro j y
  rw [he j]
  exact extension_jet B _ _

end RitzPk.Obstacle.Sparse
