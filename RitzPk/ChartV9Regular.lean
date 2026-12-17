import RitzPk.Completion.Public.IntrinsicFixed
import RitzPk.Completion.Geometry.TrueBoundaryLift
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.ChartsV09
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open RitzPk.Completion.Geometry P18
open scoped Topology NNReal Classical

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure Ambient (Ω : TopologicalSpace.Opens (E d)) where
  D : TopologicalSpace.Opens (E d)
  mesh : BoundaryFittedMesh D
  F : E d ≃ₜ E d
  K : ℝ≥0
  J : ℝ≥0
  lip : LipschitzWith K F
  back : LipschitzWith J F.symm
  onto : F '' (D : Set (E d)) = (Ω : Set (E d))
  fixed : ∃ z r, 0 < r ∧ ball z r ⊆ (D : Set (E d)) ∧
    ball z r ⊆ (Ω : Set (E d)) ∧ EqOn F id (ball z r)

structure Realized (W : Ambient Ω) (q : ℕ) extends RegularRealization Ω q where
  enumeration : Fin mesh.n ≃ simplicialTopCells W.mesh.complex
  reference : ∀ i, (mesh.T i).refCell = simplicialTopCellHull W.mesh.complex (enumeration i)
  agrees : ∀ i, EqOn (mesh.T i).forward W.F (mesh.T i).refCell
  image : ∀ i, (mesh.T i).cell = W.F '' (mesh.T i).refCell

open P18.GaugeLevel
theorem regular_aux {A : RoughGauge Ω} (B : GaugeLevel A) (hd : 0 < d) (hq : 1 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) q) :
    ∃ (W : Ambient Ω) (R : Realized W q),
      ∀ i, ∃ a : E d →ᵃ[ℝ] ℝ, (R.mesh.T i).forward = B.extension a := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨z,r,hr,hball,hoff⟩ := B.deep_ball hd hΩ hne
  obtain ⟨ε,hε,hbudget⟩ := B.correction_budget
  have hg : ContDiff ℝ 1 B.level := (B.level_regular hq hreg).of_le (by exact_mod_cast hq)
  obtain ⟨p,hc,M,hsmall,ha,he,hl,ho⟩ :=
    GridInterpolation.fitted_C1 hΩ B.level hg B.level_sign ε hε r hr
  let D := negativeOpen p hc
  let u (x : E d) := B.weight x * (p x - B.level x)
  obtain ⟨hlift,hsign⟩ := hbudget (fun x => p x-B.level x)
    (fun x => ⟨(he x).1.le,(le_abs_self _).trans (he x).2⟩) hl
  obtain ⟨F,hF,hK,hJ⟩ := Collar.exists_halfLipschitz_ambientHomeomorph hlift
  have happly (x : E d) : F x = A.ray x (u x) := hF x
  have hmem (x : E d) : F x ∈ (Ω : Set (E d)) ↔ x ∈ (D : Set (E d)) := by
    change F x ∈ (Ω : Set (E d)) ↔ p x < 0
    rw [happly]
    have h := hsign x
    rw [show B.level x + (p x - B.level x) = p x by ring] at h
    exact h
  have him : F '' (D : Set (E d)) = (Ω : Set (E d)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hmem x).mpr hx
    · intro hy
      refine ⟨F.symm y,(hmem _).mp ?_,F.apply_symm_apply y⟩
      rwa [F.apply_symm_apply]
  have hfix : ∀ y ∈ ball z r, F y = y := by
    intro y hy
    rw [happly,show u y = 0 by unfold u; rw [hoff y hy,zero_mul],A.ray_zero]
  have hz : z ∈ (D : Set (E d)) := (hmem z).mp (by
    rw [hfix z (mem_ball_self hr)]
    exact hball (mem_ball_self hr))
  have hn : (D : Set (E d)).Nonempty := ⟨z,hz⟩
  choose a ha' using ha
  let P : ∀ s : simplicialTopCells M.complex, CellwiseLift.Chart q F
      (simplicialTopCellHull M.complex s) := fun s =>
    { g := B.extension (a s)
      U := univ
      isOpen := isOpen_univ
      contains := subset_univ _
      regular := (B.extension_regular hq hreg _).contDiffOn
      agrees := by
        intro y hy
        rw [happly]
        unfold extension u
        rw [ha' s hy] }
  have hsub : ball z r ⊆ (D : Set (E d)) := by
    intro y hy
    exact (hmem y).mp (by rw [hfix y hy]; exact hball hy)
  let W : Ambient Ω := ⟨D,M,F,_,_,hK,hJ,him,z,r,hr,hsub,hball,fun _ hy => hfix _ hy⟩
  let R : Realized W q := {
    toRegularRealization := CellwiseLift.volume M hn F him hK hJ P hq
    enumeration := (CellwiseLift.enumeration M).2
    reference := fun _ => rfl
    agrees := CellwiseLift.agrees M hn F him hK P
    image := fun _ => rfl }
  exact ⟨W,R,fun i => ⟨a ((CellwiseLift.enumeration M).2 i),rfl⟩⟩

theorem finite (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedRegularBoundary (Ω : Set (E d)) q) :
    ∃ (W : Ambient Ω) (R : Realized W q), ∀ i, ContDiff ℝ q (R.mesh.T i).forward := by
  have hd' : 0 < d := by omega
  obtain ⟨A⟩ := P18.roughGauge_exists hd' hΩ hne (P18.regular_lipschitz (Ω := Ω) hq hr)
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨W,R,hf⟩ := regular_aux B hd' hq hΩ hne hr
  refine ⟨W,R,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hf i
  rw [ha]
  exact B.extension_regular hq hr _

theorem smooth (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedSmoothBoundary (Ω : Set (E d))) :
    ∃ (W : Ambient Ω) (R : Realized W 1),
      ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (R.mesh.T i).forward := by
  have hd' : 0 < d := by omega
  have hrm (l : ℕ) : HasOneSidedRegularBoundary (Ω : Set (E d)) l := by
    intro z hz
    obtain ⟨G,hG⟩ := hr z hz
    exact ⟨G,hG.of_le (WithTop.coe_le_coe.mpr (le_top : (l : ℕ∞) ≤ ⊤))⟩
  obtain ⟨A⟩ := P18.roughGauge_exists hd' hΩ hne (oneSided_lipschitz_of_C1 (hrm 1))
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨W,T,hcharts⟩ := regular_aux B hd' le_rfl hΩ hne (hrm 1)
  have hf (j : Fin T.mesh.n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (T.mesh.T j).forward := by
    obtain ⟨a,ha⟩ := hcharts j
    rw [ha]
    apply contDiff_infty.mpr
    intro l
    exact (B.extension_regular (Nat.succ_pos l) (hrm (l+1)) a).of_le
      (by exact_mod_cast Nat.le_succ l)
  exact ⟨W,T,hf⟩

end RitzPk.Completion.Public.ChartsV09
