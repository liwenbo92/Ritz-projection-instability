import RitzPk.PlaceV5Bound
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32)

theorem seed_card (m : ℕ) : (seed m).card = m+2+1 := by
  have h : Function.Injective (core (m:=m)) := by
    intro i j
    simp [core]
  rw [seed,card_image_of_injective _ h]
  simp [Nat.add_assoc]

theorem all_bounds (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ s : Finset (Nodes m), s.card = m+2+1 →
      AffineIndependent ℝ (fun i : s => loc 0 i.val) →
      ∀ p : E (m+2) →ᵃ[ℝ] ℝ, (∀ i ∈ s, ‖p (loc t i)‖ ≤ 3) →
      ‖p.linear.toContinuousLinearMap‖ ≤ C := by
  let S := {s : Finset (Nodes m) // s.card = m+2+1 ∧
    AffineIndependent ℝ (fun i : s => loc 0 i.val)}
  have h (s : S) := uniform_cell s.val s.property.1 s.property.2
  choose c _ hc using h
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr hc] with t ht
  intro s hs ha p hp
  let i : S := ⟨s,hs,ha⟩
  exact (ht i p hp).trans ((hC (Set.mem_range_self i)).trans (by linarith [le_abs_self C]))

theorem image_count {ι W : Type} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {v : ι → W} {p : ι → ℕ} {s : Finset ι} (hs : Legal v p s) :
    (s.image v).card = s.card := by
  apply card_image_of_injOn
  intro i hi j hj he
  exact congrArg Subtype.val (hs.indep.injective (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) he)

theorem trial_grad (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ht : 0 < t, ∀ hu : t ≤ 11/32,
      ∀ s : simplicialTopCells (mesh m ht hu).complex,
      ‖(physicalCellNodalAffine (mesh m ht hu).complex (datum 1 (-2)) s).linear.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := all_bounds m
  refine ⟨max C ‖trial m‖,lt_max_of_lt_left hC,?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (by norm_num : (0:ℝ) < 11/32)).filter_mono nhdsWithin_le_nhds] with t hh ht'
  intro ht hu s
  let p := physicalCellNodalAffine (mesh m ht hu).complex (datum 1 (-2)) s
  letI : DecidableEq (E (m+2)) := fun _ _ => Classical.propDecidable _
  obtain ⟨u,hs,heq⟩ := extract (v:=loc (m:=m) t) (p:=priority) s.property.1
  have hc := (image_count hs).symm.trans ((congrArg Finset.card heq).trans s.property.2)
  have hv (i) (hi : i ∈ u) : p (loc t i) = datum 1 (-2) (loc t i) :=
    physicalCellNodalAffine_at_vertex _ _ _ (heq ▸ mem_image_of_mem _ hi)
  by_cases hsub : seed m ⊆ u
  · have he (j : Option (Option (Fin (m+1)))) :
        p (vertex t j) = datum 1 (-2) (vertex t j) :=
      hv (core j) (hsub (mem_image_of_mem _ (mem_univ _)))
    let q := (trial m).toLinearMap.toAffineMap + AffineMap.const ℝ (E (m+2)) (-11/5)
    have hp : p = q := by
      have ha := (independent (m:=m) ht).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simp [Nat.add_assoc])
      apply AffineMap.ext_on ha
      rintro _ ⟨j,rfl⟩
      rw [he]
      change _ = trial m (vertex t j) + -11/5
      obtain ⟨a,b,c⟩ := values m 1 (-2) t
      obtain ⟨x,y,z⟩ := trial_data m t
      rcases j with _|(_|i) <;> simp only [vertex,a,b,c]
      · linarith
      · linarith
      linarith [z i]
    change ‖p.linear.toContinuousLinearMap‖ ≤ _
    have hq : q.linear.toContinuousLinearMap = trial m := by ext; simp [q]
    rw [hp,hq]
    exact le_max_right _ _
  apply le_trans _ (le_max_left _ _)
  apply hh u hc (thick_independent ht ht' hs hsub) p
  intro i hi
  rw [hv i hi]
  simp only [datum,up,down,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> norm_num

end RitzPk.CornerV5.Placing
