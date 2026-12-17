import RitzPk.OrbitV9Hosts
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open GridLedger
variable {D : Bank I K} {G : LocalGrids I}

open QualitativeFlow RitzMain.Geometry.OrderedRefinement

open RitzPk.FitV8.Step (p P target site separate)
open Filter
open scoped Topology
variable {m a b : ℕ} {lo up κ : ℝ}

theorem accumulates_along (T : Chart I) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) {z : ℕ → E (n+1)} (hz : ∀ j, z j ∈ hostAt T (l j)) :
    Tendsto z atTop (𝓝 (chart T p)) := by
  have hu (j : ℕ) : ∃ u ∈ P (n+1), chart T (site (l j) 2 u) = z j := by
    obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := (host_image T (l j)).subset (hz j)
    exact ⟨u,hu,he⟩
  choose u hu he using hu
  have ht : Tendsto (fun j => site (l j) 2 (u j)) atTop (𝓝 (p : Transition.Point (n+1))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => p i + dyadic (l j) * 3) atTop (𝓝 (p i)) by
        simpa using ((dyadic_tendsto_zero.comp hl).mul_const 3).const_add (p i))
    · intro j
      have hi := (FitV8.Step.p_bounds i).2
      have h0 : 0 < 1/((↑(n+1):ℝ)+1) := by positivity
      simp only [site,Nat.cast_ofNat]
      exact le_add_of_nonneg_right (mul_nonneg (dyadic_pos (l j)).le (by linarith [((hu j).1 i).1]))
    · intro j
      have hi := (FitV8.Step.p_bounds i).1
      have h0 : 0 < 1/((↑(n+1):ℝ)+1) := by positivity
      simp only [site,Nat.cast_ofNat]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [((hu j).1 i).2]) (dyadic_pos (l j)).le)
  have hc : Continuous (chart T) := T.f.toAffineMap.continuous_of_finiteDimensional.comp
    (macroReferenceMap I.basis).continuous_of_finiteDimensional
  exact ((hc.tendsto _).comp ht).congr' (Eventually.of_forall he)

def Placed (D : Bank I K) (G : LocalGrids I) (j : ℕ) {m m' : ℕ} (r r' : ℕ)
    (X : Active I m) (Z : Active I m') : Prop :=
  ∃ a b, m+a = m' ∧ r+b = r' ∧ G.gap ≤ a ∧ a ≤ b ∧
    ∃ J : Jump X a b G.lo G.up G.κ, HEq Z (J.result D j) ∧
      (J.grid.mesh.T J.host).cell = chart D.chart '' target (n+1) m' 2 ∧
      (Z.subdivision.mesh.T Z.active).cell = chart D.chart '' target (n+1) m' 0 ∧
      packetAt D m' ⊆ interior (J.grid.mesh.T J.host).cell ∧
      ∀ s : simplicialTopCells (D.mesh (j+1)).complex,
        ((J.output D j).T (J.place D j s)).cell =
          physicalSectionScale (J.physicalShift D.chart) (dyadic m') ''
            simplicialTopCellHull (D.mesh (j+1)).complex s

theorem Uses.placed {j m' r r' : ℕ} {X : Active I m} {Z : Active I m'}
    (h : Uses D G j r r' X Z) : Placed D G j r r' X Z := by
  obtain ⟨a,b,rfl,rfl,ha,hb,J,he⟩ := h
  refine ⟨a,b,rfl,rfl,ha,hb,J,he,(J.host_eq_hostAt D.chart).trans (host_image _ _),
    reserve_image _ _,?_,J.place_cell D j⟩
  rw [J.host_eq_hostAt D.chart]
  exact packetAt_interior D _

theorem Recorded.physical {m r : ℕ → ℕ} {raw : ℕ → RawSubdivision R}
    (h : Recorded I k m r raw) :
    ∃ (S : EnclosedSeed (n+1) k) (hk : 0 < k) (K : S.CanonicalInputs hk)
      (D : Bank I K) (G : LocalGrids I) (X : ∀ j, Active I (m j)),
      (∀ j, (X j).subdivision = raw j) ∧
      Placed D G 0 0 (r 0) (Active.start I) (X 0) ∧
      (∀ j, Placed D G (j+1) (r j) (r (j+1)) (X j) (X (j+1))) ∧
      (∀ i j, i < j → Disjoint (hostAt D.chart (m i)) (hostAt D.chart (m j))) ∧
      (∀ z : ℕ → E (n+1), (∀ j, z j ∈ hostAt D.chart (m j)) →
        Tendsto z atTop (𝓝 (chart D.chart p))) := by
  obtain ⟨S,hk,K,D,G,X,hx,h0,hs⟩ := h
  have hm : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro i
    obtain ⟨a,b,ha,_,hg,_⟩ := hs i
    exact ha ▸ Nat.lt_add_of_pos_right (G.gap_pos.trans_le hg)
  exact ⟨S,hk,K,D,G,X,hx,h0.placed,fun j => (hs j).placed,
    fun _ _ hij => disjoint _ (hm hij),fun _ => accumulates_along _ hm.tendsto_atTop⟩

end RitzPk.Completion.Public.PolynomialHistory.Centered
