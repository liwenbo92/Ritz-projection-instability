import RitzPk.FoldV9Batch
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

structure Layer (Ω O : TopologicalSpace.Opens (E d)) (M : BoundaryFittedMesh O) (m : ℕ) where
  r : ℝ
  pos : 0 < r
  chart : (E d × ℝ) → E d
  regular : interior (closure (Ω : Set (E d))) = (Ω : Set (E d))
  cover : closure (Ω : Set (E d)) =
    M.complex.space ∪ ⋃ U : Steps.Tile M m, chart '' U.cell r
  lower : ∀ x ∈ frontier (O : Set (E d)), chart (x,-r) = x
  ends : chart '' (frontier (O : Set (E d)) ×ˢ ({0} : Set ℝ)) = frontier (Ω : Set (E d))
  metric : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ frontier (O : Set (E d)) ×ˢ Icc (-r) 0,
    ∀ y ∈ frontier (O : Set (E d)) ×ˢ Icc (-r) 0,
    dist (chart x) (chart y) ≤ C*dist x y ∧ dist x y ≤ C*dist (chart x) (chart y)
  edge : ∀ x ∈ frontier (O : Set (E d)) ×ˢ Icc (-r) 0,
    chart x ∈ closure (O : Set (E d)) → x.2 = -r
  meet : ∀ U : Steps.Tile M m, ∀ s ∈ M.complex.faces,
    chart '' U.cell r ∩ convexHull ℝ (s : Set (E d)) =
      convexHull ℝ ((if U.row.val = 0 then Steps.level U.pivot 0 else ∅) ∩ (s : Set (E d)))
  core_ne : (O : Set (E d)).Nonempty

namespace Layer
variable {M : BoundaryFittedMesh O} {m : ℕ} (L : Layer Ω O M m)

def base : E d →ᵃ[ℝ] (E d × ℝ) where
  toFun x := (x,-L.r)
  linear := LinearMap.id.prod 0
  map_vadd' := by intros; simp

def G (z : (E d × ℝ)) := if z.2 = -L.r then z.1 else L.chart z

def bed (s : (simplicialTopCells M.complex)) := L.base '' (s.val : Set (E d))
def band := frontier (O : Set (E d)) ×ˢ Icc (-L.r) 0

theorem bottom (x : E d) : L.G (L.base x) = x := if_pos rfl
theorem inj_base : Function.Injective L.base := fun _ _ h => congrArg Prod.fst h
theorem eq : EqOn L.G L.chart L.band := by
  rintro ⟨x,t⟩ ⟨hx,_⟩
  by_cases he : t = -L.r
  · subst t; exact (L.bottom x).trans (L.lower x hx).symm
  exact if_neg he

theorem image (S : Set (E d)) :
    L.G '' convexHull ℝ (L.base '' S) = convexHull ℝ S := by
  rw [← AffineMap.image_convexHull,image_image,show (fun x => L.G (L.base x)) = id from funext L.bottom,image_id]

theorem bed_cell (s : (simplicialTopCells M.complex)) :
    L.G '' convexHull ℝ (L.bed s) = simplicialTopCellHull M.complex s := L.image _

theorem stair (U : Steps.Tile M m) :
    convexHull ℝ (U.nodes L.r) = U.cell L.r := by
  obtain ⟨v,_,_,h,h'⟩ := U.simplex L.pos
  rw [h,h']

theorem sub (U : Steps.Tile M m) : U.cell L.r ⊆ L.band :=
  fun ⟨_,_⟩ hx => U.contains L.pos hx

theorem stair_cell (U : Steps.Tile M m) :
    L.G '' convexHull ℝ (U.nodes L.r) = L.chart '' U.cell L.r := by
  rw [L.stair]
  exact Set.image_congr (L.eq.mono (L.sub U))

theorem inj : InjOn L.chart L.band := by
  obtain ⟨_,_,h⟩ := L.metric
  intro x hx y hy e
  have t := (h x hx y hy).2
  rw [e,dist_self,mul_zero] at t
  exact dist_le_zero.mp t

theorem bed_chart (s : (simplicialTopCells M.complex)) : Nonempty (Chart L.G (L.bed s)) := by
  let v := physicalTopCellBasis M.complex s
  apply Chart.make (L.base ∘ v) (v.ind.map' L.base L.inj_base) (by simp) _
    (C := 1) one_pos
  · intro x hx y hy
    unfold bed at hx hy
    rw [← AffineMap.image_convexHull] at hx hy
    obtain ⟨x,_,rfl⟩ := hx
    obtain ⟨y,_,rfl⟩ := hy
    rw [L.bottom,L.bottom,Prod.dist_eq]
    change _ ≤ 1 * max (dist x y) (dist (-L.r) (-L.r)) ∧ _
    simp [base,dist_nonneg]
  rw [range_comp,bed]
  exact congrArg (Set.image L.base) (range_physicalTopCellBasis M.complex s).symm

theorem stair_chart (U : Steps.Tile M m) : Nonempty (Chart L.G (U.nodes L.r)) := by
  obtain ⟨v,hv,hc,he,_⟩ := U.simplex L.pos
  obtain ⟨C,hC,h⟩ := L.metric
  apply Chart.make v hv hc he hC
  rw [L.stair]
  intro x hx y hy
  rw [L.eq (L.sub U hx),L.eq (L.sub U hy)]
  exact h x (L.sub U hx) y (L.sub U hy)

end Layer
end RitzPk.FitV9.Tube.Fold
end
