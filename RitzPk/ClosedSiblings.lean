import RitzPk.Completion.Geometry.PersistentFrozenLocalization
import RitzPk.LocalizedSeries

/-!
# Closed sibling cells on the original compatible realization

Evaluate one barycentric coordinate after applying the same original
inverse chart. At scale h the resulting closed interval is [h, 2h].
Skipping a refinement level therefore separates the closed hosts. The
common limiting vertex has coordinate zero.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.AffineInterpolation RitzMain.Analysis.ScaleSelection Set Metric Filter
open PersistentReference PersistentFixed
open scoped Classical Topology Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R} {Seed : EnclosedSeed d k}

def siblingCoordinate (I : Grid.InitialReservoir R) (x : E d) : ℝ :=
  I.basis.coord (Fin.last d) ((I.subdivision.mesh.T I.cell).inverse x)

theorem coord_zero (I : Grid.InitialReservoir R) (hd : 0 < d) :
    I.basis.coord (Fin.last d) I.origin = 0 :=
  I.basis.coord_apply_ne (by simp [hd.ne'] : Fin.last d ≠ 0)

theorem coordinate_accumulation (I : Grid.InitialReservoir R) (hd : 0 < d) :
    siblingCoordinate I (accumulation I) = 0 := by
  unfold siblingCoordinate accumulation
  rw [(I.subdivision.mesh.T I.cell).leftInverse initial_origin_mem,coord_zero I hd]

theorem sibling_coord (I : Grid.InitialReservoir R) (hd : 0 < d) (m : ℕ) (z : E d) :
    I.basis.coord (Fin.last d) (siblingSimilarity I m z) =
      dyadic m * (1 + I.basis.coord (Fin.last d) z) := by
  let f := I.basis.coord (Fin.last d)
  have step (x y : E d) : f (x+y) = f.linear x + f y := f.map_vadd y x
  have diff (x : E d) : f.linear (x-I.origin) = f x := by
    simpa only [sub_add_cancel,show f I.origin = 0 from coord_zero I hd,add_zero] using
      (step (x-I.origin) I.origin).symm
  have he : siblingSimilarity I m z = dyadic m • (z-I.origin) +
      (dyadic m • (I.basis (Fin.last d)-I.origin) + I.origin) := by
    simp only [siblingSimilarity,cutPhysicalSimilarity_apply,siblingCenter,smul_sub]
    abel
  change f _ = dyadic m * (1 + f z)
  rw [he,step,step,map_smul,map_smul,diff,diff,show f I.origin = 0 from coord_zero I hd,
    show f (I.basis (Fin.last d)) = 1 from I.basis.coord_apply_eq _,smul_eq_mul,smul_eq_mul]
  ring

theorem anchor_interval (hd : 0 < d) {m : ℕ} (hm : 0 < m) {x : E d}
    (hx : x ∈ (anchorCell I m hm).cell) :
    siblingCoordinate I x ∈ Icc (dyadic m) (2*dyadic m) := by
  have href := (anchorCell I m hm).mapsInverse hx
  have he : (anchorCell I m hm).inverse = (I.subdivision.mesh.T I.cell).inverse := by
    unfold anchorCell
    rw [(anchorRaw I m).inverse_eq,anchor_parent,I.subdivision.inverse_eq]
  rw [he] at href
  have hset : siblingSimilarity I m '' affineBasisHull I.basis = (anchorCell I m hm).refCell := by
    simpa only [Nat.zero_add] using! siblingSimilarity_image (ReservoirState.start I) m hm
  rw [← hset] at href
  obtain ⟨z,hz,hzx⟩ := href
  have hl := coord_nonneg I.basis hz (Fin.last d)
  have hu : I.basis.coord (Fin.last d) z ≤ 1 := by
    rw [← I.basis.sum_coord_apply_eq_one z]
    exact Finset.single_le_sum (fun j _ => coord_nonneg I.basis hz j) (Finset.mem_univ _)
  rw [siblingCoordinate,← hzx,sibling_coord I hd]
  constructor <;> nlinarith only [hl,hu,dyadic_pos m]

theorem anchors_separated (hd : 0 < d) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (gap : m+2 ≤ n) :
    Disjoint (anchorCell I m hm).cell (anchorCell I n hn).cell := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have a := (anchor_interval hd hm hx).1
  have b := (anchor_interval hd hn hy).2
  have hl := dyadic_le_of_le gap
  have hd2 : dyadic (m+2) = dyadic m / 4 := by rw [dyadic,dyadic,pow_add]; ring
  linarith only [a,b,hl,hd2,dyadic_pos m]

end RitzPk.Completion.Geometry.PersistentFrozen
