import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RitzPk.CornerV5Simplex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace RitzPk.CornerV5
variable {m : ℕ}
local notation "I" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+2))

open Weights

open MeasureTheory Set

theorem thin_fiber {u v : Weights m} (hu : u.valid) (hv : v.valid) (hp : u.proj = v.proj)
    (ha : u.axis) (hb : v.base) {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    chart m (u.proj,z) ∈ thin m ε ↔ ε*u.w 0 ≤ z ∧ z ≤ ε*v.w 0 := by
  rw [thin_iff,← fill hu hv hp ha hb hε]
  simp only [point,(chart_inj m).eq_iff,Prod.mk.injEq]

def coordinates (m : ℕ) := LinearEquiv.ofBijective (chart m)
  ⟨chart_inj m,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=chart m) (by simp [Module.finrank_prod])).mp (chart_inj m)⟩

def squeeze (m : ℕ) (ε : ℝ) :=
  let e := coordinates m
  e.toLinearMap.comp ((LinearMap.prodMap LinearMap.id
    (ε • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))).comp e.symm.toLinearMap)

theorem squeeze_det (m : ℕ) (ε : ℝ) : (squeeze m ε).det = ε := by
  unfold squeeze
  dsimp only
  rw [LinearMap.det_conj,LinearMap.det_prodMap,LinearMap.det_smul]
  simp

theorem squeeze_point (ε : ℝ) (u : Weights m) :
    squeeze m ε (point 1 u) = point ε u := by
  unfold squeeze point
  rw [one_mul]
  change coordinates m (_, ε * (((coordinates m).symm (coordinates m (u.proj,u.w 0))).2)) = _
  simp [coordinates]

theorem thin_image (m : ℕ) (ε : ℝ) : thin m ε = squeeze m ε '' thin m 1 := by
  ext x
  rw [thin_iff]
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨_,(thin_iff _ _).mpr ⟨w,h,rfl⟩,squeeze_point _ _⟩
  rintro ⟨y,h,rfl⟩
  obtain ⟨w,hw,rfl⟩ := (thin_iff _ _).mp h
  exact ⟨w,hw,(squeeze_point _ _).symm⟩

theorem volume_pos (m : ℕ) : 0 < volume.real (thin m 1) := by
  have h : (interior (thin m 1)).Nonempty := by
    unfold thin
    rw [(convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top,
      affineSpan_convexHull,(independent one_pos).affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume h).trans_le
    (measure_mono interior_subset)).ne' (((finite_range _).isCompact_convexHull ℝ).measure_lt_top.ne)

theorem thin_volume (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    volume.real (thin m ε) = ε * volume.real (thin m 1) := by
  unfold Measure.real
  rw [thin_image m ε,Measure.addHaar_image_linearMap,squeeze_det,abs_of_pos hε,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hε.le]

end RitzPk.CornerV5
