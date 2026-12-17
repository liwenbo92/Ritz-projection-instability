import RitzPk.Completion.Planar.GeometryData
import RitzPk.Seeds.PlanarFullIntersections

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace RitzPk.Completion.Planar
open RitzPk.PlanarGeometry

/-- Every entry of the literal finite leading-sign certificate stays
positive below 2/3. The quadratic entries are positive multiples of
(1-alpha)^2; the linear entries use 1-alpha or 2/3-alpha. -/
theorem full_leading_positive_fixed_alpha (alpha : ℝ) (ha' : alpha < 2/3)
    (i : FullSignIndex) : 0 < ARed alpha i := by
  exact ARed_positive_lt_two_thirds alpha ha' i

/-- The original u/eta/zeta/epsilon factorization proof at a fixed
positive center. The u radius may depend on that center. -/
theorem full_sign_parameters_fixed_alpha (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) :
    ∃ U > 0, ∀ u, 0 < u → u < U →
      ∃ H > 0, ∀ eta, 0 < eta → eta < H →
        ∃ Z > 0, ∀ zeta, 0 < zeta → zeta < Z →
          ∃ B > 0, ∀ epsilon, 0 < epsilon → epsilon < B →
            FullSigns alpha u eta zeta epsilon := by
  have hU0 (i : FullSignIndex) : 0 < URed alpha 0 i := by
    rw [full_a_factor]
    exact mul_pos (pow_pos ha _) (full_leading_positive_fixed_alpha alpha ha' i)
  obtain ⟨U, hU, hu⟩ := finite_positive_near_zero
    (fun (i : FullSignIndex) u => URed alpha u i)
    (URed_continuous alpha) hU0
  refine ⟨U, hU, ?_⟩
  intro u hup huU
  have hH0 (i : FullSignIndex) : 0 < HRed alpha u 0 i := by
    rw [full_u_factor]
    exact mul_pos (pow_pos hup _) (hu u hup huU i)
  obtain ⟨H, hH, heta⟩ := finite_positive_near_zero
    (fun (i : FullSignIndex) eta => HRed alpha u eta i)
    (HRed_continuous alpha u) hH0
  refine ⟨H, hH, ?_⟩
  intro eta he heH
  have hZ0 (i : FullSignIndex) : 0 < ZRed alpha u eta 0 i := by
    rw [full_h_factor]
    exact mul_pos (pow_pos he _) (heta eta he heH i)
  obtain ⟨Z, hZ, hzeta⟩ := finite_positive_near_zero
    (fun (i : FullSignIndex) zeta => ZRed alpha u eta zeta i)
    (ZRed_continuous alpha u eta) hZ0
  refine ⟨Z, hZ, ?_⟩
  intro zeta hz hzZ
  have hB0 (i : FullSignIndex) : 0 < ERed alpha u eta zeta 0 i := by
    rw [full_z_factor]
    exact mul_pos (pow_pos hz _) (hzeta zeta hz hzZ i)
  obtain ⟨B, hB, hepsilon⟩ := finite_positive_near_zero
    (fun (i : FullSignIndex) epsilon => ERed alpha u eta zeta epsilon i)
    (ERed_continuous alpha u eta zeta) hB0
  refine ⟨B, hB, ?_⟩
  intro epsilon ht htB i
  rw [fullDet_factor]
  exact mul_pos (pow_pos ht _) (hepsilon epsilon ht htB i)

variable {alpha : ℝ}

/-- Cofinal actual geometry and the complete inherited sign certificate
at one common tuple. Every intersection occurs before the next parameter
is chosen; later widths are evaluated at those same earlier values. -/
theorem signedGeometryWindow_exists (hgeometry : GeometryCenter alpha) :
    ∃ U > 0, ∀ u, 0 < u → u < U →
      ∃ H > 0, ∀ eta, 0 < eta → eta < H →
        ∃ Z > 0, ∀ zeta, 0 < zeta → zeta < Z →
          ∃ B > 0, ∀ epsilon, 0 < epsilon → epsilon < B →
            FullSigns alpha u eta zeta epsilon ∧
              Nonempty (PhysicalModel alpha ⟨u, eta, zeta, epsilon⟩) := by
  have ha' : alpha < 2/3 := by linarith [hgeometry.small]
  obtain ⟨Us, hUs, huSign⟩ :=
    full_sign_parameters_fixed_alpha alpha hgeometry.positive ha'
  obtain ⟨Ug, hUg, _, huModel⟩ := hgeometry.windows
  refine ⟨min Us Ug, lt_min hUs hUg, ?_⟩
  intro u hu huU
  obtain ⟨Hs, hHs, hetaSign⟩ := huSign u hu (huU.trans_le (min_le_left _ _))
  obtain ⟨Hg, hHg, hetaModel⟩ := huModel u hu (huU.trans_le (min_le_right _ _))
  refine ⟨min Hs Hg, lt_min hHs hHg, ?_⟩
  intro eta heta hetaH
  obtain ⟨Zs, hZs, hzetaSign⟩ := hetaSign eta heta (hetaH.trans_le (min_le_left _ _))
  obtain ⟨Zg, hZg, hzetaModel⟩ := hetaModel eta heta (hetaH.trans_le (min_le_right _ _))
  refine ⟨min Zs Zg, lt_min hZs hZg, ?_⟩
  intro zeta hzeta hzetaZ
  obtain ⟨Bs, hBs, hepsilonSign⟩ := hzetaSign zeta hzeta (hzetaZ.trans_le (min_le_left _ _))
  obtain ⟨Bg, hBg, hepsilonModel⟩ := hzetaModel zeta hzeta (hzetaZ.trans_le (min_le_right _ _))
  refine ⟨min Bs Bg, lt_min hBs hBg, ?_⟩
  intro epsilon hepsilon hepsilonB
  exact ⟨hepsilonSign epsilon hepsilon (hepsilonB.trans_le (min_le_left _ _)),
    hepsilonModel epsilon hepsilon (hepsilonB.trans_le (min_le_right _ _))⟩

end RitzPk.Completion.Planar
