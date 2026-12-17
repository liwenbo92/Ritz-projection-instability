import RitzPk.MotionV9Family
import RitzPk.Completion.HighDim.Spectral
import RitzPk.ValueV9Plane
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators

theorem proposition_5_1 (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    ∃ (S : EnclosedSeed d k) (t : ℝ), 0 < t ∧ t < 1/8 ∧
      (∀ i, (S.geometry.child i).ratio = t ∧ S.frozen.β i = 1) ∧
      (∑ i, (S.geometry.child i).ratio^(d-2)) = 3 ∧
      (∑ i, (S.geometry.child i).ratio^(d-2) * |S.frozen.β i| *
        (S.geometry.child i).ratio) = 3*t ∧ 3*t < 1 ∧
      let R := S.geometry.responseFrame S.traceGeometry k S.frozen.compactCells S.frozen.traceGate
      Nonempty (ExpandingPair (childSum (R.transfer R.stationaryResponse)
        (fun i => (S.geometry.child i).ratio^(d-2)))) := by
  obtain ⟨p⟩ := packetParameters_exists d k hd hk
  obtain ⟨Q, ⟨B⟩⟩ := preparedMaterial_exists d k p
  obtain ⟨N⟩ := normalMaterial_exists Q
  obtain ⟨R⟩ := fullPortReadout_exists Q
  obtain ⟨P⟩ := kernelPortIdentity_exists Q N R
  obtain ⟨T⟩ := fullBoundaryTrial_exists Q N R P
  obtain ⟨h, C, hh, hexpand⟩ := select_expanding_member Q N R P T B
  have hr (i : Fin C.G.count) : (C.G.child i).ratio = p.ratio := by
    obtain ⟨j,rfl⟩ := C.childIndex.surjective i
    rw [C.childRatio,Q.childRatio]
  have hw : (∑ i, (C.G.child i).ratio^(d-2)) = 3 := C.physical_weight_sum
  have hM : (8:ℝ) < (p.M : ℝ) := by exact_mod_cast p.eight_lt
  have hpos : 0 < p.ratio := inv_pos.mpr (by linarith)
  have ht : p.ratio < 1/8 := by
    unfold PacketParameters.ratio
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hM
  refine ⟨C.enclosed hexpand,p.ratio,hpos,ht,fun i => ⟨hr i,rfl⟩,hw,?_,by linarith,?_⟩
  · change (∑ i, (C.G.child i).ratio^(d-2)*|(1:ℝ)| * (C.G.child i).ratio) = _
    simp only [abs_one,mul_one]
    conv_lhs => arg 2; ext i; arg 2; rw [hr i]
    rw [← Finset.sum_mul,hw]
  · obtain ⟨v⟩ := hexpand
    exact ⟨transportExpandingPair C.trace C.M C.physicalTransfer C.M_conjugacy v⟩

end RitzPk.Completion.HighDim
