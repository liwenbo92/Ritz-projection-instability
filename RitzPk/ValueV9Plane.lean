import RitzPk.Completion.Planar.Spectrum
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology

theorem proposition_4_1 (k : ℕ) (hk : 0 < k) :
    ∃ (alpha : ℝ) (p : Parameters) (R : PhysicalModel alpha p) (C : EndpointCalibration k)
      (V : FullBellmanValue (alpha := alpha) hk),
      alpha < 1/3 ∧ Positive alpha p ∧
      (∀ t ∈ Icc (0 : ℝ) alpha,
        endpointDimension k/2 ≤ endpointSign k*lineValue (lineDerivative C.Kone) t) ∧
      (5/3 : ℝ)*alpha/(2*endpointRate alpha*(1+endpointRate alpha)) ≤
        endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val ∧
      0 < endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val ∧
      (∀ (q : lineAnchor k 1) (c : lineAnchor k 0)
          (b : endpointZeroBlock k (linePoint 0) (linePoint 1)) (F : lineAnchor k alpha),
        V.P (0,q,c,b) (F,0,0,0) = lineValue q.val 0 *
          (((5/3:ℝ)*alpha/(endpointDimension k*endpointRate alpha))*
            ∫ r in (0:ℝ)..1, Real.rpow r (endpointRate alpha)*
              lineValue (lineDerivative F.val) (alpha*(1-r)))) ∧
      (Module.finrank ℝ (PlanarState k alpha) : ℝ) <
        coefficientTrace (X := PlanarState k alpha) (coordinateAggregate R hk) ∧
      (∀ z, R.aggregate k hk z =
        (R.response k hk).transfer (R.response k hk).stationaryResponse (R.childIndex 0) z +
        ((-1:ℝ)^(k+1)) •
        (R.response k hk).transfer (R.response k hk).stationaryResponse (R.childIndex 1) z) ∧
      Nonempty (ExpandingPair (X := R.geometry.Trace R.traceGeometry k) (R.aggregate k hk)) := by
  obtain ⟨C⟩ := endpointCalibration_exists k hk
  obtain ⟨A, hA, hgeometry⟩ := geometryWindow_exists
  obtain ⟨alpha, ha, haA, ham, hsign, margin⟩ := positive_center_below_with_margin k hk C A hA
  have ha' : alpha < 2/3 := by linarith
  have hω := endpointRate_pos ha'
  have hb := lt_of_lt_of_le (by positivity) margin
  obtain ⟨L,hA⟩ := physicalRows_exists k hk alpha ha ha' (hgeometry alpha ha haA) C
  obtain ⟨A⟩ := hA
  have hdelta : 0 < 1-alpha := by linarith
  have hneg := eventual_negative_trace_defect
    (fun j => (L.sequence.parameters j).u*physicalTraceDefect (L.sequence.model j) hk)
    (endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val)
    (1-alpha) hb hdelta (scaled_trace_defect_tendsto hk C L A)
  obtain ⟨j,hj⟩ := hneg.exists
  let R := L.sequence.model j
  have hex : Nonempty (ExpandingPair (X := PlanarState k alpha) (coordinateAggregate R hk)) :=
    expandingPair_of_trace (X := PlanarState k alpha) _ (trace_gt_of_negative_defect R hk hj)
  refine ⟨alpha,L.sequence.parameters j,R,C,L.value,ham,R.positive,hsign,margin,hb,?_,
    trace_gt_of_negative_defect R hk hj,?_,actual_expanding_of_coordinate R hk hex⟩
  · intro q c b F
    exact mixed_value_identity hk ha ha' C L.value q c b F
  · intro z
    exact R.aggregate_two_child_split hk z

end RitzPk.Completion.Planar
