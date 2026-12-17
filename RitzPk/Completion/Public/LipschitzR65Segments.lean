import RitzPk.Completion.Public.LipschitzR65Carriers

/-! Assemble every finite group of consecutive layers with a single
uniform cost. This includes the thick body and the separate first strips. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry FixedFlowHeight QualitativeFlow
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

set_option maxHeartbeats 2800000 in
theorem segments (hd : 0 < d) (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (L : ℝ≥0) (K : ℝ) (hK : 0 < K) : ∃ C, SegmentSupply P Q L K C := by
  obtain ⟨J,hJ,hcol⟩ := column_estimates P Q hd L hK
  obtain ⟨C,hC,hL,hband⟩ := band_selection P hK hJ
  refine ⟨C,hC,hL,?_⟩
  intro m W a b U hab hb hrange hs
  let f := W.time U
  have cov := W.covers hab hb
  have hm := (dyadicTime_strict m) hab
  have left (p) (hp : p ∈ frontier (P.proxy : Set (E d))) :
      f p (dyadicTime m a) = U a p := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov (show (p,dyadicTime m a) ∈ _ from
      ⟨hp,left_mem_Icc.mpr hm.le⟩))
    obtain ⟨ha,hb',x,hx,he⟩ := W.active_mem hi
    have h₁ : columnFoot (W.c i).p x = p := congrArg Prod.fst he
    have h₂ : ((W.c i).place x).2 = dyadicTime m a := congrArg Prod.snd he
    obtain ⟨hj,ht⟩ := (W.c i).start hx ha h₂
    obtain ⟨l,hl⟩ := (hs _ ha hb').lowAffine (W.c i).F
    obtain ⟨r,hn,hf⟩ := W.piece U i
    rw [← h₁,← h₂,← hj]
    exact (hf x hx).trans (hn.bottom l hl x hx ht)
  have right (p) (hp : p ∈ frontier (P.proxy : Set (E d))) :
      f p (dyadicTime m b) = U b p := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov (show (p,dyadicTime m b) ∈ _ from
      ⟨hp,right_mem_Icc.mpr hm.le⟩))
    obtain ⟨ha,hb',x,hx,he⟩ := W.active_mem hi
    have h₁ : columnFoot (W.c i).p x = p := congrArg Prod.fst he
    have h₂ : ((W.c i).place x).2 = dyadicTime m b := congrArg Prod.snd he
    obtain ⟨hj,ht⟩ := (W.c i).finish_time hx hb' h₂
    obtain ⟨l,hl⟩ := (hs _ ha hb').highAffine (W.c i).F
    obtain ⟨r,hn,hf⟩ := W.piece U i
    rw [← h₁,← h₂,← hj]
    exact (hf x hx).trans (hn.top l hl x hx ht)
  have local_pair (i : Fin W.n) (p q : E d) (s t : ℝ)
      (hx' : (p,s) ∈ W.active a b i) (hy' : (q,t) ∈ W.active a b i) :
      dist (f p s) (f q t) ≤ J*(dist p q + |s-t|) ∧
        (p = q → s ≤ t → t-s ≤ K*(f q t-f p s)) := by
    obtain ⟨ha,hb',x,hx,he⟩ := W.active_mem hx'
    obtain ⟨_,_,y,hy,hg⟩ := W.active_mem hy'
    let c := W.c i
    obtain ⟨l,hn,hf⟩ := W.piece U i
    have h := hs _ ha hb'
    obtain ⟨hu,hl⟩ := hcol c.p (U c.j.val) (U (c.j.val+1)) l
      h.lowLip h.highLip h.gap hn x hx y hy
    have hpx : columnFoot c.p x = p := congrArg Prod.fst he
    have hqy : columnFoot c.p y = q := congrArg Prod.fst hg
    have hsx : (c.place x).2 = s := congrArg Prod.snd he
    have hty : (c.place y).2 = t := congrArg Prod.snd hg
    have hv : t-s = heightScale m*((c.p.param y).2-(c.p.param x).2) := by
      rw [← hsx,← hty]
      change (dyadicTime m c.j.val + (c.p.param y).2 * heightScale m) -
        (dyadicTime m c.j.val + (c.p.param x).2 * heightScale m) = _
      ring
    have hxv : f p s = l x := by rw [← hpx,← hsx]; exact hf x hx
    have hyv : f q t = l y := by rw [← hqy,← hty]; exact hf y hy
    rw [hxv,hyv]
    constructor
    · rw [Real.dist_eq,abs_sub_comm s t,hv,abs_mul,abs_of_pos (heightScale_pos m),
        abs_sub_comm (c.p.param y).2,← hpx,← hqy]
      exact hu
    intro heq hst
    have htime : (c.p.param x).2 ≤ (c.p.param y).2 := by
      apply sub_nonneg.mp
      apply le_of_mul_le_mul_left _ (heightScale_pos m)
      rw [mul_zero,← hv]
      exact sub_nonneg.mpr hst
    exact hv.trans_le (hl (hpx.trans (heq.trans hqy.symm)) htime)
  have hv (i) (p) (s t) (hs' : (p,s) ∈ W.active a b i) (ht' : (p,t) ∈ W.active a b i)
      (hle : s ≤ t) : Rise K J (f p) s t := by
    obtain ⟨hu,hl⟩ := local_pair i p p s t hs' ht'
    rw [dist_self,zero_add,abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr hle),
      dist_comm,Real.dist_eq] at hu
    exact ⟨hl rfl hle,(le_abs_self _).trans hu⟩
  have hh (i) (p q) (t) (hs' : (p,t) ∈ W.active a b i) (ht' : (q,t) ∈ W.active a b i) :
      dist (f p t) (f q t) ≤ J * dist p q := by
    simpa only [sub_self,abs_zero,add_zero] using (local_pair i p q t t hs' ht').1
  obtain ⟨H,he⟩ := hband (u := U a) (v := U b) f (W.active a b) hm.le
    (W.closed (a := a) (b := b)) cov left right hrange hv hh
  refine ⟨H,input P m U,?_⟩
  rw [he]
  exact fun _ _ _ _ => rfl

end RitzPk.Completion.Public.Annular
