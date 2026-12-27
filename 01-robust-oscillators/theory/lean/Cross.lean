import Threshold
/-!
The residual divided by the active width is singular when the width
vanishes. A continuous lower comparison J supplies an interior point
with a positive residual. The two intermediate-value steps require
neither a unique zero nor monotonicity of the residual itself.
-/
namespace Cross
open Set Rate Critical
noncomputable section
variable {w z T L R : ℝ} {s C : ℝ → ℝ}

theorem exists_after
    (H : Window w z T) (hr : 0 < R) (ht : R ≤ T)
    (hs : ContinuousOn s (Icc 0 R)) (hc : ContinuousOn C (Icc 0 R))
    (hp : ∀ b ∈ Icc 0 R, 0 < C b ∧ 0 ≤ s b ∧ s b ≤ b)
    (hint : ∀ b ∈ Ioo 0 R, s b < b) (hR : s R = R)
    (hL : L < C R * slope w z R)
    {a : ℝ} (ha : a ∈ Ioo 0 R) (start : s a = 0) :
    ∃ b ∈ Ico a R,
      L*(b-s b) ≤ C b*(threshold w z b-threshold w z (s b)) ∧
      (0 < s b → L*(b-s b) = C b*(threshold w z b-threshold w z (s b))) := by
  have W : Window w z R := ⟨H.hw,H.hwz,H.hz,hr,ht.trans H.hT⟩
  let F (b : ℝ) := C b * (threshold w z b - threshold w z (s b)) - L * (b - s b)
  let J (b : ℝ) := C b * (slope w z R - (z^2-w^2)*(R-s b)) - L
  have sub : Icc 0 R ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  have Fc : ContinuousOn F (Icc 0 R) := by
    have hmap : MapsTo s (Icc 0 R) (Icc 0 T) :=
      fun b h => ⟨(hp b h).2.1,(hp b h).2.2.trans (h.2.trans ht)⟩
    exact (hc.mul (((delta_cont H).mono sub).sub ((delta_cont H).comp hs hmap))).sub
      (continuousOn_const.mul (continuousOn_id.sub hs))
  have Jc : ContinuousOn J (Icc 0 R) :=
    (hc.mul (continuousOn_const.sub
      (continuousOn_const.mul (continuousOn_const.sub hs)))).sub continuousOn_const
  have edge : 0 < J R := by simpa [J,hR] using sub_pos.mpr hL
  have sufficient (b : ℝ) (hb : b ∈ Ioo 0 R) (h : 0 ≤ J b) : 0 ≤ F b := by
    obtain ⟨c,hs₀,_⟩ := hp b (Ioo_subset_Icc_self hb)
    have hsb := hint b hb
    obtain ⟨x,hx,e⟩ := secant W hs₀ hsb hb.2.le
    have hbnd := (speed w z T H.hw H.hwz H.hz H.ht H.hT x R
      (hs₀.trans_lt hx.1) (hx.2.le.trans hb.2.le) ht).2
    have gap : 0 ≤ z^2-w^2 := sub_nonneg.mpr (pow_le_pow_left₀ H.hw.le H.hwz.le 2)
    have cmp : slope w z R - (z^2-w^2)*(R-s b) ≤ slope w z x := by
      linarith only [hbnd,mul_nonneg gap (sub_nonneg.mpr hx.1.le)]
    have bound : L ≤ C b * slope w z x :=
      (sub_nonneg.mp h).trans (mul_le_mul_of_nonneg_left cmp c.le)
    unfold F
    rw [e,← mul_assoc]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hsb.le))
  rcases le_or_gt 0 (F a) with h|h
  · exact ⟨a,⟨le_rfl,ha.2⟩,sub_nonneg.mp h,fun k => False.elim ((ne_of_gt k) start)⟩
  have ja : J a < 0 := lt_of_not_ge (fun q => (not_le.mpr h) (sufficient a ha q))
  obtain ⟨u,hu,q⟩ := intermediate_value_Icc ha.2.le
    (Jc.mono (Icc_subset_Icc ha.1.le le_rfl)) (show 0 ∈ Icc _ _ from ⟨ja.le,edge.le⟩)
  have huR : u < R := hu.2.lt_of_ne (fun hu' => edge.ne (q.symm.trans (congrArg J hu')))
  have fu := sufficient u ⟨ha.1.trans_le hu.1,huR⟩ q.ge
  obtain ⟨b,hb,e⟩ := intermediate_value_Icc hu.1
    (Fc.mono (Icc_subset_Icc ha.1.le huR.le)) (show 0 ∈ Icc _ _ from ⟨h.le,fu⟩)
  have he := (sub_eq_zero.mp e).symm
  exact ⟨b,⟨hb.1,hb.2.trans_lt huR⟩,he.le,fun _ => he⟩

theorem exists_switch
    (H : Window w z T) (hr : 0 < R) (ht : R ≤ T)
    (hs : ContinuousOn s (Icc 0 R)) (hc : ContinuousOn C (Icc 0 R))
    (hp : ∀ b ∈ Icc 0 R, 0 < C b ∧ 0 ≤ s b ∧ s b ≤ b)
    (hint : ∀ b ∈ Ioo 0 R, s b < b) (hR : s R = R)
    (hL : L < C R * slope w z R)
    (b0 : ℝ) (hb0 : b0 ∈ Ioo 0 R) (hstart : s b0 = 0) :
    ∃ b ∈ Ioo 0 R, b0 ≤ b ∧
      L*(b-s b) ≤ C b*(threshold w z b-threshold w z (s b)) ∧
      (0 < s b → L*(b-s b) = C b*(threshold w z b-threshold w z (s b))) := by
  obtain ⟨b,hb,e⟩ := exists_after H hr ht hs hc hp hint hR hL hb0 hstart
  exact ⟨b,⟨hb0.1.trans_le hb.1,hb.2⟩,hb.1,e⟩
#print axioms exists_after
#print axioms exists_switch
end
end Cross
