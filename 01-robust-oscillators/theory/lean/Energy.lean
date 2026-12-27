import Saturation

/-! Among all inputs attaining the optimal absolute separation, some
one-switch pulse has least command energy. This includes all degeneracies. -/
namespace Energy
open Set Rate Obstruction MeasureTheory Saddle Saturation Solve
open Critical (threshold)
noncomputable section
variable {w z T ρ L s b c e : ℝ}

theorem contact (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L)
    (h : Contact w z T ρ L s b c e) : minimal w z T ρ L s b := by
  obtain ⟨C,hC,ha,hh,hi,hk,hj⟩ := h.cert
  obtain ⟨f,g,hf,hg,hfr,hgr,hfc,hge,hzr,hn,hp⟩ :=
    Witness.exists_pair H hL h.hs h.hsb h.hbc h.hce h.he hC ha hh hi hk hj
  obtain ⟨hu,eq,goal⟩ := Saddle.optimal H hρ hL h.hs h.hsb.le h.hbc
    (h.hce.trans h.he) (h.hbc.trans h.hce) h.he h.hx h.hy
    hf hg hfr hgr hfc hge hzr hn hp
  have hb := h.hbc.trans (h.hce.trans h.he)
  have nz := Saturation.strict H hr h.hs h.hsb hb hf hg
    (fun r a => hfr r ⟨a.1,a.2.trans h.hbc⟩)
    (fun r a => hgr r ⟨a.1,a.2.trans (h.hbc.trans h.hce)⟩) hn hp
  apply Saturation.build H h.hs h.hsb.le hb ⟨hu,goal⟩
  intro v hv
  exact saturation H hL hf hg hzr hn hp nz hv.1 (eq.ge.trans (hv.2 f g hf hg))

theorem one_way (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hb : b ∈ Icc 0 T) (hd : threshold w z b = ρ) (hl : Rate.slope w z b ≤ L) :
    minimal w z T ρ L b b := by
  obtain ⟨f,g,hf,hg,hfr,hgr,hfc,hge,hzr,hn,hp⟩ :=
    Witness.degenerate H hL hb.1 hb.2 hl hd.symm
  obtain ⟨hu,eq,goal⟩ := Saddle.optimal H hρ hL hb.1 le_rfl le_rfl hb.2
    le_rfl hb.2 rfl rfl hf hg hfr hgr hfc hge hzr hn hp
  have nz : ∀ r ∈ Ioc b T, r ≠ b → field w z f g r ≠ 0 := by
    intro r h _
    have hr : r ∈ Icc 0 T := ⟨hb.1.trans h.1.le,h.2⟩
    have gap := strict_d H hb hr h.1
    rw [hd] at gap
    have hz := Rate.pos z r (H.hw.trans H.hwz) H.hz (hb.1.trans_lt h.1) (h.2.trans H.hT)
    have hw := Rate.pos w r H.hw (H.hwz.le.trans H.hz) (hb.1.trans_lt h.1) (h.2.trans H.hT)
    have j := mul_lt_mul_of_pos_right gap (add_pos hw hz)
    rw [delta_id H hr] at j
    unfold field
    rw [hfc r ⟨h.1.le,h.2⟩,hge (h.1.trans_le h.2) r ⟨h.1.le,h.2⟩]
    exact ne_of_gt (by linarith only [j])
  apply Saturation.build H hb.1 le_rfl hb.2 ⟨hu,goal⟩
  intro v hv
  exact saturation H hL hf hg hzr hn hp nz hv.1 (eq.ge.trans (hv.2 f g hf hg))

theorem off (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L)
    (hh : hidden w z T ρ L) : minimal w z T ρ L T T := by
  have hw : Optimal.wins w z T ρ L T T := by
    refine ⟨legal_pulse _ _ _,?_⟩
    intro f g hf hg
    rw [(value_zero H hρ hr hL).mpr hh,← field_integral _ _ H.ht hL hf hg _ (legal_pulse T T T).1]
    apply intervalIntegral.integral_nonneg H.ht.le
    intro r hr
    simp [pulse,hr.2]
  apply Saturation.build H H.ht.le le_rfl le_rfl hw
  intro v _
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=T))] with r hr
  simp only [pulse,if_pos hr.2,zero_pow (by norm_num : 2 ≠ 0)]
  exact sq_nonneg _

theorem minimum (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L) :
    ∃ s b, 0 ≤ s ∧ s ≤ b ∧ b ≤ T ∧ minimal w z T ρ L s b := by
  rcases hρ.eq_or_lt with h|h
  · have hd : threshold w z 0 = ρ := by simp [← h,threshold,G]
    have hl : Rate.slope w z 0 ≤ L := by simpa [Rate.slope,Critical.wronskian,Obstruction.G] using hL
    exact ⟨0,0,le_rfl,le_rfl,H.ht.le,Energy.one_way H hρ hL ⟨le_rfl,H.ht.le⟩ hd hl⟩
  obtain ⟨R,hR,hd,ha⟩ := radius H hρ
  have p : 0 < R := by
    apply lt_of_le_of_ne hR.1
    intro he
    rcases ha with heq|heq
    · exact H.ht.ne (he.trans heq)
    · rw [← he] at heq
      exact h.ne (by simpa [threshold,G] using heq)
  rcases lt_or_ge L (cutoff w z R ρ) with hl|hl
  · have sol : ∃ b x, root w z T ρ L b x := by
      rcases hL.eq_or_lt with hz|hz
      · subst L
        exact zero_case H h hr p hR.2 hd ha
      exact positive H h hr hz p hR.2 hd ha hl
    obtain ⟨b,x,bt,_,_,r⟩ := sol
    exact ⟨_,b,r.hs,r.hsb.le,bt.2,contact H hρ hr hL r⟩
  · rcases ha with ht|ht
    · subst R
      exact ⟨T,T,H.ht.le,le_rfl,le_rfl,Energy.off H hρ hr hL ⟨hd,hl⟩⟩
    · rw [cutoff,factor,ht,div_self (sub_pos.mpr hr).ne',one_mul] at hl
      exact ⟨R,R,hR.1,le_rfl,hR.2,Energy.one_way H hρ hL hR ht hl⟩

#print axioms contact
#print axioms one_way
#print axioms off
#print axioms minimum
end
end Energy
