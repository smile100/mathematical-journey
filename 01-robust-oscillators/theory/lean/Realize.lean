import Select
import Witness
import Balanced
import Envelope

/-! Contact equations imply a global saddle, and at least one contact
or limiting (unipolar or zero) pulse exists for every set of parameters. -/
namespace Solve
open Set Real Rate Critical Obstruction Arc MeasureTheory Saddle
noncomputable section
variable {w z T ρ L R b x s c e : ℝ}

def exactAt (w z T ρ L s b c e : ℝ) : Prop :=
  value w z T ρ L = Formula.score w z T ρ L s b c e ∧
  (threshold w z T ≤ ρ → e = T ∧ b = Mass.b z T s T ∧ c = Mass.c w z T s T)

theorem pack (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (he : e ≤ T)
    (hx : (∫ r in s..b, G w r) = ∫ r in b..c, G w r)
    (hy : (∫ r in s..b, G z r) = ∫ r in b..e, G z r)
    (gains : ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧
      (∀ r ∈ Icc s c, f r = f b - L*(r-b)) ∧
      (∀ r ∈ Icc s e, g r = g b + L*(r-b)) ∧
      (∀ r ∈ Icc c T, f r = 1-ρ) ∧
      (e < T → ∀ r ∈ Icc e T, g r = 1+ρ) ∧
      (∀ r ∈ Icc 0 s, field w z f g r = 0) ∧
      (∀ r ∈ Icc s b, field w z f g r ≤ 0) ∧
      (∀ r ∈ Icc b T, 0 ≤ field w z f g r)) :
    exactAt w z T ρ L s b c e := by
  obtain ⟨f,g,hf,hg,hfr,hgr,hfc,hge,hzr,hn,hp⟩ := gains
  have hbe := hbc.trans hce
  refine ⟨Formula.exact H hρ hL hs hsb hbc (hce.trans he) hbe he hx hy
    hf hg hfr hgr hfc hge hzr hn hp,?_⟩
  intro ha
  obtain ⟨et,eq⟩ := Balanced.high (f:=f) (g:=g) H ha hs hsb hbe he hy
    (fun r hr => hfc r ⟨hce.trans hr.1,hr.2⟩) hge (fun r hr => hp r ⟨hbe.trans hr.1,hr.2⟩)
  exact ⟨et,eq,Balanced.cut H hs hsb hbc (hce.trans he) hx eq⟩

theorem contact_exact (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (h : Contact w z T ρ L s b c e) : exactAt w z T ρ L s b c e := by
  obtain ⟨C,hC,ha,hh,hi,hk,hj⟩ := h.cert
  exact pack H hρ hL h.hs h.hsb.le h.hbc h.hce h.he h.hx h.hy
    (Witness.exists_pair H hL h.hs h.hsb h.hbc h.hce h.he hC ha hh hi hk hj)

theorem one_way (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hb : b ∈ Icc 0 T) (hd : threshold w z b = ρ) (hl : slope w z b ≤ L) :
    exactAt w z T ρ L b b b b := by
  exact pack H hρ hL hb.1 le_rfl le_rfl le_rfl hb.2 rfl rfl
    (Witness.degenerate H hL hb.1 hb.2 hl hd.symm)

def pick (w z T ρ L b x : ℝ) : Prop :=
  b ∈ Icc 0 T ∧ threshold w z b ≤ ρ ∧ chosen w z T ρ L b x ∧
    exactAt w z T ρ L (left z b x) b (mid w z b x) (right z b x)

theorem off (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L)
    (hh : hidden w z T ρ L) : pick w z T ρ L T 0 := by
  have bt : T ∈ Icc 0 T := ⟨H.ht.le,le_rfl⟩
  obtain ⟨x,hx,_⟩ := choose_iff H hL bt hh.1
  have h0 := le_antisymm (hx.1.1.2.trans (width_zero H).2.le) hx.1.1.1
  subst x
  obtain ⟨_,_,_,l,c,e⟩ := edges H bt
  refine ⟨bt,hh.1,hx,?_⟩
  rw [l,c,e]
  have hc := Balanced.cut (w:=w) (z:=z) (s:=T) (c:=T) (b:=T) H H.ht.le le_rfl le_rfl
    le_rfl rfl (Balanced.degenerate H).symm
  refine ⟨?_,fun _ => ⟨rfl,(Balanced.degenerate H).symm,hc⟩⟩
  rw [(value_zero H hρ hr hL).mpr hh]
  unfold Formula.score Formula.loss Formula.tail
  ring

theorem wall (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hb : b ∈ Icc 0 T) (hd : threshold w z b = ρ) (hl : slope w z b ≤ L) :
    pick w z T ρ L b 0 := by
  have hw : L = 0 → 0 = width z T b := by
    intro he
    rcases hb.1.eq_or_lt with h|h
    · rw [← h,(width_zero H).1]
    obtain ⟨r,hr,eq⟩ := secant H le_rfl h hb.2
    have sm := slope_mono w z T H.hw H.hwz H.hz H.ht H.hT
      ⟨hr.1,hr.2.le.trans hb.2⟩ ⟨h,hb.2⟩ hr.2.le
    have hs := strict_d H ⟨le_rfl,H.ht.le⟩ hb h
    have hle := mul_nonpos_of_nonpos_of_nonneg ((sm.trans hl).trans he.le) (sub_nonneg.mpr h.le)
    linarith only [hs,eq,hle]
  obtain ⟨hw0,_,_,l,c,e⟩ := edges H hb
  have hg := (top_zero H ρ L hb).2.2.mpr hd
  refine ⟨hb,hd.le,⟨⟨⟨le_rfl,hw0⟩,hg.le,Or.inr hg⟩,hw⟩,?_⟩
  rw [l,c,e]
  exact one_way H hρ hL hb hd hl

theorem realize (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L) :
    ∃ b x, pick w z T ρ L b x := by
  rcases hρ.eq_or_lt with h|h
  · have hd : threshold w z 0 = ρ := by simp [← h,threshold,G]
    have hl : slope w z 0 ≤ L := by simpa [Rate.slope,Critical.wronskian,Obstruction.G] using hL
    exact ⟨0,0,wall H hρ hL ⟨le_rfl,H.ht.le⟩ hd hl⟩
  obtain ⟨R,hR,hd,ha⟩ := radius H hρ
  have hp : 0 < R := by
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
        exact zero_case H h hr hp hR.2 hd ha
      exact positive H h hr hz hp hR.2 hd ha hl
    obtain ⟨b,x,bt,bd,c,r⟩ := sol
    exact ⟨b,x,bt,bd,c,contact_exact H hρ hL r⟩
  · rcases ha with ht|ht
    · subst R
      exact ⟨T,0,off H hρ hr hL ⟨hd,hl⟩⟩
    · rw [cutoff,factor,ht,div_self (sub_pos.mpr hr).ne',one_mul] at hl
      exact ⟨R,0,wall H hρ hL hR ht hl⟩

#print axioms contact_exact
#print axioms one_way
#print axioms off
#print axioms wall
#print axioms realize
end
end Solve
