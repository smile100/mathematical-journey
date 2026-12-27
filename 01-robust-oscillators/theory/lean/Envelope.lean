import Formula

/-!
All balanced pulses give a lower bound on the robust value, even without
the signed contact conditions required for exactness. To compare their
gains with extremal ramps, enlarge the *auxiliary* amplitude band only.
The actual plant gains i,j still satisfy the original bounds.
-/
namespace Envelope
open Set MeasureTheory Rate Obstruction Saddle
noncomputable section

variable {w z T ρ L s b c e : ℝ}

private theorem ramp (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hc : c ∈ Icc 0 T) :
    Law T (ρ+L*T) L (fun r => 1-ρ+L*(c-min r c)) := by
  constructor
  · intro x hx
    have a := sub_nonneg.mpr (min_le_right x c)
    have d : c-min x c ≤ T :=
      (sub_le_self c (le_min hx.1 hc.1)).trans hc.2
    have h := (mul_le_mul_of_nonneg_left d hL)
    have m := mul_nonneg hL a
    rw [abs_le]
    constructor <;> linarith only [hρ,m,h]
  · intro x _ y _
    rw [add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_left,
      abs_mul, abs_of_nonneg hL,abs_sub_comm (min y c)]
    exact mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max x c y c).trans
      (max_le le_rfl (by simp only [sub_self,abs_zero]; exact abs_nonneg _))) hL

private theorem opposite {f : ℝ → ℝ} (hf : Law T ρ L f) :
    Law T ρ L (fun r => 2-f r) := by
  constructor
  · intro x hx
    rw [show 2-f x-1 = -(f x-1) by ring,abs_neg]
    exact hf.band x hx
  · intro x hx y hy
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hf.rate x hx y hy

private theorem widen {f : ℝ → ℝ} (hf : Law T ρ L f) (hL : 0 ≤ L) (ht : 0 ≤ T) :
    Law T (ρ+L*T) L f :=
  ⟨fun x hx => (hf.band x hx).trans (le_add_of_nonneg_right (mul_nonneg hL ht)),hf.rate⟩

theorem lower (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hbc : b ≤ c) (hc : c ≤ T) (hbe : b ≤ e) (he : e ≤ T)
    (hx : (∫ r in s..b, G w r) = ∫ r in b..c, G w r)
    (hy : (∫ r in s..b, G z r) = ∫ r in b..e, G z r) :
    ∀ i j, Law T ρ L i → Law T ρ L j → Formula.score w z T ρ L s b c e ≤
      drive w T i (pulse s b) - drive z T j (pulse s b) := by
  intro i j hi hj
  let f (r : ℝ) := 1-ρ+L*(c-min r c)
  let g (r : ℝ) := 2-(1-ρ+L*(e-min r e))
  have hb : b ∈ Icc 0 T := ⟨hs.trans hsb,hbc.trans hc⟩
  have hf : Law T (ρ+L*T) L f := ramp hρ hL ⟨hb.1.trans hbc,hc⟩
  have hg : Law T (ρ+L*T) L g := opposite (ramp hρ hL ⟨hb.1.trans hbe,he⟩)
  have hfr (r : ℝ) (hr : r ∈ Icc s c) : f r = f b - L*(r-b) := by
    unfold f; rw [min_eq_left hr.2,min_eq_left hbc]; ring
  have hgr (r : ℝ) (hr : r ∈ Icc s e) : g r = g b + L*(r-b) := by
    unfold g; rw [min_eq_left hr.2,min_eq_left hbe]; ring
  have hfc (r : ℝ) (hr : r ∈ Icc c T) : f r = 1-ρ := by simp [f,min_eq_right hr.1]
  have hge (_het : e < T) (r : ℝ) (hr : r ∈ Icc e T) : g r = 1+ρ := by
    unfold g; rw [min_eq_right hr.1]; ring
  have I := Formula.drive_eq H.hw hs hsb hbc hc hx (hf.continuous hL) (-L) (1-ρ)
    (fun r hr => by rw [hfr r hr]; ring) (fun _ => hfc)
  have J := Formula.drive_eq (H.hw.trans H.hwz) hs hsb hbe he hy (hg.continuous hL) L (1+ρ)
    hgr hge
  have eq : Formula.score w z T ρ L s b c e =
      drive w T f (pulse s b) - drive z T g (pulse s b) := by
    unfold Formula.score
    linarith only [I,J]
  rw [eq]
  apply sub_le_sub
  · refine Saddle.compare H.ht hL hs hsb hbc hc hx (fun r hr =>
      (limits H r hr).1.trans (limits H r hr).2.1) hf (widen hi hL H.ht.le) ?_ ?_ ?_
    · intro r hr
      have v := (abs_le.mp (hi.rate r ⟨hs.trans hr.1,hr.2.trans hb.2⟩ b hb)).2
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2),mul_neg] at v
      linarith only [v,hfr r ⟨hr.1,hr.2.trans hbc⟩]
    · intro r hr
      have v := (abs_le.mp (hi.rate r ⟨hb.1.trans hr.1,hr.2.trans hc⟩ b hb)).1
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1)] at v
      linarith only [v,hfr r ⟨hsb.trans hr.1,hr.2⟩]
    · intro r hr
      linarith only [hfc r ⟨hr.1.le,hr.2⟩,
        (abs_le.mp (hi.band r ⟨hb.1.trans (hbc.trans hr.1.le),hr.2⟩)).1]
  · refine Saddle.compare H.ht hL hs hsb hbe he hy (fun r hr => (limits H r hr).1) (widen hj hL H.ht.le) hg ?_ ?_ ?_
    · intro r hr
      have v := (abs_le.mp (hj.rate r ⟨hs.trans hr.1,hr.2.trans hb.2⟩ b hb)).1
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2),mul_neg] at v
      linarith only [v,hgr r ⟨hr.1,hr.2.trans hbe⟩]
    · intro r hr
      have v := (abs_le.mp (hj.rate r ⟨hb.1.trans hr.1,hr.2.trans he⟩ b hb)).2
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1)] at v
      linarith only [v,hgr r ⟨hsb.trans hr.1,hr.2⟩]
    · intro r hr
      linarith only [hge (hr.1.trans_le hr.2) r ⟨hr.1.le,hr.2⟩,
        (abs_le.mp (hj.band r ⟨hb.1.trans (hbe.trans hr.1.le),hr.2⟩)).2]

theorem raw (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hbc : b ≤ c) (hc : c ≤ T) (hbe : b ≤ e) (he : e ≤ T)
    (hx : (∫ r in s..b, G w r) = ∫ r in b..c, G w r)
    (hy : (∫ r in s..b, G z r) = ∫ r in b..e, G z r) :
    Formula.score w z T ρ L s b c e ≤ value w z T ρ L := by
  have m := lower H hρ hL hs hsb hbc hc hbe he hx hy
  exact le_csSup (bounded H hρ hL)
    ⟨pulse s b,legal_pulse s b T,fun i j hi hj => (m i j hi hj).trans (le_abs_self _)⟩

theorem triangle (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hse : s ≤ e) (he : e ≤ T) :
    Formula.score w z T ρ L s (Mass.b z T s e) (Mass.c w z T s e) e ≤ value w z T ρ L := by
  obtain ⟨a,d,i,_,hy,hx⟩ := Mass.spec H hs hse he
  exact raw H hρ hL hs a d (i.trans he) (d.trans i) he hx hy

theorem bound (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hs : s ∈ Icc 0 T) :
    Formula.score w z T ρ L s (Mass.b z T s T) (Mass.c w z T s T) T ≤ value w z T ρ L :=
  triangle H hρ hL hs.1 hs.2 le_rfl

#print axioms lower
#print axioms raw
#print axioms triangle
#print axioms bound
end
end Envelope
