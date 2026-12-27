import Mass
import Branch

/-!
When the allowed amplitude is at least the full-window ratio threshold,
the higher-frequency ramp cannot hit its upper wall before the endpoint.
The active negative segment must then balance the full positive segment.
Both the switch and the lower-frequency ramp end follow from the stop.
-/
namespace Balanced
open Set Real MeasureTheory Rate Obstruction Critical
noncomputable section

variable {w z T ρ s b c e : ℝ} {f g : ℝ → ℝ}

private theorem cos_inv (v r : ℝ) (hv : 0 < v) (hv' : v ≤ 1) (hr : 0 ≤ r) (ht : r ≤ 4/5) :
    arccos (cos (v*r))/v = r := by
  rw [arccos_cos (mul_nonneg hv.le hr) (Mass.to_pi hv' hr ht),mul_div_cancel_left₀ _ hv.ne']

theorem high (H : Window w z T) (ha : threshold w z T ≤ ρ)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hbe : b ≤ e) (he : e ≤ T)
    (hy : (∫ r in s..b, G z r) = ∫ r in b..e, G z r)
    (hfc : ∀ r ∈ Icc e T, f r = 1-ρ)
    (hge : e < T → ∀ r ∈ Icc e T, g r = 1+ρ)
    (hp : ∀ r ∈ Icc e T, 0 ≤ field w z f g r) :
    e = T ∧ b = Mass.b z T s T := by
  have hz := H.hw.trans H.hwz
  have h0 := (hs.trans hsb).trans hbe
  have eq : e = T := by
    by_contra hn
    have het := lt_of_le_of_ne he hn
    let r := (e+T)/2
    have hr : r ∈ Icc e T := by unfold r; constructor <;> linarith only [he]
    have hpos : 0 < r := by unfold r; linarith only [h0,H.ht]
    have hr' : r ∈ Icc 0 T := ⟨hpos.le,hr.2⟩
    have lt := (Solve.strict_d H hr' ⟨H.ht.le,le_rfl⟩
      (show r < T by unfold r; linarith only [het])).trans_le ha
    have ss := add_pos (pos w r H.hw (H.hwz.le.trans H.hz) hpos (hr.2.trans H.hT))
      (pos z r hz H.hz hpos (hr.2.trans H.hT))
    have hneg := mul_lt_mul_of_pos_right lt ss
    rw [delta_id H hr'] at hneg
    have hh := hp r hr
    rw [Rate.field,hfc r hr,hge het r hr] at hh
    linarith only [hh,hneg]
  refine ⟨eq,?_⟩
  rw [eq,Mass.integral _ hz,Mass.integral _ hz] at hy
  have h := (div_left_inj' (pow_ne_zero 2 hz.ne')).mp hy
  have hb : (cos (z*s)+cos (z*T))/2 = cos (z*b) := by linarith only [h]
  rw [Mass.b,hb,cos_inv _ _ hz H.hz (hs.trans hsb) ((hbe.trans he).trans H.hT)]

theorem cut (H : Window w z T)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hbc : b ≤ c) (hc : c ≤ T)
    (hx : (∫ r in s..b, G w r) = ∫ r in b..c, G w r)
    (hb : b = Mass.b z T s T) :
    c = Mass.c w z T s T := by
  rw [Mass.integral _ H.hw,Mass.integral _ H.hw] at hx
  have h := (div_left_inj' (pow_ne_zero 2 H.hw.ne')).mp hx
  have eq : 2*cos (w*b)-cos (w*s) = cos (w*c) := by linarith only [h]
  rw [Mass.c,←hb,eq,cos_inv _ _ H.hw (H.hwz.le.trans H.hz)
    ((hs.trans hsb).trans hbc) (hc.trans H.hT)]

theorem degenerate (H : Window w z T) : Mass.b z T T T = T := by
  obtain ⟨l,r,_⟩ := Mass.b_spec H H.ht.le (le_refl T) le_rfl
  exact le_antisymm r l

#print axioms high
#print axioms cut
#print axioms degenerate
end
end Balanced
