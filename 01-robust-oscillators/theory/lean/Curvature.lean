import Critical
/-!
The gain-cancellation bias has increasing slope throughout the short
observation window. We use only the elementary lower and upper bounds
(67/75)r ≤ G(v,r) ≤ r, and a bound on the Wronskian.
-/
namespace Rate
open Real Set Obstruction
noncomputable section

def slope (w z r : ℝ) := -2 * Critical.wronskian w z r / (G w r + G z r)^2

private theorem lower (v r : ℝ) (hv : 0 < v) (hv1 : v ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 4/5) : 0 < G v r :=
  lt_of_lt_of_le (mul_pos (by norm_num) hr) (OneSign.impulse_lower v r hv hv1 hr.le hr1)

private theorem upper (v r : ℝ) (hv : 0 < v) (hr : 0 ≤ r) : G v r ≤ r := by
  unfold G
  rw [div_le_iff₀ hv, mul_comm r v]
  exact Real.sin_le (mul_nonneg hv.le hr)

private theorem dg (v r : ℝ) (hv : 0 < v) :
    HasDerivAt (G v) (cos (v*r)) r := by
  unfold G
  convert (((hasDerivAt_id' r).const_mul v).sin.div_const v) using 1
  field_simp

private theorem dc (v r : ℝ) (hv : 0 < v) :
    HasDerivAt (fun s => cos (v*s)) (-(v^2)*G v r) r := by
  convert ((hasDerivAt_id' r).const_mul v).cos using 1
  unfold G
  field_simp
  ring

private theorem dw (w z r : ℝ) (hw : 0 < w) (hz : 0 < z) :
    HasDerivAt (fun t => -Critical.wronskian w z t) ((z^2-w^2)*G w r*G z r) r := by
  unfold Critical.wronskian
  convert (((dc z r hz).mul (dg w r hw)).sub ((dg z r hz).mul (dc w r hw))).neg using 1
  ring

private theorem wronskian_bounds (w z r : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 4/5) :
    0 ≤ -Critical.wronskian w z r ∧ -Critical.wronskian w z r ≤ (z^2-w^2)*r^3/3 := by
  have hgap : 0 < z^2-w^2 := sub_pos.mpr (pow_lt_pow_left₀ hwz hw.le (by norm_num : (2:ℕ) ≠ 0))
  have hz0 := hw.trans hwz
  have hw1 := hwz.le.trans hz
  have pos (t : ℝ) (ht : t ∈ interior (Icc 0 r)) : 0 < G w t ∧ 0 < G z t := by
    rw [interior_Icc] at ht
    exact ⟨lower w t hw hw1 ht.1 (ht.2.le.trans hr'),lower z t hz0 hz ht.1 (ht.2.le.trans hr')⟩
  have mono : MonotoneOn (fun t => -Critical.wronskian w z t) (Icc 0 r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => (z^2-w^2)*G w t*G z t)
      (fun t _ => (dw w z t hw hz0).continuousAt.continuousWithinAt)
      (fun t _ => (dw w z t hw hz0).hasDerivWithinAt)
    intro t ht
    obtain ⟨hx,hy⟩ := pos t ht
    exact (mul_pos (mul_pos hgap hx) hy).le
  have der (t : ℝ) : HasDerivAt (fun s => (z^2-w^2)*s^3/3) ((z^2-w^2)*(t*t)) t := by
    convert ((hasDerivAt_pow 3 t).const_mul (z^2-w^2)).div_const 3 using 1
    norm_num
    ring
  have mono' : MonotoneOn (fun t => (z^2-w^2)*t^3/3 - -Critical.wronskian w z t) (Icc 0 r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => (z^2-w^2)*(t*t) - (z^2-w^2)*G w t*G z t)
      (fun t _ => ((der t).sub (dw w z t hw hz0)).continuousAt.continuousWithinAt)
      (fun t _ => ((der t).sub (dw w z t hw hz0)).hasDerivWithinAt)
    intro t ht
    obtain ⟨hx,hy⟩ := pos t ht
    rw [interior_Icc] at ht
    have h := mul_le_mul (upper w t hw ht.1.le) (upper z t hz0 ht.1.le) hy.le ht.1.le
    rw [sub_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hgap.le
  have h₀ : Critical.wronskian w z 0 = 0 := by simp [Critical.wronskian,G]
  have l := mono (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  have u := mono' (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  dsimp only at l u
  rw [h₀] at l u
  constructor <;> linarith only [l,u]

theorem slope_nonneg (w z r : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 4/5) : 0 ≤ slope w z r := by
  unfold slope
  exact div_nonneg (by linarith only [(wronskian_bounds w z r hw hwz hz hr hr').1]) (sq_nonneg _)

theorem delta_deriv (w z r : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 4/5) :
    HasDerivAt (Critical.threshold w z) (slope w z r) r := by
  have hp := add_pos (lower w r hw (hwz.le.trans hz) hr hr') (lower z r (hw.trans hwz) hz hr hr')
  unfold Critical.threshold slope Critical.wronskian
  convert ((dg w r hw).sub (dg z r (hw.trans hwz))).div
    ((dg w r hw).add (dg z r (hw.trans hwz))) hp.ne' using 1
  ring

private theorem second_numerator (x y r gap W c : ℝ)
    (hr : 0 ≤ r) (hd : 0 ≤ gap)
    (hx : (67/75)*r ≤ x) (hy : (67/75)*r ≤ y)
    (hw : 0 ≤ W) (hw' : W ≤ gap*r^3/3) (hc : c ≤ 2) :
    0 ≤ gap*x*y*(x+y)-2*W*c := by
  have h0 : 0 ≤ (67/75:ℝ)*r := mul_nonneg (by norm_num) hr
  have h1 := mul_le_mul hx hy h0 (h0.trans hx)
  have h2 := mul_le_mul h1 (add_le_add hx hy) (add_nonneg h0 h0)
    (mul_nonneg (h0.trans hx) (h0.trans hy))
  have h3 := mul_le_mul_of_nonneg_left h2 hd
  have h4 := mul_le_mul_of_nonneg_left hc hw
  have h5 := mul_nonneg hd (pow_nonneg hr 3)
  linarith only [hw',h3,h4,h5]

private theorem quotient_rule (W U : ℝ → ℝ) (W' U' r : ℝ)
    (hw : HasDerivAt W W' r) (hu : HasDerivAt U U' r) (hp : 0 < U r) :
    HasDerivAt (fun t => 2*W t / U t ^ 2) (2*(W'*U r-2*W r*U') / U r ^ 3) r := by
  convert (hw.const_mul 2).div (hu.pow 2) (pow_pos hp 2).ne' using 1
  norm_num
  field_simp
  ring

theorem slope_mono (w z T : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (ht : 0 < T) (hT : T ≤ 4/5) : MonotoneOn (slope w z) (Ioc 0 T) := by
  have hwin : T ∈ Ioc (0:ℝ) (4/5) := ⟨ht,hT⟩
  have hz0 := hw.trans hwz
  have hw1 := hwz.le.trans hz
  have hgap : 0 < z^2-w^2 := sub_pos.mpr (pow_lt_pow_left₀ hwz hw.le (by norm_num : (2:ℕ) ≠ 0))
  let U (r : ℝ) := G w r + G z r
  let W (r : ℝ) := -Critical.wronskian w z r
  let U' (r : ℝ) := cos (w*r) + cos (z*r)
  let W' (r : ℝ) := (z^2-w^2)*G w r*G z r
  have up (r : ℝ) (hr : r ∈ Ioc 0 T) : 0 < U r :=
    add_pos (lower w r hw hw1 hr.1 (hr.2.trans hwin.2)) (lower z r hz0 hz hr.1 (hr.2.trans hwin.2))
  have ident : slope w z = (fun t => 2*W t / U t ^ 2) := by
    funext r
    dsimp only [slope,U,W]
    ring
  rw [ident]
  have du (r : ℝ) : HasDerivAt U (U' r) r := (dg w r hw).add (dg z r hz0)
  have der (r : ℝ) (hr : r ∈ Ioc 0 T) :=
    quotient_rule W U (W' r) (U' r) r (dw w z r hw hz0) (du r) (up r hr)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 T)
    (f' := fun r => 2*(W' r*U r-2*W r*U' r) / U r ^ 3)
    (fun r hr => (der r hr).continuousAt.continuousWithinAt)
    (fun r hr => (der r (interior_subset hr)).hasDerivWithinAt)
  intro r hr
  have h : r ∈ Ioc 0 T := interior_subset hr
  have hp := up r h
  have hh := h.2.trans hwin.2
  obtain ⟨wl,wu⟩ := wronskian_bounds w z r hw hwz hz h.1 hh
  have hc : U' r ≤ 2 := by
    unfold U'
    linarith only [cos_le_one (w*r),cos_le_one (z*r)]
  exact div_nonneg (mul_nonneg (by norm_num)
    (second_numerator _ _ _ _ _ _ h.1.le hgap.le
      (OneSign.impulse_lower w r hw hw1 h.1.le hh) (OneSign.impulse_lower z r hz0 hz h.1.le hh)
      wl wu hc)) (pow_nonneg hp.le 3)

#print axioms slope_nonneg
#print axioms delta_deriv
#print axioms slope_mono
end
end Rate
