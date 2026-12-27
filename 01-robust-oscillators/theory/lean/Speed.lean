import Curvature
/-!
Uniform quantitative control of the change in slope. All constants are
for the short window 0 < t ≤ 4/5. For portability the private derivative
and Wronskian lemmas from Curvature are restated in this file.
-/
namespace Rate
open Real Set Obstruction
noncomputable section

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

private theorem quotient_rule (W U : ℝ → ℝ) (W' U' r : ℝ)
    (hw : HasDerivAt W W' r) (hu : HasDerivAt U U' r) (hp : 0 < U r) :
    HasDerivAt (fun t => 2*W t / U t ^ 2) (2*(W'*U r-2*W r*U') / U r ^ 3) r := by
  convert (hw.const_mul 2).div (hu.pow 2) (pow_pos hp 2).ne' using 1
  norm_num
  field_simp
  ring

private theorem acc_interval (x y r gap W c : ℝ)
    (hr : 0 < r) (hd : 0 ≤ gap)
    (hx : (67/75)*r ≤ x) (hy : (67/75)*r ≤ y)
    (hx' : x ≤ r) (hy' : y ≤ r)
    (hw : 0 ≤ W) (hw' : W ≤ gap*r^3/3) (hc : c ≤ 2) (hc' : 0 ≤ c) :
    gap/100 ≤ 2*(gap*x*y*(x+y)-2*W*c)/(x+y)^3 ∧
    2*(gap*x*y*(x+y)-2*W*c)/(x+y)^3 ≤ gap := by
  have h0 : 0 < (67/75:ℝ)*r := mul_pos (by norm_num) hr
  have h1 := mul_le_mul hx hy h0.le (h0.le.trans hx)
  have h2 := mul_le_mul h1 (add_le_add hx hy) (add_nonneg h0.le h0.le)
    (mul_nonneg (h0.le.trans hx) (h0.le.trans hy))
  have h3 := mul_le_mul_of_nonneg_left h2 hd
  have h4 := mul_le_mul_of_nonneg_left hc hw
  have h5 := mul_nonneg hd (pow_nonneg hr.le 3)
  have hp := add_pos (h0.trans_le hx) (h0.trans_le hy)
  have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (add_le_add hx' hy') 3) hd
  have h7 := mul_le_mul hx' hy' (h0.le.trans hy) hr.le
  have h8 := mul_le_mul h7 (add_le_add hx' hy') hp.le (mul_nonneg hr.le hr.le)
  have h9 := mul_le_mul_of_nonneg_left h8 hd
  have h10 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg h0.le h0.le) (add_le_add hx hy) 3) hd
  have h11 := mul_nonneg hw hc'
  rw [le_div_iff₀ (pow_pos hp 3),div_le_iff₀ (pow_pos hp 3)]
  constructor
  · linarith only [hw',h3,h4,h5,h6]
  · linarith only [h9,h10,h11,h5]

private def acc (w z r : ℝ) :=
  2*((z^2-w^2)*G w r*G z r*(G w r + G z r) -
    2*(-Critical.wronskian w z r)*(cos (w*r) + cos (z*r))) / (G w r + G z r)^3

private theorem cosine_positive (v r : ℝ) (hv : 0 < v) (hv1 : v ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 4/5) : 0 ≤ cos (v*r) := by
  have hlim : v*r ≤ 4/5 := (mul_le_mul_of_nonneg_right hv1 hr.le).trans
    (by simpa using hr1)
  have hc := pow_le_pow_left₀ (mul_pos hv hr).le hlim 2
  linarith only [hc, Real.one_sub_sq_div_two_le_cos (x := v*r)]

private theorem acc_bounds (w z r : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 4/5) :
    (z^2-w^2)/100 ≤ acc w z r ∧ acc w z r ≤ z^2-w^2 := by
  have hz0 := hw.trans hwz
  have hw1 := hwz.le.trans hz
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ hw.le hwz.le 2)
  obtain ⟨a,b⟩ := wronskian_bounds w z r hw hwz hz hr hr'
  exact acc_interval _ _ _ _ _ _ hr hd
    (OneSign.impulse_lower w r hw hw1 hr.le hr') (OneSign.impulse_lower z r hz0 hz hr.le hr')
    (upper w r hw hr.le) (upper z r hz0 hr.le) a b
    (by linarith only [cos_le_one (w*r),cos_le_one (z*r)])
    (add_nonneg (cosine_positive w r hw hw1 hr hr') (cosine_positive z r hz0 hz hr hr'))

private theorem slope_deriv (w z r : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 4/5) :
    HasDerivAt (slope w z) (acc w z r) r := by
  have hz0 := hw.trans hwz
  have hw1 := hwz.le.trans hz
  have ident : slope w z = (fun t => 2*(-Critical.wronskian w z t) / (G w t + G z t)^2) := by
    funext t
    dsimp only [slope]
    ring
  have h := (dg w r hw).add (dg z r hz0)
  have up := add_pos (lower w r hw hw1 hr hr') (lower z r hz0 hz hr hr')
  rw [ident]
  exact quotient_rule _ _ _ _ r (dw w z r hw hz0) h up

theorem speed (w z T : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (ht : 0 < T) (hT : T ≤ 4/5) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ T) :
    ((z^2-w^2)/100)*(y-x) ≤ slope w z y - slope w z x ∧
    slope w z y - slope w z x ≤ (z^2-w^2)*(y-x) := by
  have hwin : T ∈ Ioc (0:ℝ) (4/5) := ⟨ht,hT⟩
  have hupper := hy.trans hwin.2
  have derivs (r : ℝ) (h : r ∈ Icc x y) :=
    slope_deriv w z r hw hwz hz (hx.trans_le h.1) (h.2.trans hupper)
  have bounds (r : ℝ) (h : r ∈ Icc x y) :=
    acc_bounds w z r hw hwz hz (hx.trans_le h.1) (h.2.trans hupper)
  have line (a r : ℝ) : HasDerivAt (fun t => a*t) a r := by
    simpa using (hasDerivAt_id' r).const_mul a
  have lo : MonotoneOn (fun r => slope w z r - ((z^2-w^2)/100)*r) (Icc x y) := by
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (f' := fun r => acc w z r - ((z^2-w^2)/100))
      (fun r h => ((derivs r h).sub (line _ r)).continuousAt.continuousWithinAt)
      (fun r h => ((derivs r (interior_subset h)).sub (line _ r)).hasDerivWithinAt)
      (fun r h => sub_nonneg.mpr (bounds r (interior_subset h)).1)
  have hi : MonotoneOn (fun r => (z^2-w^2)*r - slope w z r) (Icc x y) := by
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (f' := fun r => (z^2-w^2) - acc w z r)
      (fun r h => ((line _ r).sub (derivs r h)).continuousAt.continuousWithinAt)
      (fun r h => ((line _ r).sub (derivs r (interior_subset h))).hasDerivWithinAt)
      (fun r h => sub_nonneg.mpr (bounds r (interior_subset h)).2)
  have l := lo (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  have u := hi (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  dsimp only at l u
  constructor <;> linarith only [l,u]

theorem slope_small (w z T : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (ht : 0 < T) (hT : T ≤ 4/5) : slope w z T ≤ 1 := by
  have h := (wronskian_bounds w z T hw hwz hz ht hT).2
  have hgap : z^2-w^2 ≤ 1 := by
    linarith only [sq_nonneg w,pow_le_pow_left₀ (hw.trans hwz).le hz 2]
  have h1 := mul_le_mul_of_nonneg_right hgap (pow_nonneg ht.le 3)
  have h2 := mul_le_mul_of_nonneg_left hT (sq_nonneg T)
  have s := add_le_add (OneSign.impulse_lower w T hw (hwz.le.trans hz) ht.le hT)
    (OneSign.impulse_lower z T (hw.trans hwz) hz ht.le hT)
  have h0 : 0 < (67/75:ℝ)*T := mul_pos (by norm_num) ht
  have h3 := pow_le_pow_left₀ (add_nonneg h0.le h0.le) s 2
  unfold slope
  rw [div_le_iff₀ (pow_pos ((add_pos h0 h0).trans_le s) 2)]
  linarith only [h,h1,h2,h3,sq_nonneg T]

#print axioms speed
#print axioms slope_small
end
end Rate
