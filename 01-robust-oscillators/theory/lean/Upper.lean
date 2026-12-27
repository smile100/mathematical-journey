import Profile
import Clip
import Speed

/-!
The adversary follows the scaled exact mask except on a terminal layer
in remaining time. Uniform curvature bounds both its width and height.
-/
namespace Rate
open Real Set MeasureTheory Obstruction Convolution Critical
noncomputable section
variable {w z T ρ L : ℝ}

theorem strong_secant (H : Window w z T) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ T) :
    threshold w z y - threshold w z x ≤
      (slope w z T - ((z^2-w^2)/200)*(T-(x+y)/2))*(y-x) := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  let K := (z^2-w^2)/200
  let F (r : ℝ) := threshold w z r - K/2*r^2
  let D (r : ℝ) := slope w z r - K*r
  have dc : ContinuousOn F (Icc x y) := by
    have hc : Continuous (fun r : ℝ => K/2*r^2) :=
      continuous_const.mul (continuous_id.pow 2)
    exact ((delta_cont H).mono (Icc_subset_Icc hx hy)).sub hc.continuousOn
  have der (r : ℝ) (hr : r ∈ Ioo x y) : HasDerivAt F (D r) r := by
    have hd : HasDerivAt (fun t => K/2*t^2) (K*r) r := by
      convert (hasDerivAt_pow 2 r).const_mul (K/2) using 1
      norm_num
      ring
    exact (delta_deriv w z r H.hw H.hwz H.hz (hx.trans_lt hr.1)
      ((hr.2.le.trans hy).trans H.hT)).sub hd
  obtain ⟨r,hr,hh⟩ := exists_hasDerivAt_eq_slope F D h dc der
  have eq : F y - F x = D r * (y-x) := ((eq_div_iff (sub_pos.mpr h).ne').mp hh).symm
  have hs := (speed w z T H.hw H.hwz H.hz H.ht H.hT r T
      (hx.trans_lt hr.1) (hr.2.le.trans hy) le_rfl).1
  have hD : D r ≤ slope w z T - K*T := by
    have hz' := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ H.hw.le H.hwz.le 2))
      (sub_nonneg.mpr (hr.2.le.trans hy))
    unfold D K
    linarith only [hs,hz']
  have hb := eq.trans_le (mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr h.le))
  unfold F K at hb
  linarith only [hb]

theorem convex_secant (H : Window w z T) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ T) :
    (threshold w z y-threshold w z x)*(T-y) ≤
      (threshold w z T-threshold w z y)*(y-x) := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  rcases hy.eq_or_lt with h'|h'
  · simp [h']
  obtain ⟨r,hr,er⟩ := secant H hx h hy
  obtain ⟨s,hs,es⟩ := secant H (hx.trans h.le) h' le_rfl
  have hrs := (hr.2.trans hs.1).le
  have hm := slope_mono w z T H.hw H.hwz H.hz H.ht H.hT
    ⟨hx.trans_lt hr.1,hr.2.le.trans hy⟩
    ⟨(hx.trans h.le).trans_lt hs.1,hs.2.le⟩ hrs
  rw [er,es,mul_right_comm (slope w z r)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hy))
    (sub_nonneg.mpr hxy)

private theorem layer_integral (F : ℝ → ℝ) (h M : ℝ)
    (hh : 0 < h) (ht : h < T) (hi : IntervalIntegrable F volume 0 T)
    (hz : ∀ r ∈ Icc 0 (T-h), F r = 0)
    (hb : ∀ r ∈ Icc 0 T, |F r| ≤ M) :
    |∫ r in (0:ℝ)..T, F r| ≤ M*h := by
  have h0 : 0 ≤ T-h := sub_nonneg.mpr ht.le
  have h1 : T-h ≤ T := sub_le_self _ hh.le
  have h2 := hh.le.trans ht.le
  have left : IntervalIntegrable F volume 0 (T-h) := by
    apply hi.mono_set
    rw [uIcc_of_le h0,uIcc_of_le h2]
    exact Icc_subset_Icc le_rfl h1
  have right : IntervalIntegrable F volume (T-h) T := by
    apply hi.mono_set
    rw [uIcc_of_le h1,uIcc_of_le h2]
    exact Icc_subset_Icc h0 le_rfl
  have heq : (∫ r in (0:ℝ)..(T-h), F r) = ∫ _ in (0:ℝ)..(T-h), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h0]
    exact fun r hr => hz r hr
  have hb' : ‖∫ r in (T-h)..T, F r‖ ≤ M * |T-(T-h)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le h1]
    intro r hr
    rw [Real.norm_eq_abs]
    exact hb r ⟨h0.trans hr.1.le,hr.2⟩
  rw [Real.norm_eq_abs,sub_sub_cancel,abs_of_pos hh] at hb'
  rw [← intervalIntegral.integral_add_adjacent_intervals left right,heq]
  simpa using hb'

theorem upper (H : Window w z T) (hr : ρ < 1) (ha : Critical.threshold w z T ≤ ρ)
    (hL : 0 ≤ L) (he : 0 < cutoff w z T ρ - L)
    (ht : 2*(cutoff w z T ρ - L)/(factor w z T ρ * ((z^2-w^2)/200)) < T) :
    ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧
    ∀ u : ℝ → ℝ, legal T u →
      |drive w T f u - drive z T g u| ≤
        4/(factor w z T ρ * ((z^2-w^2)/200))^2 * (cutoff w z T ρ - L)^3 := by
  let A := factor w z T ρ
  let m := A*((z^2-w^2)/200)
  let ε := cutoff w z T ρ - L
  let h := 2*ε/m
  let d (r : ℝ) := A*threshold w z r
  have hA : 0 < A := (params H hr ha).1
  have hm : 0 < m := mul_pos hA (div_pos
    (sub_pos.mpr (pow_lt_pow_left₀ H.hwz H.hw.le (by norm_num : (2:ℕ) ≠ 0))) (by norm_num))
  have hh : 0 < h := div_pos (mul_pos (by norm_num) he) hm
  have hn (r : ℝ) (hr' : r ∈ Icc 0 T) : 0 ≤ d r :=
    mul_nonneg hA.le (delta_range H hr').1
  have hd : MonotoneOn d (Icc 0 T) := fun _ hx _ hy hxy =>
    mul_le_mul_of_nonneg_left (delta_mono H hx hy hxy) hA.le
  have hs (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T) (hxy : x ≤ y) :
      d y - d x ≤ (L+ε-m*(T-(x+y)/2))*(y-x) := by
    have hk := mul_le_mul_of_nonneg_left (strong_secant H hx.1 hxy hy.2) hA.le
    have heq : L+ε = A*slope w z T := by unfold ε cutoff A; ring
    rw [heq]
    unfold d m
    linarith only [hk]
  have hc (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T) (hxy : x ≤ y) :
      (d y-d x)*(T-y) ≤ (d T-d y)*(y-x) := by
    have hk := mul_le_mul_of_nonneg_left (convex_secant H hx.1 hxy hy.2) hA.le
    unfold d
    linarith only [hk]
  obtain ⟨p,hp,hzero,hpL⟩ := Clip.transition d T L ε m hL he hm ht hn hd hs hc
  have hband (r : ℝ) (hr' : r ∈ Icc 0 T) : 0 ≤ p r ∧ p r ≤ A*threshold w z T :=
    ⟨(hn r hr').trans (hp r hr').1, (hp r hr').2.1⟩
  obtain ⟨hf,hg⟩ := profiles H hr ha hband hpL
  let f (r : ℝ) := A-p r
  let g (r : ℝ) := A+p r
  have expr (r : ℝ) (hr' : r ∈ Icc 0 T) :
      field w z f g r = -(G w r + G z r)*(p r - d r) := by
    unfold field f g d
    linarith only [congrArg (fun a => A*a) (delta_id H hr')]
  refine ⟨f,g,hf,hg,?_⟩
  intro u hu
  rw [← field_integral w z H.ht hL hf hg u hu.1]
  let F (r : ℝ) := field w z f g r * u r
  have hi : IntervalIntegrable F volume 0 T := by
    have hcont : ContinuousOn (field w z f g) (Icc 0 T) :=
      ((cont w).continuousOn.mul (hf.continuous hL)).sub
        ((cont z).continuousOn.mul (hg.continuous hL))
    rw [← uIcc_of_le H.ht.le] at hcont
    exact hu.1.continuousOn_mul hcont
  have outside (r : ℝ) (hr' : r ∈ Icc 0 (T-h)) : F r = 0 := by
    have hrT : r ∈ Icc 0 T := ⟨hr'.1,hr'.2.trans (sub_le_self _ hh.le)⟩
    unfold F
    rw [expr r hrT,hzero r hr',sub_self,mul_zero,zero_mul]
  have hbound (r : ℝ) (hr' : r ∈ Icc 0 T) : |F r| ≤ ε*h := by
    obtain ⟨a,b,c⟩ := limits H r hr'
    have sn := add_nonneg (a.trans b) a
    have su : G w r + G z r ≤ 2 := by linarith only [b,c,hr'.2,H.hT]
    have dl := sub_nonneg.mpr (hp r hr').1
    unfold F
    rw [expr r hr',abs_mul,abs_mul,abs_neg,abs_of_nonneg sn,abs_of_nonneg dl]
    have hh' : 0 ≤ ε*h := mul_nonneg he.le hh.le
    apply le_trans (mul_le_mul (mul_le_mul su (hp r hr').2.2 dl (by norm_num))
      (hu.2 r hr') (abs_nonneg _) (mul_nonneg (by norm_num) hh'))
    change 2*(ε*h)*0.5 ≤ ε*h
    exact le_of_eq (by ring)
  apply le_trans (layer_integral F h (ε*h) hh ht hi outside hbound)
  change ε*h*h ≤ 4/m^2*ε^3
  unfold h
  exact le_of_eq (by ring)

#print axioms strong_secant
#print axioms convex_secant
#print axioms upper
end
end Rate

