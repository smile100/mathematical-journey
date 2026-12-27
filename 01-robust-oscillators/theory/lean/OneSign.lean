import Convolution

/-!
Relative separation of the zero-state responses to a command of either
fixed sign. The comparison is homogeneous and needs no peak bound.
-/
namespace OneSign
open Real Set MeasureTheory Obstruction Convolution
noncomputable section

-- On the short interval each impulse response is at least (67/75) r.
theorem impulse_lower (v r : ℝ) (hv : 0 < v) (hv1 : v ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 4/5) :
    (67/75)*r ≤ G v r := by
  have hp := mul_nonneg hv.le hr
  have hlim : v*r ≤ 4/5 :=
    (mul_le_mul_of_nonneg_right hv1 hr).trans (by simpa using hr1)
  have hcube := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hlim 2) hp
  unfold G
  rw [le_div_iff₀ hv]
  linarith only [Kernel.cubic_sin (v*r) hp, hcube]

-- The frequency gap bounds the difference by (2/375) r.
theorem impulse_comparison (w z r : ℝ)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 4/5) (hgap : z^2-w^2 ≤ 0.05) :
    |G w r - G z r| ≤ (1/335)*(G w r + G z r) := by
  obtain ⟨lo,hi⟩ := Kernel.secant w z r hw hwz hz hr hr1
  have hn : 0 ≤ G w r - G z r :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (pow_nonneg hr 3) (by norm_num)))
      (sub_nonneg.mpr (pow_le_pow_left₀ hw.le hwz 2))) lo
  have hdiff : G w r - G z r ≤ (2/375)*r := by
    apply le_trans hi
    have hc := mul_le_mul_of_nonneg_left hgap (pow_nonneg hr 3)
    have hr3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr1 2) hr
    linarith only [hc,hr3]
  rw [abs_of_nonneg hn]
  linarith only [hdiff,impulse_lower w r hw (hwz.trans hz) hr hr1,
    impulse_lower z r (hw.trans_le hwz) hz hr hr1]

theorem strong_nonneg (w z T : ℝ) (u : ℝ → ℝ)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1)
    (hT : 0 ≤ T) (hT' : T ≤ 4/5) (hgap : z^2-w^2 ≤ 0.05)
    (hint : IntervalIntegrable u volume 0 T) (hu : ∀ r ∈ Icc 0 T, 0 ≤ u r) :
    |D w T u - D z T u| ≤ (1/335)*(|D w T u| + |D z T u|) := by
  have gi (v : ℝ) : IntervalIntegrable (fun r => G v r * u r) volume 0 T := by
    have hc : Continuous (G v) :=
      (Real.continuous_sin.comp ((continuous_const (y := v)).mul continuous_id)).div_const v
    exact hint.continuousOn_mul hc.continuousOn
  have hpt (r : ℝ) (hr : r ∈ Icc 0 T) :
      |G w r * u r - G z r * u r| ≤ (1/335)*(G w r * u r + G z r * u r) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (hu r hr), ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (impulse_comparison w z r hw hwz hz hr.1 (hr.2.trans hT') hgap) (hu r hr)
  unfold D
  rw [← intervalIntegral.integral_sub (gi w) (gi z)]
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs hT)
  apply le_trans (intervalIntegral.integral_mono_on hT ((gi w).sub (gi z)).abs
    (((gi w).add (gi z)).const_mul ((1:ℝ)/335)) hpt)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (gi w) (gi z)]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) (by norm_num)

theorem strong (w z T : ℝ) (u : ℝ → ℝ)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1)
    (hT : 0 ≤ T) (hT' : T ≤ 4/5) (hgap : z^2-w^2 ≤ 0.05)
    (hint : IntervalIntegrable u volume 0 T)
    (hu : (∀ r ∈ Icc 0 T, 0 ≤ u r) ∨ (∀ r ∈ Icc 0 T, u r ≤ 0)) :
    |D w T u - D z T u| ≤ (1/335)*(|D w T u| + |D z T u|) := by
  rcases hu with hp | hn
  · exact strong_nonneg w z T u hw hwz hz hT hT' hgap hint hp
  · have h := strong_nonneg w z T (fun r => -u r) hw hwz hz hT hT' hgap
      hint.neg (fun r hr => neg_nonneg.mpr (hn r hr))
    have hneg (v : ℝ) : D v T (fun r => -u r) = -D v T u := by
      simp only [D, mul_neg, intervalIntegral.integral_neg]
    rw [hneg, hneg, abs_neg, abs_neg, neg_sub_neg, abs_sub_comm] at h
    exact h

theorem bound (w z T : ℝ) (u : ℝ → ℝ)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1)
    (hT : 0 ≤ T) (hT' : T ≤ 4/5) (hgap : z^2-w^2 ≤ 0.05)
    (hint : IntervalIntegrable u volume 0 T)
    (hu : (∀ r ∈ Icc 0 T, 0 ≤ u r) ∨ (∀ r ∈ Icc 0 T, u r ≤ 0)) :
    |D w T u - D z T u| ≤ 0.003*(|D w T u| + |D z T u|) := by
  exact (strong w z T u hw hwz hz hT hT' hgap hint hu).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _)))

#print axioms impulse_lower
#print axioms impulse_comparison
#print axioms strong_nonneg
#print axioms strong
#print axioms bound
end
end OneSign
