import Obstruction
import Mathlib.Analysis.SpecialFunctions.Integrals

/- D is the zero-state contribution at the final time, parameterized by
   remaining time r. A physical command f on [b-T,b] corresponds to
   u r = f (b-r). The command may be any interval-integrable function,
   including piecewise-constant inputs. -/
namespace Convolution
open Real Set MeasureTheory Unequal Obstruction
noncomputable section

def D (w T : ℝ) (u : ℝ → ℝ) : ℝ := ∫ r in (0:ℝ)..T, G w r * u r

theorem bounded_difference (w v T A : ℝ) (u : ℝ → ℝ)
    (hw : 0 < w) (hwv : w ≤ v) (hv : v ≤ 1)
    (hT : 0 ≤ T) (hT' : T ≤ 4/5)
    (hint : IntervalIntegrable u volume 0 T)
    (hpeak : ∀ r ∈ Icc 0 T, |u r| ≤ A) :
    |D w T u - D v T u| ≤ (v^2-w^2)*A*T^4/24 := by
  have gi (z : ℝ) : IntervalIntegrable (fun r => G z r * u r) volume 0 T := by
    have hc : Continuous (G z) :=
      (Real.continuous_sin.comp ((continuous_const (y := z)).mul continuous_id)).div_const z
    exact hint.continuousOn_mul hc.continuousOn
  have hp : IntervalIntegrable (fun r => ((v^2-w^2)*A/6) * r^3) volume 0 T :=
    ((continuous_pow 3).intervalIntegrable 0 T).const_mul _
  have hpt (r : ℝ) (hr : r ∈ Icc 0 T) :
      |G w r * u r - G v r * u r| ≤ ((v^2-w^2)*A/6) * r^3 := by
    obtain ⟨l,h⟩ := Kernel.secant w v r hw hwv hv hr.1 (hr.2.trans hT')
    have hn : 0 ≤ G w r - G v r := by
      exact le_trans (mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (pow_nonneg hr.1 3) (by norm_num)))
        (sub_nonneg.mpr (pow_le_pow_left₀ hw.le hwv 2))) l
    rw [← sub_mul, abs_mul, abs_of_nonneg hn]
    have H : G w r - G v r ≤ r^3/6*(v^2-w^2) := h
    calc
      _ ≤ (r^3/6*(v^2-w^2))*A :=
        mul_le_mul H (hpeak r hr) (abs_nonneg _) (hn.trans H)
      _ = _ := by ring
  unfold D
  rw [← intervalIntegral.integral_sub (gi w) (gi v)]
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs hT)
  apply le_trans (intervalIntegral.integral_mono_on hT ((gi w).sub (gi v)).abs hp hpt)
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  exact le_of_eq (by ring)

theorem response_bound (s : ℝ) (u : ℝ → ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (hint : IntervalIntegrable u volume 0 (0.8*s))
    (hpeak : ∀ r ∈ Icc 0 (0.8*s), |u r| ≤ 2) :
    |D √0.5 (0.8*s) u - D √0.605 (0.8*s) u| ≤ 0.105*2*0.8^4*s^4/24 := by
  have h := bounded_difference √0.5 √0.605 (0.8*s) 2 u
    (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_le_sqrt (by norm_num))
    (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.605)])
    (by linarith) (by linarith) hint hpeak
  rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)] at h
  linarith only [h]

theorem no_accuracy (s : ℝ) (u : ℝ → ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (hint : IntervalIntegrable u volume 0 (0.8*s))
    (hpeak : ∀ r ∈ Icc 0 (0.8*s), |u r| ≤ 2)
    (estimate : ℝ → ℝ → ℝ) :
    ∃ x y, x ≤ y ∧
      seen (B √0.5 s) (J √0.5 s) (D √0.5 (0.8*s) u) 0.001 0 0 0.25 0.002 x y ∧
      seen (B √0.605 s) (J √0.605 s) (D √0.605 (0.8*s) u) 0.001 0 0 0.25 0.002 x y ∧
      (0.05 < |estimate x y-0.5| ∨ 0.05 < |estimate x y-0.605|) := by
  exact no_uniform_accuracy _ _ _ _ _ _
    (obstruction s _ _ hs ht (response_bound s u hs ht hint hpeak)) estimate

#print axioms bounded_difference
#print axioms response_bound
#print axioms no_accuracy
end
end Convolution

