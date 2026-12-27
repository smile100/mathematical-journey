import OneSign
/- If the gain can depend on remaining time, two fixed gain functions can
   cancel the kernel difference pointwise, for every integrable waveform. -/
namespace Varying
open Real Set MeasureTheory Obstruction Convolution
noncomputable section

def bias (w z r : ℝ) := (G w r - G z r)/(G w r + G z r)

theorem cancel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ρ : ℝ)
    (hr : 0 ≤ ρ) (ha : |x-y| ≤ ρ*(x+y)) :
    |(x-y)/(x+y)| ≤ ρ ∧ x*(1-(x-y)/(x+y)) = y*(1+(x-y)/(x+y)) := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have a : x = 0 := by linarith
    have b : y = 0 := by linarith
    simpa [a,b]
  constructor
  · rw [abs_div,abs_of_pos h,div_le_iff₀ h]
    exact ha
  field_simp
  ring

theorem integrable_gain {T ρ : ℝ} (f u : ℝ → ℝ) (hT : 0 ≤ T)
    (hf : Measurable f) (hh : ∀ r ∈ Icc 0 T, |f r| ≤ ρ)
    (hu : IntervalIntegrable u volume 0 T) :
    IntervalIntegrable (fun r => f r * u r) volume 0 T := by
  apply (hu.abs.const_mul ρ).mono_fun'
  · rw [uIoc_of_le hT]
    exact hf.aestronglyMeasurable.mul hu.aestronglyMeasurable
  · rw [uIoc_of_le hT]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a:=0) (b:=T))] with r hr
    change ‖f r * u r‖ ≤ ρ * |u r|
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hh r ⟨hr.1.le,hr.2⟩) (abs_nonneg _)

theorem fixed_profiles (w z T ρ : ℝ)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1)
    (hT : 0 ≤ T) (hT' : T ≤ 4/5) (hr : 0 ≤ ρ)
    (h : ∀ r ∈ Icc 0 T, |G w r - G z r| ≤ ρ*(G w r + G z r)) :
    Measurable (bias w z) ∧ (∀ r ∈ Icc 0 T, |bias w z r| ≤ ρ) ∧
    ∀ u : ℝ → ℝ, IntervalIntegrable u volume 0 T →
      IntervalIntegrable (fun r => (1-bias w z r)*u r) volume 0 T ∧
      IntervalIntegrable (fun r => (1+bias w z r)*u r) volume 0 T ∧
      D w T (fun r => (1-bias w z r)*u r) = D z T (fun r => (1+bias w z r)*u r) := by
  have cont (v : ℝ) : Continuous (G v) :=
    (Real.continuous_sin.comp ((continuous_const (y := v)).mul continuous_id)).div_const v
  have hm : Measurable (bias w z) :=
    ((cont w).measurable.sub (cont z).measurable).div ((cont w).measurable.add (cont z).measurable)
  have pos (v r : ℝ) (hv : 0 < v) (hv1 : v ≤ 1) (hr' : r ∈ Icc 0 T) : 0 ≤ G v r :=
    (mul_nonneg (by norm_num) hr'.1).trans (OneSign.impulse_lower v r hv hv1 hr'.1 (hr'.2.trans hT'))
  have both (r : ℝ) (t : r ∈ Icc 0 T) :=
    cancel (pos w r hw (hwz.trans hz) t) (pos z r (hw.trans_le hwz) hz t) ρ hr (h r t)
  have hb : ∀ r ∈ Icc 0 T, |bias w z r| ≤ ρ := fun r t => (both r t).1
  refine ⟨hm,hb,?_⟩
  intro u hu
  have hi := integrable_gain (bias w z) u hT hm hb hu
  refine ⟨?_,?_,?_⟩
  · simpa only [sub_mul,one_mul] using hu.sub hi
  · simpa only [add_mul,one_mul] using hu.add hi
  unfold D
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT]
  intro r t
  simp only [← mul_assoc]
  exact congrArg (fun a => a * u r) (both r t).2

#print axioms cancel
#print axioms integrable_gain
#print axioms fixed_profiles
end
end Varying
