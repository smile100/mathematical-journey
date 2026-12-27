import Critical
import Varying

/- Sharp dichotomy for uncertain gains that can vary throughout a trial. -/
namespace Boundary
open Real Set MeasureTheory Obstruction Convolution
noncomputable section

private theorem pos (w r : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 4/5) : 0 < G w r :=
  lt_of_lt_of_le (mul_pos (by norm_num) hr) (OneSign.impulse_lower w r hw hw1 hr.le hr1)

theorem compare (w T c : ℝ) (f u : ℝ → ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (ht : 0 < T) (ht' : T ≤ 4/5)
    (hi : IntervalIntegrable u volume 0 T) (hu : ∀ r, 0 ≤ u r)
    (hj : IntervalIntegrable (fun r => f r * u r) volume 0 T) :
    ((∀ r ∈ Icc 0 T, c ≤ f r) → c*D w T u ≤ D w T (fun r => f r * u r)) ∧
    ((∀ r ∈ Icc 0 T, f r ≤ c) → D w T (fun r => f r * u r) ≤ c*D w T u) := by
  have cont : Continuous (G w) :=
    (Real.continuous_sin.comp ((continuous_const (y := w)).mul continuous_id)).div_const w
  have nn (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ G w r * u r :=
    mul_nonneg ((mul_nonneg (by norm_num) hr.1).trans
      (OneSign.impulse_lower w r hw hw1 hr.1 (hr.2.trans ht'))) (hu r)
  have hc := (hi.continuousOn_mul cont.continuousOn).const_mul c
  have hf := hj.continuousOn_mul cont.continuousOn
  unfold D
  rw [← intervalIntegral.integral_const_mul]
  constructor
  · intro h
    apply intervalIntegral.integral_mono_on ht.le hc hf
    intro r hr
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_right (h r hr) (nn r hr)
  · intro h
    apply intervalIntegral.integral_mono_on ht.le hf hc
    intro r hr
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_right (h r hr) (nn r hr)

theorem below (w z T ρ δ : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (ht : 0 < T) (ht' : T ≤ 4/5) (hr : 0 ≤ ρ) (hd : 0 < δ)
    (h : ρ < Critical.threshold w z T) :
    ∃ u : ℝ → ℝ, Continuous u ∧ (∀ r, 0 ≤ u r ∧ u r ≤ 1) ∧
      (∀ r ≤ T-δ, u r = 0) ∧
      ∀ f g : ℝ → ℝ, (∀ r ∈ Icc 0 T, 1-ρ ≤ f r) → (∀ r ∈ Icc 0 T, g r ≤ 1+ρ) →
      IntervalIntegrable (fun r => f r * u r) volume 0 T →
      IntervalIntegrable (fun r => g r * u r) volume 0 T →
      D z T (fun r => g r * u r) < D w T (fun r => f r * u r) := by
  have hp := add_pos (pos w T hw (hwz.le.trans hz) ht ht') (pos z T (hw.trans hwz) hz ht ht')
  obtain ⟨u,hu,hn,hn',ha,_⟩ := Critical.pulse w z T ρ δ hw hwz hz ht ht' hd
    ((lt_div_iff₀ hp).mp h)
  refine ⟨u,hu,hn,hn',?_⟩
  intro f g hl hg hi hj
  have a := (compare w T (1-ρ) f u hw (hwz.le.trans hz) ht ht'
    (hu.intervalIntegrable 0 T) (fun r => (hn r).1) hi).1 hl
  have b := (compare z T (1+ρ) g u (hw.trans hwz) hz ht ht'
    (hu.intervalIntegrable 0 T) (fun r => (hn r).1) hj).2 hg
  have q := mul_le_mul_of_nonneg_left (add_le_add (le_abs_self (D w T u))
    (le_abs_self (D z T u))) hr
  linarith only [a,b,q,ha]

theorem above (w z T ρ : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (ht : 0 < T) (ht' : T ≤ 4/5) (hr : 0 ≤ ρ)
    (h : Critical.threshold w z T ≤ ρ) :
    ∃ d : ℝ → ℝ, Measurable d ∧ (∀ r ∈ Icc 0 T, |d r| ≤ ρ) ∧
    ∀ u : ℝ → ℝ, IntervalIntegrable u volume 0 T →
      IntervalIntegrable (fun r => (1-d r)*u r) volume 0 T ∧
      IntervalIntegrable (fun r => (1+d r)*u r) volume 0 T ∧
      D w T (fun r => (1-d r)*u r) = D z T (fun r => (1+d r)*u r) := by
  have hp := add_pos (pos w T hw (hwz.le.trans hz) ht ht') (pos z T (hw.trans hwz) hz ht ht')
  exact ⟨_,Varying.fixed_profiles w z T ρ hw hwz.le hz ht.le ht' hr
    (Critical.pointwise w z T ρ hw hwz hz ht ht' hr ((div_le_iff₀ hp).mp h))⟩
#print axioms compare
#print axioms below
#print axioms above
end
end Boundary
