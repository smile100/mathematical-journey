import RateBase
/- A scalar gain search suffices for an arbitrary sign-ordered
   command, including the piecewise-constant clock diagnostic. -/
namespace Hold
open Rate Obstruction Convolution Set MeasureTheory
noncomputable section
variable {T ρ L p v : ℝ} {f u : ℝ → ℝ}

def ramp (ρ L p k r : ℝ) := max (1-ρ) (min (1+ρ) (k-L*(r-p)))
def flip (f : ℝ → ℝ) := fun r => 2-f r

theorem feasible (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (k : ℝ) :
    Law T ρ L (ramp ρ L p k) := by
  constructor
  · intro x _
    have a : 1-ρ ≤ ramp ρ L p k x := le_max_left _ _
    have b : ramp ρ L p k x ≤ 1+ρ := max_le (by linarith only [hρ]) (min_le_left _ _)
    rw [abs_le]
    constructor <;> linarith only [a,b]
  · intro x _ y _
    have hn := mul_nonneg hL (abs_nonneg (x-y))
    unfold ramp
    apply le_trans (abs_max_sub_max_le_max _ _ _ _)
    apply max_le (by simpa using hn)
    apply le_trans (abs_min_sub_min_le_max _ _ _ _)
    apply max_le (by simpa using hn)
    rw [sub_sub_sub_cancel_left,← mul_sub,sub_sub_sub_cancel_right,
        abs_mul,abs_of_nonneg hL,abs_sub_comm]
    
theorem mirror (hf : Law T ρ L f) : Law T ρ L (flip f) := by
  constructor
  · intro r hr
    unfold flip
    rw [show 2-f r-1 = -(f r-1) by ring,abs_neg]
    exact hf.band r hr
  · intro x hx y hy
    unfold flip
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hf.rate x hx y hy

private theorem envelope (hf : Law T ρ L f) (hp : p ∈ Icc (0:ℝ) T)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) (q : ℝ) (sign : 0 ≤ q*(x-p)) :
    ramp ρ L p (f p) x * q ≤ f x * q := by
  obtain ⟨lo,hi⟩ := abs_le.mp (hf.band x hx)
  obtain ⟨hl,hh⟩ := abs_le.mp (hf.rate x hx p hp)
  rcases le_total q 0 with h|h
  · rcases h.eq_or_lt with e|e
    · simp [e]
    have le : x ≤ p := by
      by_contra! g
      exact (not_lt.mpr sign) (mul_neg_of_neg_of_pos e (sub_pos.mpr g))
    rw [abs_of_nonpos (sub_nonpos.mpr le)] at hh
    exact mul_le_mul_of_nonpos_right (le_max_of_le_right (le_min
      (by linarith only [hi]) (by linarith only [hh]))) h
  · rcases h.eq_or_lt with e|e
    · simp [← e]
    have le : p ≤ x := by
      by_contra! g
      exact (not_lt.mpr sign) (mul_neg_of_pos_of_neg e (sub_neg.mpr g))
    rw [abs_of_nonneg (sub_nonneg.mpr le)] at hl
    exact mul_le_mul_of_nonneg_right (max_le
      (by linarith only [lo]) (min_le_of_right_le (by linarith only [hl]))) h

theorem extremes (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hp : p ∈ Icc (0:ℝ) T)
    (hv : ∀ r ∈ Icc (0:ℝ) T, 0 ≤ G v r)
    (hu : legal T u) (sg : ∀ r ∈ Icc (0:ℝ) T, 0 ≤ u r * (r-p))
    (hf : Law T ρ L f) :
    drive v T (ramp ρ L p (f p)) u ≤ drive v T f u ∧
    drive v T f u ≤ drive v T (flip (ramp ρ L p (flip f p))) u := by
  have ht := hp.1.trans hp.2
  have int (g : ℝ → ℝ) (hg : Law T ρ L g) :
      IntervalIntegrable (fun r => G v r * (g r * u r)) volume 0 T := by
    have hc := hg.continuous hL
    rw [← uIcc_of_le ht] at hc
    exact (hu.1.continuousOn_mul hc).continuousOn_mul (cont v).continuousOn
  constructor
  · apply intervalIntegral.integral_mono_on ht (int _ (feasible hρ hL _)) (int _ hf)
    intro x hx
    exact mul_le_mul_of_nonneg_left (envelope hf hp hx _ (sg x hx)) (hv x hx)
  · apply intervalIntegral.integral_mono_on ht (int _ hf) (int _ (mirror (feasible hρ hL _)))
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (hv x hx)
    have hh := envelope (mirror hf) hp hx _ (sg x hx)
    unfold flip at *
    linarith only [hh]

#print axioms feasible
#print axioms mirror
#print axioms extremes
end
end Hold
