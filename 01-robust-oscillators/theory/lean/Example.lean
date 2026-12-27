import Numeric
import Threshold

namespace Example
open Floor Rate Physical
noncomputable section

theorem distinguish : success low high 0.8 0.02 0.014 := by
  apply good window (by norm_num) (by norm_num) (by norm_num)
  exact fun h => by linarith only [h.2,Numeric.cutoff_bound.1]

theorem indistinguishable : mask low high 0.8 0.02 0.015 := by
  apply masking window (by norm_num)
  exact ⟨by linarith only [Numeric.threshold_bound.2], by linarith only [Numeric.cutoff_bound.2]⟩

/-- Every rate in the zoom experiment lies inside the analytic cubic neighbourhood. -/
theorem zoom_window (L : ℝ)
    (hl : 0.9875 * cutoff low high 0.8 0.02 ≤ L) :
    2*(cutoff low high 0.8 0.02 - L)/(factor low high 0.8 0.02 * ((high^2-low^2)/200)) < 0.8 := by
  obtain ⟨_,_,_,x,y⟩ := frequencies
  have a := Numeric.threshold_bound.1
  have b := Numeric.threshold_bound.2
  have p : 0.98 ≤ factor low high 0.8 0.02 := by
    unfold factor
    rw [le_div_iff₀ (by linarith only [b] : 0 < 1 - Critical.threshold low high 0.8)]
    linarith only [a]
  rw [x,y,div_lt_iff₀ (mul_pos (by linarith only [p]) (by norm_num))]
  linarith only [hl,p,Numeric.cutoff_bound.2]

#print axioms distinguish
#print axioms indistinguishable
#print axioms zoom_window
end
end Example
