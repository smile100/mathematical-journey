import Readout

/-! Recover the previous command peak (2). The counterexample even
allows a perfectly calibrated actuator and does not use the energy cap. -/
namespace PeakTwo
open Set MeasureTheory Floor Noise NoiseShell Convolution
noncomputable section

theorem calibrated (u : ℝ → ℝ) (hu : IntervalIntegrable u volume 0 0.8)
    (hp : ∀ r ∈ Icc 0 0.8, |u r| ≤ 2) :
    ∃ x y, x ≤ y ∧
      noisySeen low (D low 0.8 u) 0.001 x y ∧
      noisySeen high (D high 0.8 u) 0.001 x y ∧
      ∀ estimate : ℝ → ℝ → ℝ,
        0.0525 ≤ max |estimate x y-low^2| |estimate x y-high^2| := by
  obtain ⟨a,b,c,l,t⟩ := frequencies
  have h := bounded_difference low high 0.8 2 u a b.le c (by norm_num) (by norm_num) hu hp
  rw [l,t] at h
  obtain ⟨_,_,hb,hc⟩ := prefix_data
  have he : |D low 0.8 u - D high 0.8 u| ≤ R*min 0.001 0.01 := by
    unfold R
    rw [min_eq_left (by norm_num : (0.001 : ℝ) ≤ 0.01)]
    linarith only [h,hb,hc]
  obtain ⟨x,y,xy,hx,hy⟩ := (Noise.exact _ _ (le_min (by norm_num) (by norm_num))).mpr he
  refine ⟨x,y,xy,lift a (by linarith only [l]) hx,lift (a.trans b) t.le hy,?_⟩
  intro est
  rw [l,t]
  exact Obstruction.accuracy_floor _
#print axioms calibrated
end
end PeakTwo
