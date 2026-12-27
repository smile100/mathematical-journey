import NoiseShell
import Example
import Horizon

namespace Readout
open Rate Floor Noise NoiseShell
noncomputable section
variable {ρ L : ℝ}

theorem bound (hρ : 0 ≤ ρ) (hL : 0 ≤ L) : value low high 0.8 ρ L ≤ 0.000896 := by
  apply csSup_le ⟨_,zero_level low high 0.8 ρ L⟩
  rintro m ⟨u,hu,hs⟩
  have one : Law 0.8 ρ L (fun _ => 1) :=
    ⟨fun _ _ => by simpa using hρ,fun _ _ _ _ => by
      simp only [sub_self,abs_zero]; exact mul_nonneg hL (abs_nonneg _)⟩
  apply (hs _ _ one one).trans
  simp only [drive,one_mul]
  obtain ⟨a,b,c,p,q⟩ := frequencies
  apply (Convolution.bounded_difference low high 0.8 0.5 u a b.le c
    (by norm_num) (by norm_num) hu.1 hu.2).trans
  rw [p,q];norm_num

theorem sensor_floor (hρ : 0 ≤ ρ) (hL : 0 ≤ L) {u : ℝ → ℝ} (hu : legal 0.8 u) :
    ∃ f g x y, Law 0.8 ρ L f ∧ Law 0.8 ρ L g ∧ x ≤ y ∧
      noisySeen low (drive low 0.8 f u) 0.001 x y ∧
      noisySeen high (drive high 0.8 g u) 0.001 x y ∧
      ∀ estimate : ℝ → ℝ → ℝ,
        0.0525 ≤ max |estimate x y-low^2| |estimate x y-high^2| := by
  apply all_frame_floor (by norm_num) hρ hL _ hu
  obtain ⟨_,_,hb,hc⟩ := prefix_data
  unfold R
  linarith only [hb,hc,bound hρ hL]

theorem example_noise (L : ℝ)
    (hl : 0.9875 * cutoff low high 0.8 0.02 ≤ L)
    (hu : L < cutoff low high 0.8 0.02) :
    let ε := cutoff low high 0.8 0.02 - L
    let κ := factor low high 0.8 0.02 * ((high^2-low^2)/200)
    0.8^3 / 48000 * ε^3 / R ≤ value low high 0.8 0.02 L / R ∧
      value low high 0.8 0.02 L / R ≤ 4 / κ^2 * ε^3 / R := by
  obtain ⟨a,b⟩ := cubic Physical.window (by norm_num : (0:ℝ) ≤ 0.02) (by norm_num)
    (by linarith only [Numeric.threshold_bound.2]) (by linarith only [hl,Numeric.cutoff_bound.1] : 0 ≤ L)
    (sub_pos.mpr hu) (Example.zoom_window L hl)
  exact ⟨div_le_div_of_nonneg_right a R_pos.le,div_le_div_of_nonneg_right b R_pos.le⟩
#print axioms bound
#print axioms sensor_floor
#print axioms example_noise
end
end Readout
