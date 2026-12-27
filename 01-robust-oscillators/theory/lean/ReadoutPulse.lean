import Optimal
import Attain

/-! A single optimal pulse realizes the exact three-frame threshold
simultaneously for all nonnegative readout budgets on the fixed prefix.
The reduction lemma below repeats the private one in Attain. -/
namespace ReadoutPulse
open Real Set MeasureTheory Floor Rate Unequal Noise NoiseShell Obstruction Convolution Saddle
noncomputable section
variable {ρ L e w : ℝ}

private theorem relax {d x y : ℝ} (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (h : noisySeen w d e x y) : seen (Floor.coeff w) 1 d e 0 0 p q x y := by
  have hs := (Obstruction.prefix_bound w hw hw').2.2.2
  have hb : coefB w 0.8 1.6 = Floor.coeff w := by
    unfold coefB Floor.coeff Alias.coeff
    rw [show w*1.6 = 2*(w*0.8) by ring, Real.sin_two_mul, div_eq_iff hs.ne']
    ring
  have hj : coefJ w 0.8 1.6 = 1 := by
    unfold coefJ
    rw [show (1.6:ℝ)-0.8 = 0.8 by norm_num, div_self hs.ne']
  have aux : ∀ a b c, noisyTrack w d e a b c → track (Floor.coeff w) 1 d e a b c := by
    rintro a b c ⟨X,v,_,_,h₁,h₂,h₃⟩
    have hp := physical w 0.8 1.6 0 d e a b c hw.ne' hs.ne'
    simp only [hb,hj,mul_zero,sub_zero,add_zero] at hp
    exact hp.mpr ⟨X,v,h₁,h₂,h₃⟩
  obtain ⟨i,j,h₁,h₂⟩ := h
  refine ⟨i,j,?_⟩
  simp only [zero_add,zero_sub]
  exact ⟨aux _ _ _ h₁,aux _ _ _ h₂⟩


def safe (ρ L e : ℝ) (u : ℝ → ℝ) :=
  ∀ f g x y, Law 0.8 ρ L f → Law 0.8 ρ L g → x ≤ y →
    noisySeen low (drive low 0.8 f u) e x y →
    ¬ noisySeen high (drive high 0.8 g u) e x y

theorem best_sensor (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L) :
    ∃ s b, 0 ≤ s ∧ s ≤ b ∧ b ≤ 0.8 ∧ legal 0.8 (pulse s b) ∧
      ∀ e : ℝ, 0 ≤ e → (safe ρ L e (pulse s b) ↔ R*e < value low high 0.8 ρ L) := by
  obtain ⟨s,b,hs,hsb,hb,hu,hw⟩ := Optimal.one_switch Physical.window hρ hr hL
  refine ⟨s,b,hs,hsb,hb,hu,?_⟩
  intro e he
  constructor
  · intro safe_p
    exact (Attain.physical_iff he hρ hL).mp ⟨pulse s b,hu,safe_p⟩
  · intro hv f g x y hf hg hxy hx hy
    obtain ⟨hl,hlt,_,l,t⟩ := frequencies
    have hp := (hw f g hf hg).trans (le_abs_self _)
    have hh := (Noise.exact _ _ he).mp
      ⟨x,y,hxy,relax hl (by linarith only [l]) hx,relax (hl.trans hlt) t.le hy⟩
    exact not_le.mpr hv (hp.trans hh)

#print axioms best_sensor
end
end ReadoutPulse
