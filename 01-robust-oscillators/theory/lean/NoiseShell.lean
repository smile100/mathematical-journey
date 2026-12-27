import Noise

/-!
A common readout for the relaxed problem of Noise.impossible lifts to
physical initial states. We may reduce the error radius to 0.01 since
the uncalibrated minimax value is bounded by the unit-gain response.
-/
namespace NoiseShell
open Real Set MeasureTheory Floor Rate Unequal Noise
noncomputable section
variable {ρ L e : ℝ} {u : ℝ → ℝ}

def noisyTrack (w d e x y z : ℝ) : Prop :=
  ∃ X v, (1/3:ℝ)^2 ≤ X^2+v^2 ∧ X^2+v^2 ≤ (4/3:ℝ)^2 ∧
    |X-x| ≤ e ∧ |osc X v w 0.8-y| ≤ e ∧ |osc X v w 1.6+d-z| ≤ e

def noisySeen (w d e z₁ z₂ : ℝ) : Prop :=
  ∃ i j : Bool,
    noisyTrack w d e (Unequal.sign i p) (Unequal.sign j q) z₁ ∧
    noisyTrack w d e (-(Unequal.sign i p)) (-(Unequal.sign j q)) z₂

private theorem radius (w X v x y : ℝ) (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (hx : |x| ≤ 0.1) (hy : |y| = 0.5)
    (hX : |X-x| ≤ 0.01) (hY : |osc X v w 0.8-y| ≤ 0.01) :
    (1/3:ℝ)^2 ≤ X^2+v^2 ∧ X^2+v^2 ≤ (4/3:ℝ)^2 := by
  obtain ⟨_,gl,gu,_⟩ := Obstruction.prefix_bound w hw hw'
  have hb : |X| ≤ 0.11 := by
    linarith only [(abs_le.mp ((abs_abs_sub_abs_le_abs_sub X x).trans hX)).2,hx]
  have hcx : |cos (w*0.8)*X| ≤ 0.11 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      (by simpa using hb)
  have hp := (abs_abs_sub_abs_le_abs_sub (osc X v w 0.8) y).trans hY
  rw [hy] at hp
  have h := abs_abs_sub_abs_le_abs_sub (osc X v w 0.8) (Obstruction.G w 0.8*v)
  rw [show osc X v w 0.8 - Obstruction.G w 0.8*v = cos (w*0.8)*X by
        unfold osc Obstruction.G; ring, abs_mul,
      abs_of_pos (show 0 < Obstruction.G w 0.8 by linarith only [gl])] at h
  obtain ⟨l,r⟩ := abs_le.mp (h.trans hcx)
  obtain ⟨l',r'⟩ := abs_le.mp hp
  have vl := mul_le_mul_of_nonneg_right gl (abs_nonneg v)
  have vu := mul_le_mul_of_nonneg_right gu (abs_nonneg v)
  have lv : 0.45 ≤ |v| := by linarith only [r,l',vu]
  have uv : |v| ≤ 1 := by linarith only [l,r',vl]
  have lo := pow_le_pow_left₀ (by norm_num) lv 2
  have hi := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hb 2)
    (pow_le_pow_left₀ (abs_nonneg _) uv 2)
  rw [sq_abs] at lo
  rw [sq_abs,sq_abs] at hi
  constructor <;> linarith only [lo,hi,sq_nonneg X]

private theorem lift_track {w d x y z : ℝ} (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (hx : |x| ≤ 0.1) (hy : |y| = 0.5)
    (ht : track (coeff w) 1 d (min e 0.01) x y z) :
    noisyTrack w d e x y z := by
  have hs := (Obstruction.prefix_bound w hw hw').2.2.2
  have hb : coefB w 0.8 1.6 = coeff w := by
    unfold coefB coeff Alias.coeff
    rw [show w*1.6 = 2*(w*0.8) by ring, Real.sin_two_mul, div_eq_iff hs.ne']
    ring
  have hj : coefJ w 0.8 1.6 = 1 := by
    unfold coefJ
    rw [show (1.6:ℝ)-0.8 = 0.8 by norm_num, div_self hs.ne']
  have hp := physical w 0.8 1.6 0 d (min e 0.01) x y z hw.ne' hs.ne'
  simp only [hb,hj,mul_zero,sub_zero,add_zero] at hp
  obtain ⟨X,v,hX,hY,hZ⟩ := hp.mp ht
  obtain ⟨l,r⟩ := radius w X v x y hw hw' hx hy (le_min_iff.mp hX).2 (le_min_iff.mp hY).2
  exact ⟨X,v,l,r,(le_min_iff.mp hX).1,(le_min_iff.mp hY).1,(le_min_iff.mp hZ).1⟩

theorem lift {w d x y : ℝ} (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (ht : seen (coeff w) 1 d (min e 0.01) 0 0 p q x y) :
    noisySeen w d e x y := by
  obtain ⟨i,j,t₁,t₂⟩ := ht
  simp only [zero_add,zero_sub] at t₁ t₂
  have abs_sign (s : Bool) (a : ℝ) : |Unequal.sign s a| = |a| := by
    cases s <;> simp [Unequal.sign]
  have hx : |Unequal.sign i p| ≤ 0.1 := by
    rw [abs_sign,abs_of_pos prefix_data.1]; exact prefix_data.2.1
  have hy : |Unequal.sign j q| = 0.5 := by rw [abs_sign]; norm_num [q]
  exact ⟨i,j,lift_track hw hw' hx hy t₁,lift_track hw hw'
    (by rwa [abs_neg]) (by rwa [abs_neg]) t₂⟩

theorem value_small (hL : 0 ≤ L) (hρ : 0 ≤ ρ) :
    value low high 0.8 ρ L < R*0.01 := by
  have H := Physical.window
  have hv : value low high 0.8 ρ L ≤ (high^2-low^2)*0.5*0.8^4/24 := by
    apply csSup_le ⟨_,zero_level low high 0.8 ρ L⟩
    rintro m ⟨v,hv,hs⟩
    have one : Law 0.8 ρ L (fun _ => 1) :=
      ⟨fun _ _ => by simpa using hρ,fun _ _ _ _ => by
        simp only [sub_self,abs_zero]; exact mul_nonneg hL (abs_nonneg _)⟩
    apply le_trans (hs _ _ one one)
    simp only [drive,one_mul]
    exact Convolution.bounded_difference low high 0.8 0.5 v H.hw H.hwz.le H.hz H.ht.le H.hT
      hv.1 hv.2
  obtain ⟨_,_,hb,hc⟩ := prefix_data
  obtain ⟨_,_,_,l,t⟩ := frequencies
  unfold R
  rw [l,t] at hv
  linarith only [hv,hb,hc]

/-- A worst-case pair at any nonnegative e with R e > value.
Initial positions and velocities (and both gain functions) may depend
on the chosen command, but the two noisy prefix reports are fixed. -/
theorem all_frame_floor (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hv : value low high 0.8 ρ L < R*e) (hu : legal 0.8 u) :
    ∃ f g x y, Law 0.8 ρ L f ∧ Law 0.8 ρ L g ∧ x ≤ y ∧
      noisySeen low (drive low 0.8 f u) e x y ∧
      noisySeen high (drive high 0.8 g u) e x y ∧
      ∀ estimate : ℝ → ℝ → ℝ,
        0.0525 ≤ max |estimate x y-low^2| |estimate x y-high^2| := by
  have hv' : value low high 0.8 ρ L < R*min e 0.01 := by
    rcases le_total e 0.01 with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      exact value_small hL hρ
  obtain ⟨f,g,hf,hg,x,y,hxy,hx,hy⟩ :=
    Noise.impossible (le_min he (by norm_num)) hρ hL hv' hu
  obtain ⟨hl,hlt,_,l,t⟩ := frequencies
  refine ⟨f,g,x,y,hf,hg,hxy,lift hl (by linarith only [l]) hx,
    lift (hl.trans hlt) t.le hy,?_⟩
  intro est
  rw [l,t]
  exact Obstruction.accuracy_floor _

#print axioms lift
#print axioms value_small
#print axioms all_frame_floor
end
end NoiseShell

