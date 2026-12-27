import Critical
namespace Rate
open Real Set MeasureTheory Obstruction Convolution
noncomputable section

structure Window (w z T : ℝ) : Prop where
  hw : 0 < w
  hwz : w < z
  hz : z ≤ 1
  ht : 0 < T
  hT : T ≤ 4/5

structure Law (T ρ L : ℝ) (f : ℝ → ℝ) : Prop where
  band : ∀ x ∈ Icc 0 T, |f x - 1| ≤ ρ
  rate : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |f x - f y| ≤ L*|x-y|

def drive (w T : ℝ) (f u : ℝ → ℝ) := D w T (fun r => f r * u r)
def field (w z : ℝ) (f g : ℝ → ℝ) (r : ℝ) := G w r * f r - G z r * g r
def legal (T : ℝ) (u : ℝ → ℝ) : Prop :=
  IntervalIntegrable u volume 0 T ∧ ∀ r ∈ Icc 0 T, |u r| ≤ 0.5

variable {w z T ρ L : ℝ} {f g : ℝ → ℝ}
theorem pos (v r : ℝ) (hv : 0 < v) (hv1 : v ≤ 1) (hr : 0 < r) (hr1 : r ≤ 4/5) :
    0 < G v r := lt_of_lt_of_le (mul_pos (by norm_num) hr)
      (OneSign.impulse_lower v r hv hv1 hr.le hr1)

theorem cont (v : ℝ) : Continuous (G v) :=
  (Real.continuous_sin.comp ((continuous_const (y := v)).mul continuous_id)).div_const v

theorem limits (H : Window w z T) (r : ℝ) (hr : r ∈ Icc 0 T) :
    0 ≤ G z r ∧ G z r ≤ G w r ∧ G w r ≤ r := by
  have hw1 := H.hwz.le.trans H.hz
  have hr' := hr.2.trans H.hT
  have h0 := H.hw.trans H.hwz
  have lo := (Kernel.secant w z r H.hw H.hwz.le H.hz hr.1 hr').1
  refine ⟨(mul_nonneg (by norm_num) hr.1).trans
    (OneSign.impulse_lower z r h0 H.hz hr.1 hr'), sub_nonneg.mp ?_, ?_⟩
  · exact (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (pow_nonneg hr.1 3)
      (by norm_num))) (sub_nonneg.mpr (pow_le_pow_left₀ H.hw.le H.hwz.le 2))).trans lo
  · unfold G
    rw [div_le_iff₀ H.hw,mul_comm r w]
    exact Real.sin_le (mul_nonneg H.hw.le hr.1)

theorem g_lip (v x y : ℝ) (hv : 0 < v) :
    |G v x - G v y| ≤ |x-y| := by
  unfold G
  rw [← sub_div,abs_div,abs_of_pos hv,div_le_iff₀ hv,Real.sin_sub_sin,abs_mul,abs_mul]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=(v*x-v*y)/2))
     (abs_nonneg (2:ℝ))) (Real.abs_cos_le_one ((v*x+v*y)/2)) (abs_nonneg _) (by positivity)
  refine le_trans h ?_
  rw [← mul_sub,abs_div,abs_mul,abs_of_pos hv,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact le_of_eq (by ring)

theorem Law.continuous (h : Law T ρ L f) (hL : 0 ≤ L) : ContinuousOn f (Icc 0 T) := by
  have hh : LipschitzOnWith ⟨L,hL⟩ f (Icc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    exact h.rate x hx y hy
  exact hh.continuousOn

theorem single_lip {v : ℝ} (h : Law T ρ L f) (hr : ρ ≤ 1)
    (hv : 0 < v) (gv : ∀ x ∈ Icc 0 T, |G v x| ≤ 1)
    (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T) :
    |G v x*f x-G v y*f y| ≤ (2+L)*|x-y| := by
  have hf := abs_le.mp (h.band x hx)
  have hb : |f x| ≤ 2 := by rw [abs_le];constructor <;> linarith
  rw [show G v x*f x-G v y*f y =
      (G v x-G v y)*f x + G v y*(f x-f y) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  apply le_trans (add_le_add (mul_le_mul (g_lip v x y hv) hb (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul (gv y hy) (h.rate x hx y hy) (abs_nonneg _) zero_le_one))
  exact le_of_eq (by ring)

theorem field_lip (H : Window w z T) (hr : ρ ≤ 1) (hf : Law T ρ L f) (hg : Law T ρ L g)
    (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T) :
    |field w z f g x - field w z f g y| ≤ (4+2*L)*|x-y| := by
  have bw (r : ℝ) (hr' : r ∈ Icc 0 T) : |G w r| ≤ 1 := by
    obtain ⟨a,b,c⟩ := limits H r hr'
    rw [abs_of_nonneg (a.trans b)]
    linarith only [c,hr'.2,H.hT]
  have bz (r : ℝ) (hr' : r ∈ Icc 0 T) : |G z r| ≤ 1 := by
    obtain ⟨a,b,c⟩ := limits H r hr'
    rw [abs_of_nonneg a]
    linarith only [b,c,hr'.2,H.hT]
  unfold field
  rw [sub_sub_sub_comm]
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add (single_lip hf hr H.hw bw x hx y hy)
    (single_lip hg hr (H.hw.trans H.hwz) bz x hx y hy))
  exact le_of_eq (by ring)

theorem field_integral (w z : ℝ) (ht : 0 < T) (hL : 0 ≤ L)
    (hf : Law T ρ L f) (hg : Law T ρ L g) (u : ℝ → ℝ)
    (hu : IntervalIntegrable u volume 0 T) :
    (∫ r in (0:ℝ)..T, field w z f g r * u r) = drive w T f u - drive z T g u := by
  have fi := hf.continuous hL
  have gi := hg.continuous hL
  rw [← uIcc_of_le ht.le] at fi gi
  have f1 := (hu.continuousOn_mul fi).continuousOn_mul (cont w).continuousOn
  have g1 := (hu.continuousOn_mul gi).continuousOn_mul (cont z).continuousOn
  unfold drive D
  rw [← intervalIntegral.integral_sub f1 g1]
  simp only [field,sub_mul,mul_assoc]

theorem energy_cap (ht : 0 < T) (ht' : T ≤ 4/5) (u : ℝ → ℝ) (hu : legal T u) :
    IntervalIntegrable (fun x => (u x)^2) volume 0 T ∧
    (∫ r in (0:ℝ)..T, (u r)^2) ≤ 0.2 := by
  have hb (r : ℝ) (hr : r ∈ Icc 0 T) : (u r)^2 ≤ 0.25 := by
    have a := pow_le_pow_left₀ (abs_nonneg _) (hu.2 r hr) 2
    rw [sq_abs] at a
    linarith
  have hc : IntervalIntegrable (fun _ : ℝ => (0.25:ℝ)) volume 0 T := intervalIntegrable_const
  have hi : IntervalIntegrable (fun x => (u x)^2) volume 0 T := by
    apply hc.mono_fun'
    · rw [uIoc_of_le ht.le]
      simp only [sq]
      exact hu.1.aestronglyMeasurable.mul hu.1.aestronglyMeasurable
    · rw [uIoc_of_le ht.le]
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a:=0) (b:=T))] with r hr
      change ‖(u r)^2‖ ≤ (0.25:ℝ)
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hb r ⟨hr.1.le,hr.2⟩
  refine ⟨hi,(intervalIntegral.integral_mono_on ht.le hi hc hb).trans ?_⟩
  rw [intervalIntegral.integral_const,smul_eq_mul];linarith

#print axioms field_lip
#print axioms field_integral
#print axioms energy_cap
end
end Rate
