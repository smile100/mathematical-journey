import Saddle
import Mass

/-!
Closed expression for the value of a balanced certificate.
No maximization or integration remains after specifying the times.
-/
namespace Formula
open Set Real MeasureTheory Rate Obstruction Convolution Saddle
noncomputable section

variable {w z T ρ L s b c e : ℝ} {f g : ℝ → ℝ}

/-- First moment of a positive-time response. -/
def moment (v x : ℝ) : ℝ := (sin (v*x) - v*x*cos (v*x))/v^3

def loss (v s b c : ℝ) : ℝ := moment v c + moment v s - 2*moment v b

def tail (v c T : ℝ) : ℝ := (cos (v*c) - cos (v*T))/v^2

def score (w z T ρ L s b c e : ℝ) : ℝ :=
  ((1-ρ)*tail w c T - (1+ρ)*tail z e T - L*(loss w s b c + loss z s b e))/2

theorem moment_eq (v : ℝ) (hv : 0 < v) (x y : ℝ) :
    (∫ r in x..y, G v r * r) = moment v y - moment v x := by
  have hd (r : ℝ) : HasDerivAt (moment v) (G v r * r) r := by
    have ht := (hasDerivAt_id' r).const_mul v
    convert ((ht.sin.sub (ht.mul ht.cos)).div_const (v^3)) using 1
    unfold G
    field_simp
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (((cont v).mul continuous_id').intervalIntegrable x y)

theorem pulse_int (K : ℝ → ℝ) (hs : 0 ≤ s) (hsb : s ≤ b) (hbt : b ≤ T)
    (hk : ContinuousOn K (Icc 0 T)) :
    2*(∫ r in (0:ℝ)..T, K r * pulse s b r) =
      (∫ r in b..T, K r) - ∫ r in s..b, K r := by
  let k := fun _ : ℝ => (0.5:ℝ)
  have hi := Weighted.window_integrable k b T T continuousOn_const
  have hj := Weighted.window_integrable k s b T continuousOn_const
  have eq : (∫ r in (0:ℝ)..T, K r * pulse s b r) =
      (∫ r in (0:ℝ)..T, K r*((Ioc b T).indicator k r - (Ioc s b).indicator k r)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (hs.trans (hsb.trans hbt))]
    intro r hr
    by_cases hrs : r ≤ s
    · have h₁ : r ∉ Ioc s b := fun h => (not_lt.mpr hrs) h.1
      have h₂ : r ∉ Ioc b T := fun h => (not_lt.mpr (hrs.trans hsb)) h.1
      simp [k,pulse,h₁,h₂,hrs]
    by_cases hrb : r ≤ b
    · have h₁ : r ∈ Ioc s b := ⟨lt_of_not_ge hrs,hrb⟩
      have h₂ : r ∉ Ioc b T := fun h => (not_lt.mpr hrb) h.1
      simp [k,pulse,h₁,h₂,hrs,hrb]
    have h₁ : r ∉ Ioc s b := fun h => hrb h.2
    have h₂ : r ∈ Ioc b T := ⟨lt_of_not_ge hrb,hr.2⟩
    simp [k,pulse,h₁,h₂,hrs,hrb]
  rw [eq]
  rw [← uIcc_of_le (hs.trans (hsb.trans hbt))] at hk
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hi.continuousOn_mul hk) (hj.continuousOn_mul hk),
    Weighted.window_eq _ _ _ _ _ (hs.trans hsb) hbt le_rfl,
    Weighted.window_eq _ _ _ _ _ hs hsb hbt]
  unfold k
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  ring


private theorem ramp_int (v a d x y : ℝ) (hv : 0 < v) (hxy : x ≤ y)
    (h : ∀ r ∈ Icc x y, f r = a + d*r) :
    (∫ r in x..y, G v r * f r) = (∫ r in x..y, G v r)*a +
        (moment v y - moment v x)*d := by
  have h1 : IntervalIntegrable (fun r => G v r*a) volume x y :=
    ((cont v).mul continuous_const).intervalIntegrable x y
  have h2 : IntervalIntegrable (fun r => G v r*r*d) volume x y :=
    (((cont v).mul continuous_id').mul continuous_const).intervalIntegrable x y
  rw [← moment_eq v hv,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add h1 h2]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hxy]
  intro r hr
  simp only [h r hr]; ring

/-- On a ramp with a constant tail, balanced kernel masses remove all
dependence on the affine intercept. The tail may have zero length. -/
theorem drive_eq (hv : 0 < w) (hs : 0 ≤ s) (hsb : s ≤ b) (hbc : b ≤ c) (hc : c ≤ T)
    (hx : (∫ r in s..b, G w r) = ∫ r in b..c, G w r)
    (hf : ContinuousOn f (Icc 0 T)) (d k : ℝ)
    (hfr : ∀ r ∈ Icc s c, f r = f b + d*(r-b))
    (hfc : c < T → ∀ r ∈ Icc c T, f r = k) :
    2*drive w T f (pulse s b) = k*tail w c T + d*loss w s b c := by
  have hbt := hbc.trans hc
  have H : ContinuousOn (fun r => G w r*f r) (Icc 0 T) := (cont w).continuousOn.mul hf
  have int (a d : ℝ) (ha : 0 ≤ a) (had : a ≤ d) (hd : d ≤ T) :
      IntervalIntegrable (fun r => G w r*f r) volume a d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le had]
    exact H.mono (Icc_subset_Icc ha hd)
  have eq (a d' : ℝ) (ha : s ≤ a) (had : a ≤ d') (hd : d' ≤ c) :
      (∫ r in a..d', G w r * f r) = (∫ r in a..d', G w r)*(f b-d*b) +
        (moment w d' - moment w a)*d := by
    apply ramp_int _ _ _ _ _ hv had
    intro r hr
    rw [hfr r ⟨ha.trans hr.1,hr.2.trans hd⟩]
    ring
  have out : (∫ r in c..T, G w r*f r) = tail w c T*k := by
    rcases hc.eq_or_lt with h|h
    · rw [h,intervalIntegral.integral_same,tail,sub_self,zero_div,zero_mul]
    unfold tail
    rw [← Mass.integral _ hv,← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hc]
    intro r hr
    simp only [hfc h r hr]
  unfold drive D
  simp only [← mul_assoc]
  rw [pulse_int _ hs hsb hbt H,
    ← intervalIntegral.integral_add_adjacent_intervals (int b c (hs.trans hsb) hbc hc)
      (int c T ((hs.trans hsb).trans hbc) hc le_rfl),out,
    eq b c hsb hbc le_rfl,eq s b le_rfl hsb hbc,hx]
  unfold loss
  ring

theorem exact (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hbc : b ≤ c) (hc : c ≤ T) (hbe : b ≤ e) (he : e ≤ T)
    (hx : (∫ r in s..b, G w r) = ∫ r in b..c, G w r)
    (hy : (∫ r in s..b, G z r) = ∫ r in b..e, G z r)
    (hf : Law T ρ L f) (hg : Law T ρ L g)
    (hfr : ∀ r ∈ Icc s c, f r = f b - L*(r-b))
    (hgr : ∀ r ∈ Icc s e, g r = g b + L*(r-b))
    (hfc : ∀ r ∈ Icc c T, f r = 1-ρ)
    (hge : e < T → ∀ r ∈ Icc e T, g r = 1+ρ)
    (hzr : ∀ r ∈ Icc 0 s, field w z f g r = 0)
    (hn : ∀ r ∈ Icc s b, field w z f g r ≤ 0)
    (hp : ∀ r ∈ Icc b T, 0 ≤ field w z f g r) :
    value w z T ρ L = score w z T ρ L s b c e := by
  have a := (Saddle.optimal H hρ hL hs hsb hbc hc hbe he hx hy
    hf hg hfr hgr hfc hge hzr hn hp).2.1
  have i := drive_eq H.hw hs hsb hbc hc hx (hf.continuous hL) (-L) (1-ρ)
    (fun r hr => by rw [hfr r hr]; ring) (fun _ => hfc)
  have j := drive_eq (H.hw.trans H.hwz) hs hsb hbe he hy (hg.continuous hL) L (1+ρ) hgr hge
  unfold score
  linarith only [a,i,j]

#print axioms moment_eq
#print axioms drive_eq
#print axioms exact
end
end Formula
