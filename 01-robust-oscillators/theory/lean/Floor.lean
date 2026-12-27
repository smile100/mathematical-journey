import Alias

/-!
A noiseless minimax error floor at times 0, 0.8 and 1.6. The two squared
frequencies differ by 0.105. For each integrable command of one sign there
are two admissible gains and a common report. In either model both particles
share a gain, and each initial state lies in the required annulus.
-/
namespace Floor
open Real Set MeasureTheory Unequal Convolution
noncomputable section

def low : ℝ := √0.5
def high : ℝ := √0.605
abbrev coeff := Alias.coeff
def B : ℝ := coeff low
def C : ℝ := coeff high
def q : ℝ := 0.5
def p : ℝ := (B-C)*q/2

theorem frequencies :
    0 < low ∧ low < high ∧ high ≤ 1 ∧ low^2 = 0.5 ∧ high^2 = 0.605 := by
  have h₁ : 0 < low := Real.sqrt_pos.2 (by norm_num)
  have h₂ : 0 < high := Real.sqrt_pos.2 (by norm_num)
  have l : low^2 = 0.5 := Real.sq_sqrt (by norm_num)
  have h : high^2 = 0.605 := Real.sq_sqrt (by norm_num)
  refine ⟨h₁,?_,?_,l,h⟩ <;> nlinarith only [l,h,h₁,h₂]

theorem prefix_data : 0 < p ∧ p ≤ 0.1 ∧ 0 ≤ B ∧ 0 ≤ C := by
  obtain ⟨hl,hlt,hh,l,h⟩ := frequencies
  have hlo := (Obstruction.prefix_bound low hl (by linarith only [l])).1
  have hhi := (Obstruction.prefix_bound high (hl.trans hlt) (by linarith only [h])).1
  have ha : cos (high*0.8) < cos (low*0.8) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith only [hl])
      (by linarith only [hh,Real.two_le_pi]) (by linarith only [hlt])
  unfold p q B C coeff Alias.coeff
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hlo,hhi,Real.cos_le_one (low*0.8)]

-- Reverse the ordering at time zero only in the higher-frequency model.
theorem gap : gap4 B 1 C 1 p q ≤ 0 := by
  apply (gap4_le _ _ _ _ _ _ _).2
  refine ⟨true,true,false,true,?_⟩
  have he : pairGap B 1 C 1 p q true true false true = 0 := by
    simp only [pairGap,Unequal.sign,if_true,Bool.false_eq_true,if_false,p]
    ring
  rw [he,abs_zero]


-- Keep the actual squared frequency in the lower bound.
theorem impulse_lower (v r : ℝ) (hv : 0 < v) (hr : 0 ≤ r) (hr1 : r ≤ 4/5) :
    (1-v^2*(4/5)^2/6)*r ≤ Obstruction.G v r := by
  have hp := mul_nonneg hv.le hr
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr1 2)
    (mul_nonneg (pow_nonneg hv.le 3) hr)
  unfold Obstruction.G
  rw [le_div_iff₀ hv]
  linarith only [Kernel.cubic_sin (v*r) hp,h]

theorem impulse_comparison (w z r : ℝ)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 4/5) (hlo : w^2 = 0.5) (hhi : z^2 = 0.605) :
    |Obstruction.G w r - Obstruction.G z r| ≤
      (21/3529)*(Obstruction.G w r + Obstruction.G z r) := by
  obtain ⟨lo,hi⟩ := Kernel.secant w z r hw hwz hz hr hr1
  have hn : 0 ≤ Obstruction.G w r - Obstruction.G z r :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (pow_nonneg hr 3) (by norm_num)))
      (sub_nonneg.mpr (pow_le_pow_left₀ hw.le hwz 2))) lo
  have hdiff : Obstruction.G w r - Obstruction.G z r ≤ (7/625)*r := by
    apply le_trans hi
    rw [hlo,hhi]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr1 2) hr]
  have hw' := impulse_lower w r hw hr hr1
  have hz' := impulse_lower z r (hw.trans_le hwz) hr hr1
  rw [hlo] at hw'
  rw [hhi] at hz'
  rw [abs_of_nonneg hn]
  linarith only [hdiff,hw',hz']

open Obstruction in
theorem strong_nonneg (w z T : ℝ) (u : ℝ → ℝ)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1)
    (hT : 0 ≤ T) (hT' : T ≤ 4/5) (hlo : w^2 = 0.5) (hhi : z^2 = 0.605)
    (hint : IntervalIntegrable u volume 0 T) (hu : ∀ r ∈ Icc 0 T, 0 ≤ u r) :
    |D w T u - D z T u| ≤ (21/3529)*(|D w T u| + |D z T u|) := by
  have gi (v : ℝ) : IntervalIntegrable (fun r => G v r * u r) volume 0 T := by
    have hc : Continuous (G v) :=
      (Real.continuous_sin.comp ((continuous_const (y := v)).mul continuous_id)).div_const v
    exact hint.continuousOn_mul hc.continuousOn
  have hpt (r : ℝ) (hr : r ∈ Icc 0 T) :
      |G w r * u r - G z r * u r| ≤ (21/3529)*(G w r * u r + G z r * u r) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (hu r hr), ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (impulse_comparison w z r hw hwz hz hr.1 (hr.2.trans hT') hlo hhi) (hu r hr)
  unfold D
  rw [← intervalIntegral.integral_sub (gi w) (gi z)]
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs hT)
  apply le_trans (intervalIntegral.integral_mono_on hT ((gi w).sub (gi z)).abs
    (((gi w).add (gi z)).const_mul ((21:ℝ)/3529)) hpt)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (gi w) (gi z)]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) (by norm_num)

theorem strong (w z T : ℝ) (u : ℝ → ℝ)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1)
    (hT : 0 ≤ T) (hT' : T ≤ 4/5) (hlo : w^2 = 0.5) (hhi : z^2 = 0.605)
    (hint : IntervalIntegrable u volume 0 T)
    (hu : (∀ r ∈ Icc 0 T, 0 ≤ u r) ∨ (∀ r ∈ Icc 0 T, u r ≤ 0)) :
    |D w T u - D z T u| ≤ (21/3529)*(|D w T u| + |D z T u|) := by
  rcases hu with hp | hn
  · exact strong_nonneg w z T u hw hwz hz hT hT' hlo hhi hint hp
  · have h := strong_nonneg w z T (fun r => -u r) hw hwz hz hT hT' hlo hhi
      hint.neg (fun r hr => neg_nonneg.mpr (hn r hr))
    have hneg (v : ℝ) : D v T (fun r => -u r) = -D v T u := by
      simp only [D, mul_neg, intervalIntegral.integral_neg]
    rw [hneg, hneg, abs_neg, abs_neg, neg_sub_neg, abs_sub_comm] at h
    exact h

theorem common_report (ρ : ℝ) (u : ℝ → ℝ) (hr : 21/3529 ≤ ρ)
    (hint : IntervalIntegrable u volume 0 0.8)
    (hu : (∀ r ∈ Icc 0 0.8, 0 ≤ u r) ∨ (∀ r ∈ Icc 0 0.8, u r ≤ 0)) :
    ∃ a b, |a| ≤ ρ ∧ |b| ≤ ρ ∧
      ambiguous B 1 C 1 ((1+a)*D low 0.8 u) ((1+b)*D high 0.8 u) 0 0 0 p q := by
  obtain ⟨hl,hlt,hh,l,h⟩ := frequencies
  obtain ⟨_,_,hb,hc⟩ := prefix_data
  have hd := strong low high 0.8 u hl hlt.le hh (by norm_num) (by norm_num)
    l h hint hu
  have hg := Gain.no_improvement 0 _ _ ρ
    (hd.trans (mul_le_mul_of_nonneg_right hr (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  apply (Gain.exact _ _ _ _ _ _ _ _ _ _ _ _ hb zero_le_one hc zero_le_one
    le_rfl (by linarith only [hr])).2
  simp only [mul_zero,sub_zero]
  rw [abs_zero] at hg
  exact (add_le_add hg gap).trans (by norm_num)

def shellSeen (w d z₁ z₂ : ℝ) : Prop :=
  ∃ i j : Bool,
    Alias.shellTrack w d (Unequal.sign i p) (Unequal.sign j q) z₁ ∧
    Alias.shellTrack w d (-(Unequal.sign i p)) (-(Unequal.sign j q)) z₂

theorem lift_seen (w d z₁ z₂ : ℝ) (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (ht : seen (coeff w) 1 d 0 0 0 p q z₁ z₂) : shellSeen w d z₁ z₂ := by
  obtain ⟨i,j,t₁,t₂⟩ := ht
  simp only [zero_add,zero_sub] at t₁ t₂
  have abs_sign (s : Bool) (a : ℝ) : |Unequal.sign s a| = |a| := by
    cases s <;> simp [Unequal.sign]
  have hx : |Unequal.sign i p| ≤ 0.1 := by
    rw [abs_sign, abs_of_pos prefix_data.1]; exact prefix_data.2.1
  have hy : |Unequal.sign j q| = 0.5 := by rw [abs_sign]; norm_num [q]
  exact ⟨i,j,Alias.lift_track _ _ _ _ _ hw hw' hx hy t₁,
    Alias.lift_track _ _ _ _ _ hw hw' (by rwa [abs_neg]) (by rwa [abs_neg]) t₂⟩

theorem physical_alias (ρ : ℝ) (u : ℝ → ℝ) (hr : 21/3529 ≤ ρ)
    (hint : IntervalIntegrable u volume 0 0.8)
    (hu : (∀ r ∈ Icc 0 0.8, 0 ≤ u r) ∨ (∀ r ∈ Icc 0 0.8, u r ≤ 0)) :
    ∃ a b z₁ z₂, |a| ≤ ρ ∧ |b| ≤ ρ ∧ z₁ ≤ z₂ ∧
      shellSeen low ((1+a)*D low 0.8 u) z₁ z₂ ∧
      shellSeen high ((1+b)*D high 0.8 u) z₁ z₂ := by
  obtain ⟨hl,hlt,_,l,h⟩ := frequencies
  obtain ⟨a,b,ha,hb,z₁,z₂,hz,ht₁,ht₂⟩ := common_report ρ u hr hint hu
  exact ⟨a,b,z₁,z₂,ha,hb,hz,lift_seen _ _ _ _ hl (by linarith only [l]) ht₁,
    lift_seen _ _ _ _ (hl.trans hlt) (by linarith only [h]) ht₂⟩


/-- Any estimator may depend on the chosen action and the fixed prefix.
The same sorted final pair must receive the same estimate in both models. -/
theorem accuracy_floor (ρ : ℝ) (u : ℝ → ℝ) (hr : 21/3529 ≤ ρ)
    (hint : IntervalIntegrable u volume 0 0.8)
    (hu : (∀ r ∈ Icc 0 0.8, 0 ≤ u r) ∨ (∀ r ∈ Icc 0 0.8, u r ≤ 0))
    (estimate : ℝ → ℝ → ℝ) :
    ∃ a b z₁ z₂, |a| ≤ ρ ∧ |b| ≤ ρ ∧ z₁ ≤ z₂ ∧
      shellSeen low ((1+a)*D low 0.8 u) z₁ z₂ ∧
      shellSeen high ((1+b)*D high 0.8 u) z₁ z₂ ∧
      (0.0525 ≤ |estimate z₁ z₂-low^2| ∨ 0.0525 ≤ |estimate z₁ z₂-high^2|) := by
  obtain ⟨a,b,z₁,z₂,ha,hb,hz,hs,ht⟩ := physical_alias ρ u hr hint hu
  refine ⟨a,b,z₁,z₂,ha,hb,hz,hs,ht,?_⟩
  obtain ⟨_,_,_,l,h⟩ := frequencies
  rw [l,h]
  by_contra! he
  linarith only [(abs_lt.mp he.1).2,(abs_lt.mp he.2).1]

#print axioms frequencies
#print axioms prefix_data
#print axioms impulse_comparison
#print axioms strong
#print axioms common_report
#print axioms lift_seen
#print axioms physical_alias
#print axioms accuracy_floor
end
end Floor
