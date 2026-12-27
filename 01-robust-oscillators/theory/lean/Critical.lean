import OneSign
import Gain

/-!
Exact threshold for a fixed pair and a fixed horizon. The endpoint
comparison controls every command of one sign. Below the threshold a
continuous nonnegative pulse near the endpoint suffices.
-/
namespace Critical
open Real Set MeasureTheory Obstruction Convolution
noncomputable section

private theorem cont (v : ℝ) : Continuous (G v) :=
  (Real.continuous_sin.comp ((continuous_const (y := v)).mul continuous_id)).div_const v

private theorem pos (v r : ℝ) (hv : 0 < v) (hv1 : v ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 4/5) : 0 < G v r :=
  lt_of_lt_of_le (mul_pos (by norm_num) hr) (OneSign.impulse_lower v r hv hv1 hr.le hr1)

private theorem dg (v r : ℝ) (hv : 0 < v) :
    HasDerivAt (G v) (cos (v*r)) r := by
  unfold G
  convert (((hasDerivAt_id' r).const_mul v).sin.div_const v) using 1
  field_simp

private theorem dc (v r : ℝ) (hv : 0 < v) :
    HasDerivAt (fun s => cos (v*s)) (-(v^2)*G v r) r := by
  convert ((hasDerivAt_id' r).const_mul v).cos using 1
  unfold G
  field_simp
  ring

def wronskian (w z r : ℝ) := cos (z*r)*G w r - G z r*cos (w*r)

theorem ratio_strict (w z T : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (hT : T ≤ 4/5) : StrictAntiOn (fun r => G z r / G w r) (Ioc 0 T) := by
  have hz0 := hw.trans hwz
  have hw1 := hwz.le.trans hz
  have der (r : ℝ) : HasDerivAt (wronskian w z) ((w^2-z^2)*G w r*G z r) r := by
    unfold wronskian
    convert ((dc z r hz0).mul (dg w r hw)).sub ((dg z r hz0).mul (dc w r hw)) using 1
    ring
  have anti : StrictAntiOn (wronskian w z) (Icc 0 T) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (f' := fun r => (w^2-z^2)*G w r*G z r)
      (fun r _ => (der r).continuousAt.continuousWithinAt)
      (fun r _ => (der r).hasDerivWithinAt)
    intro r hr
    rw [interior_Icc] at hr
    have hr1 := hr.2.le.trans hT
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr (pow_lt_pow_left₀ hwz hw.le (by norm_num : (2:ℕ) ≠ 0)))
      (pos w r hw hw1 hr.1 hr1)) (pos z r hz0 hz hr.1 hr1)
  have rg (r : ℝ) (hr : r ∈ Ioc 0 T) :
      HasDerivAt (fun s => G z s / G w s) (wronskian w z r / G w r ^ 2) r := by
    unfold wronskian
    exact (dg z r hz0).div (dg w r hw) (pos w r hw hw1 hr.1 (hr.2.trans hT)).ne'
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc _ _)
    (f' := fun r => wronskian w z r / G w r ^ 2)
    (fun r hr => (rg r hr).continuousAt.continuousWithinAt)
    (fun r hr => (rg r (interior_subset hr)).hasDerivWithinAt)
  intro r hr
  have hi : r ∈ Ioc 0 T := interior_subset hr
  have h0 : wronskian w z 0 = 0 := by simp [wronskian,G]
  have h := anti (left_mem_Icc.mpr (hi.1.le.trans hi.2)) (Ioc_subset_Icc_self hi) hi.1
  rw [h0] at h
  exact div_neg_of_neg_of_pos h (pow_pos (pos w r hw hw1 hi.1 (hi.2.trans hT)) 2)

theorem pointwise (w z T ρ : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (ht : 0 < T) (hT : T ≤ 4/5) (hρ : 0 ≤ ρ)
    (he : G w T - G z T ≤ ρ*(G w T + G z T))
    (r : ℝ) (hr : r ∈ Icc 0 T) : |G w r - G z r| ≤ ρ*(G w r + G z r) := by
  rcases hr.1.eq_or_lt with h0|hp
  · simp [← h0,G]
  have hr1 := hr.2.trans hT
  have a := pos w r hw (hwz.le.trans hz) hp hr1
  have b := pos w T hw (hwz.le.trans hz) ht hT
  have h := (ratio_strict w z T hw hwz hz hT).antitoneOn
    (show r ∈ Ioc 0 T from ⟨hp,hr.2⟩) (right_mem_Ioc.mpr ht) hr.2
  rw [div_le_div_iff₀ b a] at h
  have hn : 0 ≤ G w r - G z r :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (pow_nonneg hp.le 3) (by norm_num)))
      (sub_nonneg.mpr (pow_le_pow_left₀ hw.le hwz.le 2)))
      (Kernel.secant w z r hw hwz.le hz hp.le hr1).1
  rw [abs_of_nonneg hn]
  apply le_of_mul_le_mul_left _ b
  linarith only [mul_le_mul_of_nonneg_right he a.le, h, mul_le_mul_of_nonneg_left h hρ]

private theorem nonneg (w z T ρ : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (ht : 0 < T) (hT : T ≤ 4/5) (hρ : 0 ≤ ρ)
    (he : G w T - G z T ≤ ρ*(G w T + G z T))
    (u : ℝ → ℝ) (hint : IntervalIntegrable u volume 0 T)
    (hu : ∀ r ∈ Icc 0 T, 0 ≤ u r) :
    |D w T u - D z T u| ≤ ρ*(|D w T u| + |D z T u|) := by
  have gi (v : ℝ) : IntervalIntegrable (fun r => G v r * u r) volume 0 T :=
    hint.continuousOn_mul (cont v).continuousOn
  have hpt (r : ℝ) (hr : r ∈ Icc 0 T) :
      |G w r * u r - G z r * u r| ≤ ρ*(G w r * u r + G z r * u r) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (hu r hr), ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (pointwise w z T ρ hw hwz hz ht hT hρ he r hr) (hu r hr)
  unfold D
  rw [← intervalIntegral.integral_sub (gi w) (gi z)]
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs ht.le)
  apply le_trans (intervalIntegral.integral_mono_on ht.le ((gi w).sub (gi z)).abs
    (((gi w).add (gi z)).const_mul ρ) hpt)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (gi w) (gi z)]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) hρ

theorem one_sign (w z T ρ : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (ht : 0 < T) (hT : T ≤ 4/5) (hρ : 0 ≤ ρ)
    (he : G w T - G z T ≤ ρ*(G w T + G z T))
    (u : ℝ → ℝ) (hint : IntervalIntegrable u volume 0 T)
    (hu : (∀ r ∈ Icc 0 T, 0 ≤ u r) ∨ (∀ r ∈ Icc 0 T, u r ≤ 0)) :
    |D w T u - D z T u| ≤ ρ*(|D w T u| + |D z T u|) := by
  rcases hu with hp | hn
  · exact nonneg w z T ρ hw hwz hz ht hT hρ he u hint hp
  · have h := nonneg w z T ρ hw hwz hz ht hT hρ he (fun r => -u r)
      hint.neg (fun r hr => neg_nonneg.mpr (hn r hr))
    have hneg (v : ℝ) : D v T (fun r => -u r) = -D v T u := by
      simp only [D, mul_neg, intervalIntegral.integral_neg]
    rw [hneg, hneg, abs_neg, abs_neg, neg_sub_neg, abs_sub_comm] at h
    exact h

-- The minimum of the positive excess, a ramp and a unit cap produces an
-- ordinary continuous command on [0,T], with no impulse or limit argument.
theorem pulse (w z T ρ δ : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (ht : 0 < T) (hT : T ≤ 4/5) (hδ : 0 < δ)
    (he : ρ*(G w T + G z T) < G w T - G z T) :
    ∃ u : ℝ → ℝ, Continuous u ∧ (∀ r, 0 ≤ u r ∧ u r ≤ 1) ∧
      (∀ r ≤ T-δ, u r = 0) ∧
      ρ*(|D w T u| + |D z T u|) < D w T u - D z T u ∧
      0 < Gain.robustGap 0 (D w T u) (D z T u) ρ := by
  let F (r : ℝ) := G w r - G z r - ρ*(G w r + G z r)
  let u (r : ℝ) := min 1 (max 0 (min (F r) (r-(T-δ))))
  have cf : Continuous F :=
    ((cont w).sub (cont z)).sub (continuous_const.mul ((cont w).add (cont z)))
  have cu : Continuous u :=
    continuous_const.min (continuous_const.max (cf.min (continuous_id.sub continuous_const)))
  have hu (r : ℝ) : 0 ≤ u r ∧ u r ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have vanish (r : ℝ) (h : min (F r) (r-(T-δ)) ≤ 0) : u r = 0 := by
    unfold u
    rw [max_eq_left h,min_eq_right zero_le_one]
  have huT : 0 < u T := lt_min zero_lt_one
    (lt_max_of_lt_right (lt_min (sub_pos.mpr he) (by linarith only [hδ])))
  have hp (r : ℝ) : 0 ≤ F r * u r := by
    rcases le_total 0 (F r) with hp|hn
    · exact mul_nonneg hp (hu r).1
    · rw [vanish r ((min_le_left _ _).trans hn),mul_zero]
  have ci (v : ℝ) : Continuous (fun r => G v r * u r) := (cont v).mul cu
  have gi (v : ℝ) : IntervalIntegrable (fun r => G v r * u r) volume 0 T :=
    (ci v).intervalIntegrable _ _
  have dp (v : ℝ) (hv : 0 < v) (hv1 : v ≤ 1) : 0 ≤ D v T u := by
    apply intervalIntegral.integral_nonneg ht.le
    intro r hr
    exact mul_nonneg ((mul_nonneg (by norm_num) hr.1).trans
      (OneSign.impulse_lower v r hv hv1 hr.1 (hr.2.trans hT))) (hu r).1
  have strict : ρ*(|D w T u| + |D z T u|) < D w T u - D z T u := by
    rw [abs_of_nonneg (dp w hw (hwz.le.trans hz)),abs_of_nonneg (dp z (hw.trans hwz) hz)]
    unfold D
    rw [← intervalIntegral.integral_add (gi w) (gi z), ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (gi w) (gi z)]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
      (continuous_const.mul ((ci w).add (ci z))).continuousOn ((ci w).sub (ci z)).continuousOn
    · intro r _
      have h := hp r
      unfold F at h
      linarith only [h]
    · refine ⟨T,right_mem_Icc.mpr ht.le,?_⟩
      linarith only [mul_lt_mul_of_pos_right he huT]
  refine ⟨u,cu,hu,fun r hr => vanish r ((min_le_right _ _).trans (sub_nonpos.mpr hr)),
    strict,?_⟩
  have hs := Gain.score_lower 0 (D w T u) (D z T u) ρ
  linarith only [hs,strict]

def threshold (w z T : ℝ) := (G w T - G z T) / (G w T + G z T)

theorem threshold_iff (w z T ρ : ℝ) (hw : 0 < w) (hwz : w < z) (hz : z ≤ 1)
    (ht : 0 < T) (hT : T ≤ 4/5) (hρ : 0 ≤ ρ) :
    threshold w z T ≤ ρ ↔
    ∀ u : ℝ → ℝ, IntervalIntegrable u volume 0 T →
      ((∀ r ∈ Icc 0 T, 0 ≤ u r) ∨ (∀ r ∈ Icc 0 T, u r ≤ 0)) →
      Gain.robustGap 0 (D w T u) (D z T u) ρ = 0 := by
  unfold threshold
  rw [div_le_iff₀ (add_pos (pos w T hw (hwz.le.trans hz) ht hT)
    (pos z T (hw.trans hwz) hz ht hT))]
  constructor
  · intro he u hint hu
    have h := Gain.no_improvement 0 _ _ _ (one_sign w z T ρ hw hwz hz ht hT hρ he u hint hu)
    rw [abs_zero] at h
    exact le_antisymm h (le_max_left _ _)
  · intro all
    by_contra! he
    obtain ⟨u,cu,hu,_,_,hp⟩ := pulse w z T ρ T hw hwz hz ht hT ht he
    exact hp.ne' (all u (cu.intervalIntegrable _ _) (Or.inl (fun r _ => (hu r).1)))

#print axioms ratio_strict
#print axioms pointwise
#print axioms one_sign
#print axioms pulse
#print axioms threshold_iff
end
end Critical
