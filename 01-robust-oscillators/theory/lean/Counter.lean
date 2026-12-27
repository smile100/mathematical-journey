import Saddle
import Mass

/-! The high-frequency half-mass rule cannot be extended to the
perfectly calibrated case. Every member of this family is strictly worse
than the feasible constant command. -/
namespace Counter
open Set MeasureTheory Obstruction Rate Saddle
noncomputable section
variable {w z T L s : ℝ}

private theorem weighted (H : Window w z T) (s b : ℝ) (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b ≤ T)
    (F : ℝ → ℝ) (hf : Continuous F) :
    (∫ r in (0:ℝ)..T, F r * pulse s b r) =
    (∫ r in b..T, F r * 0.5) - ∫ r in s..b, F r * 0.5 := by
  let k := fun _ : ℝ => (0.5:ℝ)
  let J := fun r => (Ioc b T).indicator k r - (Ioc s b).indicator k r
  have hi := Weighted.window_integrable k b T T continuousOn_const
  have hj := Weighted.window_integrable k s b T continuousOn_const
  have he : (∫ r in (0:ℝ)..T, F r * pulse s b r) = ∫ r in (0:ℝ)..T, F r * J r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le H.ht.le]
    intro r hr
    by_cases h : r ≤ s
    · have h₁ : r ∉ Ioc s b := fun a => (not_lt.mpr h) a.1
      have h₂ : r ∉ Ioc b T := fun a => (not_lt.mpr (h.trans hsb)) a.1
      simp [pulse,J,h,h₁,h₂]
    by_cases d : r ≤ b
    · have h₁ : r ∈ Ioc s b := ⟨lt_of_not_ge h,d⟩
      have h₂ : r ∉ Ioc b T := fun a => (not_lt.mpr d) a.1
      simp [pulse,J,k,h,d,h₁,h₂]
    · have h₁ : r ∉ Ioc s b := fun a => d a.2
      have h₂ : r ∈ Ioc b T := ⟨lt_of_not_ge d,hr.2⟩
      simp [pulse,J,k,h,d,h₁,h₂]
  rw [he]
  unfold J
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hi.continuousOn_mul hf.continuousOn)
    (hj.continuousOn_mul hf.continuousOn),
    Weighted.window_eq _ _ _ _ _ (hs.trans hsb) hb le_rfl,
    Weighted.window_eq _ _ _ _ _ hs hsb hb]

theorem not_balanced (H : Window w z T) (hL : 0 ≤ L) (hs : 0 ≤ s) (hst : s ≤ T) :
    let b := Mass.b z T s T
    |drive w T (fun _ => 1) (pulse s b) - drive z T (fun _ => 1) (pulse s b)| < value w z T 0 L := by
  let b := Mass.b z T s T
  let F := fun r => G w r - G z r
  let J := fun r => F r * 0.5
  have hc : Continuous F := (cont w).sub (cont z)
  have hj : Continuous J := hc.mul continuous_const
  have hp (r : ℝ) (hr : 0 < r) (ht : r ≤ T) : 0 < J r := by
    have sec := (Kernel.secant w z r H.hw H.hwz.le H.hz hr.le (ht.trans H.hT)).1
    have gap := sub_pos.mpr (pow_lt_pow_left₀ H.hwz H.hw.le (by norm_num : (2:ℕ) ≠ 0))
    exact mul_pos (lt_of_lt_of_le (by positivity) sec) (by norm_num)
  have posJ (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ T) : 0 < ∫ r in x..y, J r :=
    intervalIntegral.integral_pos hxy hj.continuousOn
      (fun r hr => (hp r (hx.trans_lt hr.1) (hr.2.trans hy)).le)
      ⟨y,⟨hxy.le,le_rfl⟩,hp y (hx.trans_lt hxy) hy⟩
  have half : legal T (fun _ => 0.5) := ⟨intervalIntegrable_const,fun _ _ => by rw [abs_of_pos (by norm_num : (0:ℝ) < 0.5)]⟩
  have lower : (∫ r in (0:ℝ)..T, J r) ≤ value w z T 0 L := by
    refine le_csSup (bounded H le_rfl hL) ⟨_,half,?_⟩
    intro f g hf hg
    rw [← field_integral _ _ H.ht hL hf hg _ half.1]
    apply le_trans _ (le_abs_self _)
    apply le_of_eq
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le H.ht.le]
    intro r hr
    have i := sub_eq_zero.mp (abs_nonpos_iff.mp (hf.band r hr))
    have j := sub_eq_zero.mp (abs_nonpos_iff.mp (hg.band r hr))
    simp only [J,F,field,i,j,mul_one]
  have one : Law T 0 L (fun _ => 1) :=
    ⟨fun _ _ => by simp,fun _ _ _ _ => by
      simp only [sub_self,abs_zero]; exact mul_nonneg hL (abs_nonneg _)⟩
  obtain ⟨hsb,hbt,hi,_⟩ := Mass.b_spec H hs hst le_rfl
  apply lt_of_lt_of_le _ lower
  rw [← field_integral _ _ H.ht hL one one _ (legal_pulse s b T).1]
  simp only [field,mul_one]
  rw [weighted H s b hs hsb hbt F hc]
  change |(∫ r in b..T, J r) - ∫ r in s..b, J r| < ∫ r in (0:ℝ)..T, J r
  rcases hst.eq_or_lt with e|e
  · have be : b = T := le_antisymm hbt (e.ge.trans hsb)
    rw [be,e,intervalIntegral.integral_same,sub_zero,abs_zero]
    exact posJ 0 T le_rfl H.ht le_rfl
  obtain ⟨a,d⟩ := hi e
  have h1 := posJ s b hs a hbt
  have h2 := posJ b T (hs.trans hsb) d le_rfl
  have hn : 0 ≤ ∫ r in (0:ℝ)..s, J r := intervalIntegral.integral_nonneg hs
    (fun r hr => mul_nonneg (sub_nonneg.mpr (limits H r ⟨hr.1,hr.2.trans hst⟩).2.1) (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hj.intervalIntegrable 0 s) (hj.intervalIntegrable s T),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hj.intervalIntegrable s b) (hj.intervalIntegrable b T)]
  exact abs_lt.mpr ⟨by linarith only [h2,hn],by linarith only [h1,hn]⟩

#print axioms not_balanced
end
end Counter
