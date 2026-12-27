import Threshold

/-!
Saddle certificate for a pulse supported on the first part of the physical
time window. All times in this file count backwards from the measurement.
The two gain ramps may terminate at different times c and e.
-/
namespace Saddle
open Set MeasureTheory Rate Obstruction Convolution
noncomputable section
variable {w z T ρ L s b c e : ℝ} {f g : ℝ → ℝ}

def pulse (s b : ℝ) (r : ℝ) : ℝ := if r ≤ s then 0 else if r ≤ b then -0.5 else 0.5

theorem legal_pulse (s b T : ℝ) : legal T (pulse s b) := by
  have hp (x : ℝ) : |pulse s b x| ≤ 0.5 := by unfold pulse; split_ifs <;> norm_num <;> rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  refine ⟨?_,fun x _ => hp x⟩
  have hm : Measurable (pulse s b) := by
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const)
  apply (intervalIntegrable_const (c := (0.5:ℝ))).mono_fun' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by change ‖pulse s b x‖ ≤ 0.5; rw [Real.norm_eq_abs]; exact hp x)

/-- A weighted comparison principle. The deviation g-f lies below its
value at b on the negative segment, above on the balancing positive segment,
and is nonnegative on the rest. Thus its contribution is nonnegative. -/
theorem compare (ht : 0 < T) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hbc : b ≤ c) (hc : c ≤ T)
    (hx : (∫ r in s..b, G w r) = ∫ r in b..c, G w r)
    (hn : ∀ r ∈ Icc 0 T, 0 ≤ G w r)
    (hf : Law T ρ L f) (hg : Law T ρ L g)
    (ha : ∀ r ∈ Icc s b, g r-f r ≤ g b-f b)
    (hb : ∀ r ∈ Icc b c, g b-f b ≤ g r-f r)
    (hd : ∀ r ∈ Ioc c T, 0 ≤ g r-f r) :
    drive w T f (pulse s b) ≤ drive w T g (pulse s b) := by
  let k := fun _ : ℝ => (g b-f b)*0.5
  let J := fun r => (Ioc b c).indicator k r - (Ioc s b).indicator k r
  have hi := Weighted.window_integrable k b c T continuousOn_const
  have hj := Weighted.window_integrable k s b T continuousOn_const
  have hzero : (∫ r in (0:ℝ)..T, G w r * J r) = 0 := by
    unfold J
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (hi.continuousOn_mul (cont w).continuousOn)
        (hj.continuousOn_mul (cont w).continuousOn),
      Weighted.window_eq _ _ _ _ _ (hs.trans hsb) hbc hc,
      Weighted.window_eq _ _ _ _ _ hs hsb (hbc.trans hc)]
    unfold k
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,hx,sub_self]
  have hpt (r : ℝ) (hr : r ∈ Icc 0 T) : J r ≤ (g r - f r) * pulse s b r := by
    by_cases hrs : r ≤ s
    · have h₁ : r ∉ Ioc s b := fun h => (not_lt.mpr hrs) h.1
      have h₂ : r ∉ Ioc b c := fun h => (not_lt.mpr (hrs.trans hsb)) h.1
      simp [J,pulse,h₁,h₂,hrs]
    have hsr := lt_of_not_ge hrs
    by_cases hrb : r ≤ b
    · have h₁ : r ∈ Ioc s b := ⟨hsr,hrb⟩
      have h₂ : r ∉ Ioc b c := fun h => (not_lt.mpr hrb) h.1
      simp only [J,k,indicator_of_not_mem h₂,indicator_of_mem h₁,pulse,if_neg hrs,if_pos hrb]
      linarith only [ha r ⟨hsr.le,hrb⟩]
    have hbr := lt_of_not_ge hrb
    have h₁ : r ∉ Ioc s b := fun h => hrb h.2
    by_cases hrc : r ≤ c
    · have h₂ : r ∈ Ioc b c := ⟨hbr,hrc⟩
      simp only [J,k,indicator_of_not_mem h₁,indicator_of_mem h₂,pulse,if_neg hrs,if_neg hrb]
      linarith only [hb r ⟨hbr.le,hrc⟩]
    have h₂ : r ∉ Ioc b c := fun h => hrc h.2
    simp only [J,k,indicator_of_not_mem h₁,indicator_of_not_mem h₂,pulse,if_neg hrs,if_neg hrb]
    linarith only [hd r ⟨lt_of_not_ge hrc,hr.2⟩]
  have hg' : ContinuousOn (field w w g f) (uIcc 0 T) := by
    rw [uIcc_of_le ht.le]
    exact ((cont w).continuousOn.mul (hg.continuous hL)).sub
      ((cont w).continuousOn.mul (hf.continuous hL))
  have hpu := (legal_pulse s b T).1
  apply sub_nonneg.mp
  rw [← field_integral w w ht hL hg hf _ hpu]
  apply hzero.ge.trans
  apply intervalIntegral.integral_mono_on ht.le
    ((hi.sub hj).continuousOn_mul (cont w).continuousOn) (hpu.continuousOn_mul hg')
  intro r hr
  simp only [field,← mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hpt r hr) (hn r hr)


/-- The pulse maximizes the absolute response to the given pair of gains. -/
theorem support (ht : 0 < T) (hL : 0 ≤ L)
    (hf : Law T ρ L f) (hg : Law T ρ L g)
    (hzr : ∀ r ∈ Icc 0 s, field w z f g r = 0)
    (hn : ∀ r ∈ Icc s b, field w z f g r ≤ 0)
    (hp : ∀ r ∈ Icc b T, 0 ≤ field w z f g r)
    (u : ℝ → ℝ) (hu : legal T u) :
    |drive w T f u - drive z T g u| ≤ drive w T f (pulse s b) - drive z T g (pulse s b) := by
  have hcont : ContinuousOn (field w z f g) (uIcc 0 T) := by
    rw [uIcc_of_le ht.le]
    exact ((cont w).continuousOn.mul (hf.continuous hL)).sub
      ((cont z).continuousOn.mul (hg.continuous hL))
  have hpu := (legal_pulse s b T).1
  rw [← field_integral _ _ ht hL hf hg _ hu.1,← field_integral _ _ ht hL hf hg _ hpu]
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs ht.le)
  apply intervalIntegral.integral_mono_on ht.le
    (hu.1.continuousOn_mul hcont).abs (hpu.continuousOn_mul hcont)
  intro r hr
  rw [abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (hu.2 r hr) (abs_nonneg _))
  by_cases hrs : r ≤ s
  · rw [hzr r ⟨hr.1,hrs⟩]; simp
  by_cases hrb : r ≤ b
  · rw [abs_of_nonpos (hn r ⟨(lt_of_not_ge hrs).le,hrb⟩),pulse,if_neg hrs,if_pos hrb]
    exact le_of_eq (by ring)
  rw [abs_of_nonneg (hp r ⟨(lt_of_not_ge hrb).le,hr.2⟩),pulse,if_neg hrs,if_neg hrb]


/-- Two mass balances and the signed contact pattern suffice to certify
a saddle against *all* legal gains and *all* interval-integrable controls. -/
theorem optimal (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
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
    legal T (pulse s b) ∧ value w z T ρ L = drive w T f (pulse s b) - drive z T g (pulse s b) ∧
      ∀ i j, Law T ρ L i → Law T ρ L j →
        value w z T ρ L ≤ drive w T i (pulse s b) - drive z T j (pulse s b) := by
  have hb : b ∈ Icc 0 T := ⟨hs.trans hsb,hbc.trans hc⟩
  have lower (i j : ℝ → ℝ) (hi : Law T ρ L i) (hj : Law T ρ L j) :
      drive w T f (pulse s b) - drive z T g (pulse s b) ≤
        drive w T i (pulse s b) - drive z T j (pulse s b) := by
    apply sub_le_sub
    · refine compare H.ht hL hs hsb hbc hc hx (fun r hr =>
        (limits H r hr).1.trans (limits H r hr).2.1) hf hi ?_ ?_ ?_
      · intro r hr
        have v := (abs_le.mp (hi.rate r ⟨hs.trans hr.1,hr.2.trans hb.2⟩ b hb)).2
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2),mul_neg] at v
        linarith only [v,hfr r ⟨hr.1,hr.2.trans hbc⟩]
      · intro r hr
        have v := (abs_le.mp (hi.rate r ⟨hb.1.trans hr.1,hr.2.trans hc⟩ b hb)).1
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1)] at v
        linarith only [v,hfr r ⟨hsb.trans hr.1,hr.2⟩]
      · intro r hr
        linarith only [hfc r ⟨hr.1.le,hr.2⟩,
          (abs_le.mp (hi.band r ⟨hb.1.trans (hbc.trans hr.1.le),hr.2⟩)).1]
    · refine compare H.ht hL hs hsb hbe he hy (fun r hr => (limits H r hr).1) hj hg ?_ ?_ ?_
      · intro r hr
        have v := (abs_le.mp (hj.rate r ⟨hs.trans hr.1,hr.2.trans hb.2⟩ b hb)).1
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2),mul_neg] at v
        linarith only [v,hgr r ⟨hr.1,hr.2.trans hbe⟩]
      · intro r hr
        have v := (abs_le.mp (hj.rate r ⟨hb.1.trans hr.1,hr.2.trans he⟩ b hb)).2
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1)] at v
        linarith only [v,hgr r ⟨hsb.trans hr.1,hr.2⟩]
      · intro r hr
        linarith only [hge (hr.1.trans_le hr.2) r ⟨hr.1.le,hr.2⟩,
          (abs_le.mp (hj.band r ⟨hb.1.trans (hbe.trans hr.1.le),hr.2⟩)).2]
  have upper : value w z T ρ L ≤ drive w T f (pulse s b) - drive z T g (pulse s b) := by
    apply csSup_le ⟨_, zero_level w z T ρ L⟩
    rintro m ⟨v,hv,h⟩
    exact (h _ _ hf hg).trans (support H.ht hL hf hg hzr hn hp v hv)
  refine ⟨legal_pulse s b T,le_antisymm upper ?_,fun i j hi hj => upper.trans (lower i j hi hj)⟩
  exact le_csSup (bounded H hρ hL)
    ⟨pulse s b,legal_pulse s b T,fun i j hi hj => (lower i j hi hj).trans (le_abs_self _)⟩

#print axioms legal_pulse
#print axioms compare
#print axioms support
#print axioms optimal
end
end Saddle

