import Critical

/-!
Two consecutive rectangular windows weighted by the reciprocal of a
positive reference response. Translation by δ pairs the two windows.
-/
namespace Weighted
open Set MeasureTheory Real
noncomputable section

def weight (Y : ℝ → ℝ) (a r : ℝ) := (a/2) / Y r

def command (Y : ℝ → ℝ) (T δ a r : ℝ) :=
  (Ioc (T-δ) T).indicator (weight Y a) r -
    (Ioc (T-2*δ) (T-δ)).indicator (weight Y a) r

theorem peak (Y : ℝ → ℝ) (T δ a : ℝ) (hd : 0<δ) (ha : 0<a)
    (hpos : ∀ r ∈ Icc (T-2*δ) T, a ≤ Y r) (x : ℝ) :
    |command Y T δ a x| ≤ 0.5 := by
  have maxval (h : x ∈ Icc (T-2*δ) T) : |weight Y a x| ≤ 0.5 := by
    have hh := hpos x h
    have hy := ha.trans_le hh
    unfold weight
    rw [abs_of_pos (div_pos (half_pos ha) hy), div_le_iff₀ hy]
    linarith only [hh]
  unfold command
  by_cases hx : x ∈ Ioc (T-δ) T
  · by_cases hy : x ∈ Ioc (T-2*δ) (T-δ)
    · norm_num [hx,hy]
    simpa [hx,hy] using maxval ⟨by linarith only [hx.1,hd],hx.2⟩
  by_cases hy : x ∈ Ioc (T-2*δ) (T-δ)
  · simpa [hx,hy] using maxval ⟨hy.1.le,by linarith only [hy.2,hd]⟩
  norm_num [hx,hy]

theorem window_integrable (w : ℝ → ℝ) (x y T : ℝ) (hc : ContinuousOn w (Icc x y)) :
    IntervalIntegrable ((Ioc x y).indicator w) volume 0 T := by
  have h : IntegrableOn w (Ioc x y) volume :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact intervalIntegrable_iff.mpr
    ((h.integrable_indicator measurableSet_Ioc).integrableOn)

theorem window_eq (f w : ℝ → ℝ) (x y T : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (ht : y ≤ T) :
    (∫ r in (0:ℝ)..T, f r * (Ioc x y).indicator w r) = ∫ r in x..y, f r * w r := by
  have eq : (fun r => f r * (Ioc x y).indicator w r) = (Ioc x y).indicator (fun r => f r*w r) := by
    funext r
    exact (indicator_mul_right (Ioc x y) f w).symm
  have sub : Ioc x y ⊆ Ioc 0 T := Ioc_subset_Ioc hx ht
  rw [eq,intervalIntegral.integral_of_le (hx.trans (hxy.trans ht)),
      intervalIntegral.integral_of_le hxy,MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr sub]

theorem translated (f Y : ℝ → ℝ) (T δ a k : ℝ) (hd : 0<δ) (ha : 0<a)
    (hw : ContinuousOn (weight Y a) (Icc (T-2*δ) T))
    (hf : ContinuousOn f (Icc (T-2*δ) T))
    (hgap : ∀ x ∈ Icc (T-2*δ) T, ∀ y ∈ Icc (T-2*δ) T, x ≤ y →
      k*(y-x) ≤ f y / Y y - f x / Y x) :
    a*k*δ^2/2 ≤ (∫ r in T-δ..T, f r * weight Y a r) -
      ∫ r in T-2*δ..T-δ, f r * weight Y a r := by
  let P := fun r => f r * weight Y a r
  have hP : ContinuousOn P (Icc (T-2*δ) T) := hf.mul hw
  have h1 : T-2*δ ≤ T-δ := by linarith only [hd]
  have h2 : T-δ ≤ T := sub_le_self T hd.le
  have hi : IntervalIntegrable P volume (T-δ) T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h2]
    exact hP.mono (Icc_subset_Icc h1 le_rfl)
  have hj : IntervalIntegrable P volume (T-2*δ) (T-δ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h1]
    exact hP.mono (Icc_subset_Icc le_rfl h2)
  have hshift : IntervalIntegrable (fun x => P (x+δ)) volume (T-2*δ) (T-δ) := by
    simpa only [show T-δ-δ = T-2*δ by ring] using hi.comp_add_right δ
  have comp (x : ℝ) (hx : x ∈ Icc (T-2*δ) (T-δ)) :
      a*k*δ/2 ≤ P (x + δ) - P x := by
    have hx' : x ∈ Icc (T-2*δ) T := ⟨hx.1,hx.2.trans h2⟩
    have hxy := le_add_of_nonneg_right (a := x) hd.le
    have hy : x+δ ∈ Icc (T-2*δ) T := ⟨hx.1.trans hxy,by linarith only [hx.2]⟩
    have h := mul_le_mul_of_nonneg_left (hgap x hx' (x+δ) hy hxy) (half_pos ha).le
    calc
      a*k*δ/2 = a/2*(k*(x+δ-x)) := by ring
      _ ≤ _ := h
      _ = P (x+δ) - P x := by unfold P weight; ring
  have mono := intervalIntegral.integral_mono_on h1
    (intervalIntegrable_const (c := a*k*δ/2)) (hshift.sub hj) comp
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_sub hshift hj,
    intervalIntegral.integral_comp_add_right P δ,show T-2*δ+δ = T-δ by ring,
    show T-δ+δ = T by ring,show (T-δ-(T-2*δ))*(a*k*δ/2) = a*k*δ^2/2 by ring] at mono
  exact mono

theorem separate {ι : Type*} (F : ι → ℝ → ℝ) (Y : ℝ → ℝ) (T δ a k : ℝ)
    (hd : 0<δ) (ht : 2*δ ≤ T) (ha : 0<a) (_hk : 0<k) (hY : Continuous Y)
    (hpos : ∀ r ∈ Icc (T-2*δ) T, a ≤ Y r)
    (hc : ∀ i, ContinuousOn (F i) (Icc 0 T))
    (hgap : ∀ i, ∀ x ∈ Icc (T-2*δ) T, ∀ y ∈ Icc (T-2*δ) T, x ≤ y →
      k*(y-x) ≤ F i y / Y y - F i x / Y x) :
    ∃ u : ℝ → ℝ, IntervalIntegrable u volume 0 T ∧
      (∀ x ∈ Icc 0 T, |u x| ≤ 0.5) ∧ ∀ i, a*k*δ^2/2 ≤ ∫ r in (0:ℝ)..T, F i r * u r := by
  have hw : ContinuousOn (weight Y a) (Icc (T-2*δ) T) :=
    (continuousOn_const (c := a/2)).div hY.continuousOn
      (fun x hx => (ha.trans_le (hpos x hx)).ne')
  have h0 : 0 ≤ T-2*δ := sub_nonneg.mpr ht
  have h1 : T-2*δ ≤ T-δ := by linarith only [hd]
  have h2 : T-δ ≤ T := sub_le_self T hd.le
  have hi := window_integrable (weight Y a) (T-δ) T T (hw.mono (Icc_subset_Icc h1 le_rfl))
  have hj := window_integrable (weight Y a) (T-2*δ) (T-δ) T (hw.mono (Icc_subset_Icc le_rfl h2))
  refine ⟨command Y T δ a,hi.sub hj,fun x _ => peak Y T δ a hd ha hpos x,?_⟩
  intro i
  have hu : ContinuousOn (F i) (uIcc 0 T) := by
    rw [uIcc_of_le (h0.trans (h1.trans h2))]
    exact hc i
  unfold command
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hi.continuousOn_mul hu) (hj.continuousOn_mul hu),
    window_eq _ _ _ _ _ (h0.trans h1) h2 le_rfl,window_eq _ _ _ _ _ h0 h1 h2]
  exact translated (F i) Y T δ a k hd ha hw ((hc i).mono (Icc_subset_Icc h0 le_rfl)) (hgap i)

#print axioms peak
#print axioms window_integrable
#print axioms window_eq
#print axioms translated
#print axioms separate
end
end Weighted
