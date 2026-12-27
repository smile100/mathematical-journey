import Critical

/-!
An upper, rate-limited approximation to a convex nondecreasing function.
The terminal affine segment can affect only the last 2ε/m units of time.
-/
namespace Clip
open Set
noncomputable section

theorem transition (d : ℝ → ℝ) (T L ε m : ℝ)
    (hL : 0 ≤ L) (he : 0 < ε) (hm : 0 < m) (ht : 2*ε/m < T)
    (hn : ∀ r ∈ Icc 0 T, 0 ≤ d r)
    (hd : MonotoneOn d (Icc 0 T))
    (hsec : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x ≤ y →
      d y - d x ≤ (L+ε-m*(T-(x+y)/2))*(y-x))
    (hc : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x ≤ y →
      (d y-d x)*(T-y) ≤ (d T-d y)*(y-x)) :
    ∃ p : ℝ → ℝ,
      (∀ r ∈ Icc 0 T, d r ≤ p r ∧ p r ≤ d T ∧ p r - d r ≤ ε*(2*ε/m)) ∧
      (∀ r ∈ Icc 0 (T-2*ε/m), p r = d r) ∧
      ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |p x-p y| ≤ L*|x-y| := by
  let w := 2*ε/m
  have hw : 0 < w := div_pos (mul_pos (by norm_num) he) hm
  have hT : T ∈ Icc 0 T := ⟨(hw.trans ht).le,le_rfl⟩
  let line (r : ℝ) := d T - L*(T-r)
  let p (r : ℝ) := max (max 0 (d r)) (line r)
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) : p r = max (d r) (line r) := by
    simp only [p, max_eq_right (hn r hr)]
  have outside (r : ℝ) (hr : r ∈ Icc 0 (T-w)) : p r = d r := by
    have hr' : r ∈ Icc 0 T := ⟨hr.1,by linarith only [hr.2,hw]⟩
    have hw' : 2*ε ≤ (T-r)*m := (div_le_iff₀ hm).mp
      (show w ≤ T-r by linarith only [hr.2])
    have hk : L+ε-m*(T-(r+T)/2) ≤ L := by linarith only [hw']
    have hu := (hsec r hr' T hT hr'.2).trans
      (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hr'.2))
    rw [hp r hr',max_eq_left]
    unfold line
    linarith only [hu]
  have ordered (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T)
      (hxy : x ≤ y) : |p x-p y| ≤ L*|x-y| := by
    have h0 : line y - line x = L*(y-x) := by unfold line; ring
    have h1 : line x ≤ line y := sub_nonneg.mp
      (h0.symm ▸ mul_nonneg hL (sub_nonneg.mpr hxy) : 0 ≤ line y - line x)
    rw [hp x hx, hp y hy, abs_sub_comm, abs_of_nonneg
      (sub_nonneg.mpr (max_le_max (hd hx hy hxy) h1)),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    have ha : line y - max (d x) (line x) ≤ L*(y-x) := by
      linarith only [h0,le_max_right (d x) (line x)]
    rcases le_total (d y) (line y) with h|h
    · rwa [max_eq_right h]
    rw [max_eq_left h]
    rcases hy.2.eq_or_lt with hyt|hyt
    · subst y
      simpa only [line,sub_self,mul_zero,sub_zero] using ha
    have hb : d T - d y ≤ L*(T-y) := by unfold line at h; linarith only [h]
    have hconv := (hc x hx y hy hxy).trans
      (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hxy))
    have hd' : d y - d x ≤ L*(y-x) := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hyt)
      linarith only [hconv]
    exact (sub_le_sub_left (le_max_left (d x) (line x)) (d y)).trans hd'
  refine ⟨p,?_,outside,?_⟩
  · intro r hr
    have hline : line r ≤ d T := sub_le_self _ (mul_nonneg hL (sub_nonneg.mpr hr.2))
    refine ⟨?_,?_,?_⟩
    · rw [hp r hr]; exact le_max_left _ _
    · rw [hp r hr]; exact max_le (hd hr hT hr.2) hline
    rcases le_total r (T-w) with hlo|hhi
    · rw [outside r ⟨hr.1,hlo⟩,sub_self]
      exact (mul_pos he hw).le
    have hk : L+ε-m*(T-(r+T)/2) ≤ L+ε :=
      sub_le_self _ (mul_nonneg hm.le (by linarith only [hr.2]))
    have hu := (hsec r hr T hT hr.2).trans
      (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hr.2))
    have hw' := mul_le_mul_of_nonneg_left (show T-r ≤ w by linarith only [hhi]) he.le
    rw [hp r hr,sub_le_iff_le_add]
    apply max_le
    · exact le_add_of_nonneg_left (mul_pos he hw).le
    unfold line
    change d T-L*(T-r) ≤ ε*w+d r
    linarith only [hu,hw']
  · intro x hx y hy
    rcases le_total x y with h|h
    · exact ordered x hx y hy h
    rw [abs_sub_comm, abs_sub_comm x y]
    exact ordered y hy x hx h

#print axioms transition
end
end Clip

