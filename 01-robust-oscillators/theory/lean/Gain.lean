import Unequal
import Mathlib.Tactic.FieldSimp
namespace Gain
open Unequal
noncomputable section
theorem single (M D r q : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    (∃ a, |a| ≤ r ∧ |M + a*D| ≤ q) ↔ |M| ≤ q + r*|D| := by
  constructor
  · rintro ⟨a,ha,h⟩
    have z := abs_sub (M+a*D) (a*D)
    rw [add_sub_cancel_right, abs_mul] at z
    linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg D)]
  · intro h
    by_cases e : D = 0
    · exact ⟨0, by simpa, by simpa [e] using h⟩
    obtain ⟨x,hx,hy⟩ := (meet M 0 q (r*|D|) hq (mul_nonneg hr (abs_nonneg _))).2
      (by simpa using h)
    refine ⟨-x / D, ?_, ?_⟩
    · rw [abs_div,div_le_iff₀ (abs_pos.mpr e)]
      simpa only [zero_sub] using hy
    · rw [div_mul_cancel₀ _ e, ← sub_eq_add_neg]; exact hx

theorem both (M D F r q : ℝ) (hr : 0 ≤ r) :
    (∃ a b, |a| ≤ r ∧ |b| ≤ r ∧ |M+a*D-b*F| ≤ q) ↔
     0 ≤ q ∧ |M| ≤ q+r*(|D|+|F|) := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    have hq := (abs_nonneg _).trans h
    have hb' := (single (M+a*D) F r q hr hq).1
      ⟨-b, by rwa [abs_neg], by rw [neg_mul, ← sub_eq_add_neg];exact h⟩
    have t := (single M D r _ hr (add_nonneg hq (mul_nonneg hr (abs_nonneg F)))).1 ⟨a,ha,hb'⟩
    exact ⟨hq,by linarith⟩
  · rintro ⟨hq,h⟩
    obtain ⟨a,ha,k⟩ := (single M D r _ hr (add_nonneg hq (mul_nonneg hr (abs_nonneg F)))).2
      (by linarith)
    obtain ⟨b,hb,l⟩ := (single (M+a*D) F r q hr hq).2 k
    exact ⟨a,-b,ha,by rwa [abs_neg],by rwa [neg_mul, sub_neg_eq_add]⟩

def robustGap (M D F r : ℝ) := max 0 (|M+D-F| - r*(|D|+|F|))

theorem exact (B J C K D F e m n p q r : ℝ)
    (hb : 0 ≤ B) (hj : 0 ≤ J) (hc : 0 ≤ C) (hk : 0 ≤ K) (he : 0 ≤ e) (hr : 0 ≤ r) :
    (∃ a b, |a| ≤ r ∧ |b| ≤ r ∧
       ambiguous B J C K ((1+a)*D) ((1+b)*F) e m n p q) ↔
    robustGap ((B-C)*n-(J-K)*m) D F r + gap4 B J C K p q ≤ (2+B+C+J+K)*e := by
  have ident (a b : ℝ) : (B-C)*n-(J-K)*m+(1+a)*D-(1+b)*F =
    ((B-C)*n-(J-K)*m+D-F)+a*D-b*F := by ring
  simp only [exact_pair4 B J C K _ _ e m n p q hb hj hc hk he, ident, ← le_sub_iff_add_le]
  rw [both _ _ _ _ _ hr]
  unfold robustGap
  rw [max_le_iff]
  constructor <;> rintro ⟨x,y⟩ <;> exact ⟨x,by linarith only [y]⟩

theorem no_improvement (M D F r : ℝ) (h : |D-F| ≤ r*(|D|+|F|)) :
    robustGap M D F r ≤ |M| := by
  unfold robustGap
  apply max_le (abs_nonneg _)
  have k := abs_add_le M (D-F)
  rw [← add_sub_assoc] at k
  linarith

theorem score_lower (M D F r : ℝ) : M + (D-F-r*(|D|+|F|)) ≤ robustGap M D F r := by
  unfold robustGap
  apply le_trans _ (le_max_right _ _)
  linarith [le_abs_self (M+D-F)]

theorem robust_bipolar (d e L H g r : ℝ)
    (h : d-e ≥ 0.35*g*H) (hl : 0.05 ≤ g) (hH : 0 ≤ H)
    (ha : |d|+|e| ≤ 0.5*H) (hr' : r ≤ 0.02)
    : L + 0.0075*H ≤ robustGap L d e r := by
  apply le_trans _ (score_lower _ _ _ _)
  have h2 := mul_le_mul hr' ha (by exact add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  linarith only [h,h2,mul_le_mul_of_nonneg_right hl hH]

#print axioms single
#print axioms both
#print axioms exact
#print axioms no_improvement
#print axioms score_lower
#print axioms robust_bipolar
end
end Gain
