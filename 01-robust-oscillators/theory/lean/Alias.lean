import Gain
import OneSign

/-!
An exact alias at sampling times 0, 0.8, 1.6. The prefix is fixed before
choosing the command. The two possible frequencies can use different
admissible gains, each shared by both particles within that model.
-/
namespace Alias
open Real Set MeasureTheory Unequal Convolution
noncomputable section

def low : ℝ := √0.5
def high : ℝ := √0.55
def coeff (w : ℝ) : ℝ := 2*cos (w*0.8)
def B : ℝ := coeff low
def C : ℝ := coeff high
def q : ℝ := 0.5
def p : ℝ := (B-C)*q/2

theorem frequencies :
    0 < low ∧ low < high ∧ high ≤ 1 ∧ low^2 = 0.5 ∧ high^2 = 0.55 := by
  have h₁ : 0 < low := Real.sqrt_pos.2 (by norm_num)
  have h₂ : 0 < high := Real.sqrt_pos.2 (by norm_num)
  have l : low^2 = 0.5 := Real.sq_sqrt (by norm_num)
  have h : high^2 = 0.55 := Real.sq_sqrt (by norm_num)
  refine ⟨h₁,?_,?_,l,h⟩ <;> nlinarith only [l,h,h₁,h₂]

theorem prefix_data : 0 < p ∧ p ≤ 0.1 ∧ 0 ≤ B ∧ 0 ≤ C := by
  obtain ⟨hl,hlt,hh,l,h⟩ := frequencies
  have hlo := (Obstruction.prefix_bound low hl (by linarith only [l])).1
  have hhi := (Obstruction.prefix_bound high (hl.trans hlt) (by linarith only [h])).1
  have ha : cos (high*0.8) < cos (low*0.8) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith only [hl])
      (by linarith only [hh,Real.two_le_pi]) (by linarith only [hlt])
  unfold p q B C coeff
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hlo,hhi,Real.cos_le_one (low*0.8)]

-- Reverse the ordering at time zero only in the higher-frequency model.
theorem gap : gap4 B 1 C 1 p q ≤ 0 := by
  apply (gap4_le _ _ _ _ _ _ _).2
  refine ⟨true,true,false,true,?_⟩
  have he : pairGap B 1 C 1 p q true true false true = 0 := by
    simp only [pairGap,Unequal.sign,if_true,Bool.false_eq_true,if_false,p]
    ring
  rw [he,abs_zero]

theorem common_report (ρ : ℝ) (u : ℝ → ℝ) (hr : 1/335 ≤ ρ)
    (hint : IntervalIntegrable u volume 0 0.8)
    (hu : (∀ r ∈ Icc 0 0.8, 0 ≤ u r) ∨ (∀ r ∈ Icc 0 0.8, u r ≤ 0)) :
    ∃ a b, |a| ≤ ρ ∧ |b| ≤ ρ ∧
      ambiguous B 1 C 1 ((1+a)*D low 0.8 u) ((1+b)*D high 0.8 u) 0 0 0 p q := by
  obtain ⟨hl,hlt,hh,l,h⟩ := frequencies
  obtain ⟨_,_,hb,hc⟩ := prefix_data
  have hd := OneSign.strong low high 0.8 u hl hlt.le hh (by norm_num) (by norm_num)
    (by linarith only [l,h]) hint hu
  have hg := Gain.no_improvement 0 _ _ ρ
    (hd.trans (mul_le_mul_of_nonneg_right hr (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  apply (Gain.exact _ _ _ _ _ _ _ _ _ _ _ _ hb zero_le_one hc zero_le_one
    le_rfl (by linarith only [hr])).2
  simp only [mul_zero,sub_zero]
  rw [abs_zero] at hg
  exact (add_le_add hg gap).trans (by norm_num)

-- Each assignment in a noiseless report has a physical initial velocity.
def shellTrack (w d x y z : ℝ) : Prop :=
  ∃ v : ℝ, (1/3:ℝ)^2 ≤ x^2+v^2 ∧ x^2+v^2 ≤ (4/3:ℝ)^2 ∧
    osc x v w 0.8 = y ∧ osc x v w 1.6 + d = z

def shellSeen (w d z₁ z₂ : ℝ) : Prop :=
  ∃ i j : Bool,
    shellTrack w d (Unequal.sign i p) (Unequal.sign j q) z₁ ∧
    shellTrack w d (-(Unequal.sign i p)) (-(Unequal.sign j q)) z₂

private theorem shell (x v w : ℝ) (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (hx : |x| ≤ 0.1) (hy : |osc x v w 0.8| = 0.5) :
    (1/3:ℝ)^2 ≤ x^2+v^2 ∧ x^2+v^2 ≤ (4/3:ℝ)^2 := by
  obtain ⟨_,gl,gu,_⟩ := Obstruction.prefix_bound w hw hw'
  have hcx : |cos (w*0.8)*x| ≤ 0.1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      (by simpa using hx)
  have h := abs_abs_sub_abs_le_abs_sub (osc x v w 0.8) (Obstruction.G w 0.8*v)
  rw [hy, show osc x v w 0.8 - Obstruction.G w 0.8*v = cos (w*0.8)*x by
        unfold osc Obstruction.G; ring, abs_mul,
      abs_of_pos (show 0 < Obstruction.G w 0.8 by linarith only [gl])] at h
  obtain ⟨l,u⟩ := abs_le.mp (h.trans hcx)
  have vl := mul_le_mul_of_nonneg_right gl (abs_nonneg v)
  have vu := mul_le_mul_of_nonneg_right gu (abs_nonneg v)
  have lv : 0.5 ≤ |v| := by linarith only [u,vu]
  have uv : |v| ≤ 1 := by linarith only [l,vl]
  have lo := pow_le_pow_left₀ (by norm_num) lv 2
  have hi := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx 2)
    (pow_le_pow_left₀ (abs_nonneg _) uv 2)
  rw [sq_abs] at lo
  rw [sq_abs,sq_abs] at hi
  constructor <;> linarith only [lo,hi,sq_nonneg x]

theorem lift_track (w d x y z : ℝ) (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (hx : |x| ≤ 0.1) (hy : |y| = 0.5) (ht : track (coeff w) 1 d 0 x y z) :
    shellTrack w d x y z := by
  have hs := (Obstruction.prefix_bound w hw hw').2.2.2
  have hb : coefB w 0.8 1.6 = coeff w := by
    unfold coefB coeff
    rw [show w*1.6 = 2*(w*0.8) by ring, Real.sin_two_mul, div_eq_iff hs.ne']
    ring
  have hj : coefJ w 0.8 1.6 = 1 := by
    unfold coefJ
    rw [show (1.6:ℝ)-0.8 = 0.8 by norm_num, div_self hs.ne']
  have hp := physical w 0.8 1.6 0 d 0 x y z hw.ne' hs.ne'
  simp only [hb,hj,mul_zero,sub_zero,add_zero] at hp
  obtain ⟨X,v,hX,hY,hZ⟩ := hp.mp ht
  have eq (a b : ℝ) (h : |a-b| ≤ 0) : a = b :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  have hxx := eq _ _ hX
  subst X
  have he := eq _ _ hY
  obtain ⟨lo,hi⟩ := shell x v w hw hw' hx (by rwa [he])
  exact ⟨v,lo,hi,he,eq _ _ hZ⟩

theorem lift_seen (w d z₁ z₂ : ℝ) (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (ht : seen (coeff w) 1 d 0 0 0 p q z₁ z₂) : shellSeen w d z₁ z₂ := by
  obtain ⟨i,j,t₁,t₂⟩ := ht
  simp only [zero_add,zero_sub] at t₁ t₂
  have abs_sign (s : Bool) (a : ℝ) : |Unequal.sign s a| = |a| := by
    cases s <;> simp [Unequal.sign]
  have hx : |Unequal.sign i p| ≤ 0.1 := by
    rw [abs_sign, abs_of_pos prefix_data.1]; exact prefix_data.2.1
  have hy : |Unequal.sign j q| = 0.5 := by rw [abs_sign]; norm_num [q]
  exact ⟨i,j,lift_track _ _ _ _ _ hw hw' hx hy t₁,
    lift_track _ _ _ _ _ hw hw' (by rwa [abs_neg]) (by rwa [abs_neg]) t₂⟩

theorem physical_alias (ρ : ℝ) (u : ℝ → ℝ) (hr : 1/335 ≤ ρ)
    (hint : IntervalIntegrable u volume 0 0.8)
    (hu : (∀ r ∈ Icc 0 0.8, 0 ≤ u r) ∨ (∀ r ∈ Icc 0 0.8, u r ≤ 0)) :
    ∃ a b z₁ z₂, |a| ≤ ρ ∧ |b| ≤ ρ ∧ z₁ ≤ z₂ ∧
      shellSeen low ((1+a)*D low 0.8 u) z₁ z₂ ∧
      shellSeen high ((1+b)*D high 0.8 u) z₁ z₂ := by
  obtain ⟨hl,hlt,_,l,h⟩ := frequencies
  obtain ⟨a,b,ha,hb,z₁,z₂,hz,ht₁,ht₂⟩ := common_report ρ u hr hint hu
  exact ⟨a,b,z₁,z₂,ha,hb,hz,lift_seen _ _ _ _ hl (by linarith only [l]) ht₁,
    lift_seen _ _ _ _ (hl.trans hlt) (by linarith only [h]) ht₂⟩

#print axioms frequencies
#print axioms prefix_data
#print axioms gap
#print axioms common_report
#print axioms lift_track
#print axioms lift_seen
#print axioms physical_alias
end
end Alias
