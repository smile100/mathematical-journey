import Threshold

/-!
Pointwise minimizers for a saturated pulse.  They follow the true
ratio below the activation boundary and a common secant through the
switch, then hit their amplitude constraints (possibly at different
times).  The signs are certified on the entire continuous interval.
-/
namespace Witness
open Rate Critical Obstruction Set
noncomputable section

variable {w z T ρ L s b c e C : ℝ}

private def profile (w z s b C L r : ℝ) : ℝ :=
  if r < s then C * threshold w z r else C * threshold w z b + L*(r-b)

private theorem before (H : Window w z T) (hs : 0 ≤ s) (hsb : s < b)
    (hb : b ≤ T) (hC : 0 < C)
    (hi : 0 < s → L*(b-s) = C*(threshold w z b-threshold w z s))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ s) :
    C*threshold w z y-C*threshold w z x ≤ L*(y-x) := by
  rcases hxy.eq_or_lt with rfl|h
  · simp
  obtain ⟨a,ha,ea⟩ := secant H hx h (hy.trans (hsb.le.trans hb))
  obtain ⟨t,ht,et⟩ := secant H hs hsb hb
  have m := slope_mono w z T H.hw H.hwz H.hz H.ht H.hT
    ⟨hx.trans_lt ha.1,ha.2.le.trans (hy.trans (hsb.le.trans hb))⟩
    ⟨hs.trans_lt ht.1,ht.2.le.trans hb⟩ ((ha.2.le.trans hy).trans ht.1.le)
  have hlt := hi ((hx.trans_lt h).trans_le hy)
  rw [et,←mul_assoc] at hlt
  have hm := mul_right_cancel₀ (sub_pos.mpr hsb).ne' hlt
  rw [←mul_sub,ea,←mul_assoc,hm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m hC.le) (sub_nonneg.mpr h.le)

private theorem compare_left (H : Window w z T) (hs : 0 ≤ s) (hsb : s < b)
    (hb : b ≤ T) (hC : 0 < C)
    (hh : L*(b-s) ≤ C*(threshold w z b-threshold w z s))
    (r : ℝ) (hr : r ∈ Icc s b) :
    C * threshold w z r ≤ C * threshold w z b + L*(r-b) := by
  have W : Window w z b := ⟨H.hw,H.hwz,H.hz,hs.trans_lt hsb,hb.trans H.hT⟩
  have h₁ := mul_le_mul_of_nonneg_left (convex_secant W hs hr.1 hr.2) hC.le
  have h₂ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hr.2)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hsb)
  linarith only [h₁,h₂]

private theorem compare_right (H : Window w z T) (hs : 0 ≤ s) (hsb : s < b)
    (hC : 0 < C)
    (hh : L*(b-s) ≤ C*(threshold w z b-threshold w z s))
    (r : ℝ) (hr : r ∈ Icc b T) :
    C * threshold w z b + L*(r-b) ≤ C * threshold w z r := by
  have W : Window w z r := ⟨H.hw,H.hwz,H.hz,
    (hs.trans_lt hsb).trans_le hr.1,hr.2.trans H.hT⟩
  have h₁ := mul_le_mul_of_nonneg_left (convex_secant W hs hsb.le hr.1) hC.le
  have h₂ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hr.1)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hsb)
  linarith only [h₁,h₂]

private theorem control (H : Window w z T) (hL : 0 ≤ L) (hs : 0 ≤ s) (hsb : s < b)
    (hb : b ≤ T) (hC : 0 < C)
    (hh : L*(b-s) ≤ C*(threshold w z b-threshold w z s))
    (hi : 0 < s → L*(b-s) = C*(threshold w z b-threshold w z s)) :
    let P := profile w z s b C L
    (∀ x ∈ Icc 0 T, 0 ≤ P x) ∧
    (∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x ≤ y → P x ≤ P y ∧ P y - P x ≤ L*(y-x)) := by
  let P := profile w z s b C L
  have hbound (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T) (hxy : x ≤ y) :
      P x ≤ P y ∧ P y - P x ≤ L*(y-x) := by
    unfold P profile
    by_cases hx' : x < s
    · rw [if_pos hx']
      by_cases hy' : y < s
      · rw [if_pos hy']
        exact ⟨mul_le_mul_of_nonneg_left (delta_mono H hx hy hxy) hC.le,
          before H hs hsb hb hC hi hx.1 hxy hy'.le⟩
      rw [if_neg hy']
      have eq := hi (hx.1.trans_lt hx')
      have h₁ := mul_le_mul_of_nonneg_left
        (delta_mono H hx ⟨hs,hsb.le.trans hb⟩ hx'.le) hC.le
      have h₂ := before H hs hsb hb hC hi hx.1 hx'.le le_rfl
      have h₃ := mul_nonneg hL (sub_nonneg.mpr (le_of_not_gt hy'))
      constructor <;> linarith only [eq,h₁,h₂,h₃]
    · rw [if_neg hx',if_neg (not_lt.mpr ((le_of_not_gt hx').trans hxy))]
      constructor <;> linarith only [mul_nonneg hL (sub_nonneg.mpr hxy)]
  have hzero : 0 ≤ P 0 := by
    unfold P profile
    have h₀ := mul_nonneg hC.le (delta_range H (r:=0) ⟨le_rfl,H.ht.le⟩).1
    split
    · exact h₀
    · next h =>
        exact h₀.trans (compare_left H hs hsb hb hC hh 0 ⟨le_of_not_gt h,hs.trans hsb.le⟩)
  exact ⟨fun x hx => hzero.trans (hbound 0 ⟨le_rfl,H.ht.le⟩ x hx hx.1).1,hbound⟩


private theorem clamp {P : ℝ → ℝ} (hL : 0 ≤ L)
    (hm : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x ≤ y → P x ≤ P y ∧ P y - P x ≤ L*(y-x))
    {a : ℝ} (ha : 0 ≤ a)
    (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T) :
    |P (min x a) - P (min y a)| ≤ L * |x-y| := by
  have hh (r : ℝ) (hr : r ∈ Icc 0 T) : min r a ∈ Icc 0 T :=
    ⟨le_min hr.1 ha,(min_le_left r a).trans hr.2⟩
  have aux (r : ℝ) (hr : r ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (hrt : r ≤ t) :
      |P (min t a) - P (min r a)| ≤ L * |t-r| := by
    obtain ⟨lo,hi⟩ := hm _ (hh r hr) _ (hh t ht) (min_le_min_right a hrt)
    rw [abs_of_nonneg (sub_nonneg.mpr lo),abs_of_nonneg (sub_nonneg.mpr hrt)]
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ hL)
    rcases le_total r a with h|h
    · rw [min_eq_left h]
      exact sub_le_sub (min_le_left t a) le_rfl
    · rw [min_eq_right h,min_eq_right (h.trans hrt)]
      linarith
  rcases le_total y x with h|h
  · exact aux y hy x hx h
  rw [abs_sub_comm,abs_sub_comm x]
  exact aux x hx y hy h

/-- Truncate the common profile at two distinct saturation times. -/
private theorem combine (H : Window w z T) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (he : e ≤ T)
    (P : ℝ → ℝ) (hn : ∀ x ∈ Icc 0 T, 0 ≤ P x)
    (hm : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x ≤ y → P x ≤ P y ∧ P y - P x ≤ L*(y-x))
    (ha : C - P c = 1-ρ)
    (hk : C + P e ≤ 1+ρ) (hj : e < T → C + P e = 1+ρ)
    (hl : ∀ r ∈ Icc s e, P r = P b + L*(r-b))
    (hz : ∀ r ∈ Ioc 0 s, P r = C * threshold w z r)
    (hd : ∀ r ∈ Icc s b, C * threshold w z r ≤ P r)
    (hu : ∀ r ∈ Icc b T, P r ≤ C * threshold w z r) :
    ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧
      (∀ r ∈ Icc s c, f r = f b - L*(r-b)) ∧
      (∀ r ∈ Icc s e, g r = g b + L*(r-b)) ∧
      (∀ r ∈ Icc c T, f r = 1-ρ) ∧
      (e < T → ∀ r ∈ Icc e T, g r = 1+ρ) ∧
      (∀ r ∈ Icc 0 s, field w z f g r = 0) ∧
      (∀ r ∈ Icc s b, field w z f g r ≤ 0) ∧
      (∀ r ∈ Icc b T, 0 ≤ field w z f g r) := by
  let f (r : ℝ) := C - P (min r c)
  let g (r : ℝ) := C + P (min r e)
  have hc0 := (hs.trans hsb).trans hbc
  have he0 := hc0.trans hce
  have hcT := hce.trans he
  have hbound (r : ℝ) (hr : r ∈ Icc 0 T) {a : ℝ} (ha₀ : 0 ≤ a) (haT : a ≤ T) :
      0 ≤ P (min r a) ∧ P (min r a) ≤ P a := by
    have h₁ : min r a ∈ Icc 0 T := ⟨le_min hr.1 ha₀,(min_le_right _ _).trans haT⟩
    exact ⟨hn _ h₁,(hm _ h₁ _ ⟨ha₀,haT⟩ (min_le_right _ _)).1⟩
  have hp := hn _ (show c ∈ Icc 0 T from ⟨hc0,hcT⟩)
  have hq := hn _ (show e ∈ Icc 0 T from ⟨he0,he⟩)
  have hf : Law T ρ L f := by
    constructor
    · intro r hr
      obtain ⟨p,q⟩ := hbound r hr hc0 hcT
      unfold f
      rw [abs_le]; constructor <;> linarith only [p,q,hq,ha,hk]
    · intro x hx y hy
      unfold f
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact clamp hL hm hc0 x hx y hy
  have hg : Law T ρ L g := by
    constructor
    · intro r hr
      obtain ⟨p,q⟩ := hbound r hr he0 he
      unfold g
      rw [abs_le]; constructor <;> linarith only [p,q,hp,ha,hk]
    · intro x hx y hy
      unfold g
      rw [add_sub_add_left_eq_sub]
      exact clamp hL hm he0 x hx y hy
  have id (r : ℝ) (hr : r ∈ Icc 0 T) :
      G w r*(C-P r) - G z r*(C+P r) =
        (C * threshold w z r - P r) * (G w r + G z r) := by
    linarith only [congrArg (fun a => C*a) (delta_id H hr)]
  have before_c (r : ℝ) (hr : r ∈ Icc 0 c) :
      field w z f g r = (C * threshold w z r - P r) * (G w r + G z r) := by
    unfold field f g
    rw [min_eq_left hr.2,min_eq_left (hr.2.trans hce)]
    exact id r ⟨hr.1,hr.2.trans hcT⟩
  refine ⟨f,g,hf,hg,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    unfold f
    rw [min_eq_left hr.2,min_eq_left hbc,hl r ⟨hr.1,hr.2.trans hce⟩]
    ring
  · intro r hr
    unfold g
    rw [min_eq_left hr.2,min_eq_left (hbc.trans hce),hl r hr]
    ring
  · intro r hr
    unfold f
    rw [min_eq_right hr.1]
    exact ha
  · intro het r hr
    unfold g
    rw [min_eq_right hr.1]
    exact hj het
  · intro r hr
    rcases hr.1.eq_or_lt with h|h
    · simp [← h,field,G]
    rw [before_c r ⟨hr.1,hr.2.trans (hsb.trans hbc)⟩,hz r ⟨h,hr.2⟩,sub_self,zero_mul]
  · intro r hr
    obtain ⟨a,k,_⟩ := limits H r ⟨hs.trans hr.1,hr.2.trans (hbc.trans hcT)⟩
    rw [before_c r ⟨hs.trans hr.1,hr.2.trans hbc⟩]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd r hr)) (add_nonneg (a.trans k) a)
  · intro r hr
    have hr' : r ∈ Icc 0 T := ⟨(hs.trans hsb).trans hr.1,hr.2⟩
    obtain ⟨a,k,_⟩ := limits H r hr'
    have p := mul_nonneg (sub_nonneg.mpr (hu r hr)) (add_nonneg (a.trans k) a)
    rw [←id r hr'] at p
    refine p.trans (sub_le_sub (mul_le_mul_of_nonneg_left ?_ (a.trans k))
      (mul_le_mul_of_nonneg_left ?_ a))
    · exact sub_le_sub_left (hm _ ⟨le_min hr'.1 hc0,(min_le_left _ _).trans hr'.2⟩
        _ hr' (min_le_left _ _)).1 C
    · exact add_le_add_left (hm _ ⟨le_min hr'.1 he0,(min_le_left _ _).trans hr'.2⟩
        _ hr' (min_le_left _ _)).1 C


theorem exists_pair (H : Window w z T) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hsb : s < b) (hbc : b ≤ c) (hce : c ≤ e) (he : e ≤ T)
    (hC : 0 < C)
    (ha : C*(1-threshold w z b) = 1-ρ+L*(c-b))
    (hh : L*(b-s) ≤ C*(threshold w z b-threshold w z s))
    (hi : 0 < s → L*(b-s) = C*(threshold w z b-threshold w z s))
    (hk : C*(1+threshold w z b)+L*(e-b) ≤ 1+ρ)
    (hj : e < T → C*(1+threshold w z b)+L*(e-b) = 1+ρ) :
    ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧
      (∀ r ∈ Icc s c, f r = f b - L*(r-b)) ∧
      (∀ r ∈ Icc s e, g r = g b + L*(r-b)) ∧
      (∀ r ∈ Icc c T, f r = 1-ρ) ∧
      (e < T → ∀ r ∈ Icc e T, g r = 1+ρ) ∧
      (∀ r ∈ Icc 0 s, field w z f g r = 0) ∧
      (∀ r ∈ Icc s b, field w z f g r ≤ 0) ∧
      (∀ r ∈ Icc b T, 0 ≤ field w z f g r) := by
  have hb := hbc.trans (hce.trans he)
  obtain ⟨hn,hm⟩ := control H hL hs hsb hb hC hh hi
  let P := profile w z s b C L
  have line (r : ℝ) (hr : s ≤ r) : P r = C * threshold w z b + L*(r-b) := by
    unfold P profile
    rw [if_neg (not_lt.mpr hr)]
  refine combine (C:=C) H hL hs hsb.le hbc hce he P hn hm ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [line c (hsb.le.trans hbc)]
    linarith only [ha]
  · rw [line e (hsb.le.trans (hbc.trans hce))]
    linarith only [hk]
  · intro h
    rw [line e (hsb.le.trans (hbc.trans hce))]
    linarith only [hj h]
  · intro r hr
    rw [line r hr.1,line b hsb.le]
    ring
  · intro r hr
    rcases hr.2.eq_or_lt with h|h
    · rw [h,line s le_rfl]
      linarith only [hi (hr.1.trans_le hr.2)]
    unfold P profile
    rw [if_pos h]
  · intro r hr
    rw [line r hr.1]
    exact compare_left H hs hsb hb hC hh r hr
  · intro r hr
    rw [line r (hsb.le.trans hr.1)]
    exact compare_right H hs hsb hC hh r hr

/-- If the amplitude wall is reached on the exact mask, the negative
phase has length zero.  The case b=0 includes perfect calibration. -/
theorem degenerate (H : Window w z T) (hL : 0 ≤ L)
    (hb : 0 ≤ b) (hbt : b ≤ T) (hl : slope w z b ≤ L)
    (hr : ρ = threshold w z b) :
    ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧
      (∀ r ∈ Icc b b, f r = f b - L*(r-b)) ∧
      (∀ r ∈ Icc b b, g r = g b + L*(r-b)) ∧
      (∀ r ∈ Icc b T, f r = 1-ρ) ∧
      (b < T → ∀ r ∈ Icc b T, g r = 1+ρ) ∧
      (∀ r ∈ Icc 0 b, field w z f g r = 0) ∧
      (∀ r ∈ Icc b b, field w z f g r ≤ 0) ∧
      (∀ r ∈ Icc b T, 0 ≤ field w z f g r) := by
  let P (r : ℝ) := threshold w z (min r b)
  have hp (r : ℝ) (hr' : r ∈ Icc 0 T) : min r b ∈ Icc 0 T :=
    ⟨le_min hr'.1 hb,(min_le_left r b).trans hr'.2⟩
  have hP : P b = ρ := by simp [P,hr]
  refine combine (C:=1) (s:=b) H hL hb le_rfl le_rfl le_rfl hbt P ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (delta_range H (hp x hx)).1
  · intro x hx y hy hxy
    have h := min_le_min_right b hxy
    refine ⟨delta_mono H (hp x hx) (hp y hy) h,?_⟩
    rcases hb.eq_or_lt with h₀|h₀
    · have m : min x b = b := min_eq_right (h₀.symm.le.trans hx.1)
      have n : min y b = b := min_eq_right (h₀.symm.le.trans hy.1)
      unfold P
      rw [m,n,sub_self]
      exact mul_nonneg hL (sub_nonneg.mpr hxy)
    have W : Window w z b := ⟨H.hw,H.hwz,H.hz,h₀,hbt.trans H.hT⟩
    refine (secant_bounds W (le_min hx.1 hb) h (min_le_right _ _)).2.trans
      (mul_le_mul hl ?_ (sub_nonneg.mpr h) hL)
    rcases le_total x b with h'|h'
    · rw [min_eq_left h']
      exact sub_le_sub (min_le_left _ _) le_rfl
    rw [min_eq_right h',min_eq_right (h'.trans hxy)]
    linarith
  · rw [hP]
  · rw [hP]
  · intro _
    rw [hP]
  · intro r h
    rw [le_antisymm h.2 h.1]
    ring
  · intro r h
    unfold P
    rw [min_eq_left h.2,one_mul]
  · intro r h
    unfold P
    rw [min_eq_left h.2,one_mul]
  · intro r h
    unfold P
    rw [one_mul]
    exact delta_mono H (hp r ⟨hb.trans h.1,h.2⟩) ⟨hb.trans h.1,h.2⟩ (min_le_left _ _)
#print axioms exists_pair
#print axioms degenerate
end
end Witness
