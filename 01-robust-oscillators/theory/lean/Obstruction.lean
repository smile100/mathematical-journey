import Unequal
import Kernel

/- The same two reports work against every deterministic choice of third time
   and input obeying the bounds below. No prior on labels is used. -/
namespace Obstruction
open Real Unequal
noncomputable section

theorem overlap (s B J C K D F : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (hb : 1 + 0.6*s ≤ B) (hc : 1 + 0.6*s ≤ C) (hj : s ≤ J) (hk : s ≤ K)
    (hbc : |B-C| ≤ 0.105*0.98) (hjk : |J-K| ≤ 0.105*0.123*s)
    (hdf : |D-F| ≤ 0.105 * 2 * 0.8^4 * s^4 / 24) :
    ambiguous B J C K D F 0.001 0 0 0.25 0.002 := by
  apply (exact_pair _ _ _ _ _ _ _ _ _ _ _ (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num)).2
  refine ⟨true,true,true,true,?_⟩
  have h4 : s^4 ≤ s := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ht 3) hs
    linarith only [h]
  have hg : |pairGap B J C K 0.25 0.002 true true true true| ≤
      0.002*(0.105*0.98) + 0.25*(0.105*0.123*s) := by
    simp only [pairGap, Unequal.sign, if_true]
    obtain ⟨b₁,b₂⟩ := abs_le.mp hbc
    obtain ⟨j₁,j₂⟩ := abs_le.mp hjk
    apply abs_le.mpr
    constructor <;> linarith only [b₁,b₂,j₁,j₂]
  simp only [mul_zero,sub_zero,zero_add]
  linarith only [hg,hdf,h4,ht,hb,hc,hj,hk]

theorem accuracy_floor (z : ℝ) :
    0.0525 ≤ max |z-0.5| |z-0.605| := by
  have h := abs_sub_le (0.605 : ℝ) z 0.5
  rw [abs_sub_comm (0.605 : ℝ) z, abs_of_pos (by norm_num : (0 : ℝ) < 0.605-0.5)] at h
  linarith only [h, le_max_left |z-0.5| |z-0.605|,le_max_right |z-0.5| |z-0.605|]

theorem no_uniform_accuracy (B J C K D F : ℝ)
    (h : ambiguous B J C K D F 0.001 0 0 0.25 0.002)
    (estimate : ℝ → ℝ → ℝ) :
    ∃ x y, x ≤ y ∧ seen B J D 0.001 0 0 0.25 0.002 x y ∧
      seen C K F 0.001 0 0 0.25 0.002 x y ∧
      (0.05 < |estimate x y-0.5| ∨ 0.05 < |estimate x y-0.605|) := by
  obtain ⟨x,y,hxy,hx,hy⟩ := h
  exact ⟨x,y,hxy,hx,hy,lt_max_iff.mp (lt_of_lt_of_le (by norm_num) (accuracy_floor _))⟩

-- For every physical realization of one branch of the prefix, the squared
-- Euclidean norm of (initial position, initial velocity) is within the shell.
theorem shell (x v c k X Y : ℝ) (hc : 0.8 ≤ c) (hc' : c ≤ 1)
    (hk : 0.747 ≤ k) (hk' : k ≤ 0.8) (hX : |X| = 0.25) (hY : |Y| = 0.002)
    (hx : |x-X| ≤ 0.001) (hy : |c*x + k*v - Y| ≤ 0.001) :
    (1/3 : ℝ)^2 ≤ x^2+v^2 ∧ x^2+v^2 ≤ (4/3 : ℝ)^2 := by
  have h₁ := abs_abs_sub_abs_le_abs_sub x X
  obtain ⟨l,u⟩ := abs_le.mp (le_trans h₁ hx)
  rw [hX] at l u
  have h₂ := abs_abs_sub_abs_le_abs_sub (c*x) (-(k*v))
  rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < c),
    abs_of_pos (by linarith : 0 < k)] at h₂
  have h₃ := abs_sub_le (c*x+k*v) Y 0
  rw [sub_zero,sub_zero,hY] at h₃
  obtain ⟨lo,hi⟩ := abs_le.mp (le_trans h₂ h₃)
  have pl := mul_le_mul_of_nonneg_right hc (abs_nonneg x)
  have pu := mul_le_mul_of_nonneg_right hc' (abs_nonneg x)
  have vl := mul_le_mul_of_nonneg_right hk (abs_nonneg v)
  have vu := mul_le_mul_of_nonneg_right hk' (abs_nonneg v)
  have xv : 0.245 ≤ |v| := by linarith only [pl,l,vu,hi,hy]
  have yv : |v| ≤ 0.35 := by linarith only [pu,u,vl,lo,hy]
  have low := add_le_add
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.249) (by linarith only [l] : 0.249 ≤ |x|) 2)
    (pow_le_pow_left₀ (by norm_num) xv 2)
  have high := add_le_add
    (pow_le_pow_left₀ (abs_nonneg x) (by linarith only [u] : |x| ≤ 0.251) 2)
    (pow_le_pow_left₀ (abs_nonneg v) yv 2)
  rw [sq_abs, sq_abs] at low high
  constructor <;> linarith only [low,high]


/- Analytic coefficient bounds at b = a + a*s with a = 0.8. -/
def B (w s : ℝ) := coefB w 0.8 (0.8 + 0.8*s)
def J (w s : ℝ) := coefJ w 0.8 (0.8 + 0.8*s)
def G (w t : ℝ) := sin (w*t)/w

theorem prefix_bound (w : ℝ) (hw : 0 < w) (hw' : w^2 ≤ 0.605) :
    0.8 ≤ cos (w*0.8) ∧ 0.747 ≤ G w 0.8 ∧ G w 0.8 ≤ 0.8 ∧ 0 < sin (w*0.8) := by
  have h₁ := Kernel.cubic_sin (w*0.8) (by linarith)
  have h₂ := Real.sin_le (by linarith : 0 ≤ w*0.8)
  have h₃ := mul_le_mul_of_nonneg_right hw' hw.le
  have h₄ := Real.one_sub_sq_div_two_le_cos (x := w*0.8)
  unfold G
  rw [le_div_iff₀ hw, div_le_iff₀ hw]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hw,hw',h₁,h₂,h₃,h₄]

theorem coeff (w s : ℝ) (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    1+0.6*s ≤ B w s ∧ s ≤ J w s ∧ J w s ≤ 1.072*s ∧
    B w s = cos (w*(0.8*s)) + cos (w*0.8)*J w s ∧
    G w 0.8 * J w s = G w (0.8*s) := by
  obtain ⟨lo,gl,_,pos⟩ := prefix_bound w hw hw'
  have lim : w*0.8 ≤ π := by nlinarith [Real.two_le_pi]
  have jl : s ≤ J w s := by
    have t := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩
      ⟨(by linarith : 0 ≤ w*0.8),lim⟩ (sub_nonneg.2 ht) hs (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.sin_zero] at t
    unfold J coefJ
    rw [add_sub_cancel_left,le_div_iff₀ pos,show w*(0.8*s) = s*(w*0.8) by ring]
    exact t
  have Gj : G w 0.8 * J w s = G w (0.8*s) := by
    unfold J coefJ G
    rw [add_sub_cancel_left]
    field_simp
    ring
  have ju : J w s ≤ 1.072*s := by
    have r : G w (0.8*s) ≤ 0.8*s := by
      unfold G
      rw [div_le_iff₀ hw,mul_comm (0.8*s) w]
      exact Real.sin_le (mul_nonneg hw.le (by linarith))
    linarith only [r,Gj,mul_le_mul_of_nonneg_right gl (hs.trans jl),hs]
  have be : B w s = cos (w*(0.8*s)) + cos (w*0.8)*J w s := by
    unfold B J coefB coefJ
    rw [add_sub_cancel_left, mul_add, Real.sin_add]
    field_simp
    ring
  refine ⟨?_,jl,ju,be,Gj⟩
  have c₁ := Real.one_sub_sq_div_two_le_cos (x := w*(0.8*s))
  have c₂ := mul_le_mul_of_nonneg_right hw' (sq_nonneg s)
  have c₃ := mul_le_mul lo jl hs (by linarith)
  linarith only [be,c₁,c₂,c₃,mul_le_mul_of_nonneg_left ht hs,hs]

theorem cos_gap (u v r : ℝ) (hu : 0 < u) (huv : u ≤ v)
    (hd : v^2-u^2 = 0.105) (hr : 0 ≤ r) (ht : r ≤ 0.8) :
    |cos (u*r)-cos (v*r)| ≤ 0.105*0.32 := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_of_neg (by norm_num : (-2:ℝ) < 0)]
  have h₁ := Real.abs_sin_le_abs (x := (u*r+v*r)/2)
  have h₂ := Real.abs_sin_le_abs (x := (u*r-v*r)/2)
  rw [abs_of_nonneg (by nlinarith : 0 ≤ (u*r+v*r)/2)] at h₁
  rw [abs_of_nonpos (by nlinarith : (u*r-v*r)/2 ≤ 0)] at h₂
  have h := mul_le_mul h₁ h₂ (abs_nonneg _) (by nlinarith)
  have hh := congrArg (fun z => z*r^2) hd
  dsimp at hh
  linarith only [h,hh,pow_le_pow_left₀ hr ht 2]

theorem coef_gap (u v s : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hu' : u^2 = 0.5) (hv' : v^2 = 0.605) (hs : 0 ≤ s) (ht : s ≤ 1) :
    |B u s - B v s| ≤ 0.105*0.98 ∧ |J u s - J v s| ≤ 0.105*0.123*s := by
  have huv : u ≤ v := by nlinarith
  have hv1 : v ≤ 1 := by nlinarith
  have hd : v^2-u^2 = 0.105 := by linarith
  have hu2 : u^2 ≤ 0.605 := by linarith
  obtain ⟨_,gu,_,_⟩ := prefix_bound u hu hu2
  obtain ⟨_,_,_,bu,ju⟩ := coeff u s hu hu2 hs ht
  obtain ⟨_,jl,jr,bv,jv⟩ := coeff v s hv hv'.le hs ht
  have gl (r : ℝ) (hr : 0 ≤ r) (hm : r ≤ 0.8) :
      0 ≤ G u r - G v r ∧ G u r - G v r ≤ 0.105*r^3/6 := by
    obtain ⟨l,h⟩ := Kernel.secant u v r hu huv hv1 hr (by linarith)
    rw [hd] at l h
    unfold G
    constructor <;> linarith only [l,h,pow_nonneg hr 3]
  obtain ⟨g₁,g₂⟩ := gl 0.8 (by norm_num) le_rfl
  obtain ⟨g₃,g₄⟩ := gl (0.8*s) (by linarith) (by linarith)
  have h₁ := mul_nonneg g₁ (hs.trans jl)
  have h₂ := mul_le_mul g₂ jr (hs.trans jl) (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right gu hs
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ht 2) hs
  have hJ : |J u s - J v s| ≤ 0.105*0.123*s := by
    apply abs_le.mpr
    constructor <;> apply le_of_mul_le_mul_left _ (show 0 < G u 0.8 by linarith only [gu])
    all_goals linarith only [ju,jv,g₃,g₄,h₁,h₂,h₃,h₄,hs]
  refine ⟨?_,hJ⟩
  have c₁ := cos_gap u v (0.8*s) hu huv hd (by linarith) (by linarith)
  have c₂ := cos_gap u v 0.8 hu huv hd (by norm_num) le_rfl
  have h₅ := mul_le_mul (Real.abs_cos_le_one (u*0.8)) hJ (abs_nonneg _) zero_le_one
  have h₆ := mul_le_mul c₂ jr (hs.trans jl) (by norm_num)
  rw [← abs_mul] at h₅
  rw [← abs_of_nonneg (hs.trans jl), ← abs_mul] at h₆
  obtain ⟨i,j⟩ := abs_le.mp h₅
  obtain ⟨k,l⟩ := abs_le.mp h₆
  obtain ⟨m,n⟩ := abs_le.mp c₁
  apply abs_le.mpr
  constructor <;> linarith only [i,j,k,l,m,n,bu,bv,ht]

-- All instances of 'track' for this prefix can be realized within the shell.
theorem physical_track (w s D X Y z : ℝ) (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (hX : |X| = 0.25) (hY : |Y| = 0.002)
    (h : track (B w s) (J w s) D 0.001 X Y z) :
    ∃ x v, (1/3 : ℝ)^2 ≤ x^2+v^2 ∧ x^2+v^2 ≤ (4/3 : ℝ)^2 ∧
      |x-X| ≤ 0.001 ∧ |osc x v w 0.8 - Y| ≤ 0.001 ∧
      |osc x v w (0.8+0.8*s)+D-z| ≤ 0.001 := by
  obtain ⟨lo,gl,gu,pos⟩ := prefix_bound w hw hw'
  have hp := physical w 0.8 (0.8+0.8*s) 0 D 0.001 X Y z hw.ne' pos.ne'
  simp only [mul_zero, sub_zero, add_zero] at hp
  obtain ⟨x,v,hx,hy,hz⟩ := hp.mp h
  obtain ⟨l,u⟩ := shell x v _ _ X Y lo (Real.cos_le_one _) gl gu hX hY hx hy
  exact ⟨x,v,l,u,hx,hy,hz⟩

/- Only the bound on the forced-response difference remains a hypothesis.
   Both angular frequencies below are fixed and the time variable spans [0,1]. -/
theorem obstruction (s D F : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (hdf : |D-F| ≤ 0.105 * 2 * 0.8^4 * s^4 / 24) :
    ambiguous (B √0.5 s) (J √0.5 s) (B √0.605 s) (J √0.605 s)
      D F 0.001 0 0 0.25 0.002 := by
  have hu := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 0.5)
  have hv := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 0.605)
  have hu' := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.5)
  have hv' := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.605)
  obtain ⟨hb,hj,_⟩ := coeff _ s hu (by linarith only [hu']) hs ht
  obtain ⟨hc,hk,_⟩ := coeff _ s hv hv'.le hs ht
  obtain ⟨hbc,hjk⟩ := coef_gap _ _ s hu hv hu' hv' hs ht
  exact overlap s _ _ _ _ D F hs ht hb hc hj hk hbc hjk hdf

#print axioms prefix_bound
#print axioms coeff
#print axioms coef_gap
#print axioms physical_track
#print axioms obstruction

#print axioms overlap
#print axioms accuracy_floor
#print axioms no_uniform_accuracy
#print axioms shell
end
end Obstruction

