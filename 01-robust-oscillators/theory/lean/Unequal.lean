import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Unordered oscillator reports at 0, a and b.
   The two arbitrary forced-response offsets A and F correspond to times a and b.
   We impose no radius restriction on the initial states. -/
namespace Unequal
noncomputable section
open Real

def osc (x v ω t : ℝ) : ℝ := cos (ω*t)*x + sin (ω*t)/ω*v

def coefB (ω a b : ℝ) := sin (ω*b)/sin (ω*a)
def coefJ (ω a b : ℝ) := sin (ω*(b-a))/sin (ω*a)

theorem recurrence (x v ω a b A F : ℝ) (hw : ω ≠ 0) (ha : sin (ω*a) ≠ 0) :
    osc x v ω b + F =
    coefB ω a b * (osc x v ω a + A) - coefJ ω a b * x + (F-coefB ω a b*A) := by
  unfold osc coefB coefJ
  rw [mul_sub ω b a, Real.sin_sub]
  field_simp
  ring

theorem lift_prefix (x y ω a A : ℝ) (hw : ω ≠ 0) (ha : sin (ω*a) ≠ 0) :
    ∃ v, osc x v ω a + A = y := by
  refine ⟨(y-A-cos (ω*a)*x)*ω/sin (ω*a), ?_⟩
  unfold osc
  field_simp
  ring

-- An assigned particle is seen in the three indicated readings, in the recurrence model.
def track (B J D e x y z : ℝ) : Prop :=
  ∃ X Y : ℝ, |X-x| ≤ e ∧ |Y-y| ≤ e ∧ |B*Y-J*X+D-z| ≤ e

theorem physical (ω a b A F e x y z : ℝ) (hw : ω ≠ 0) (ha : sin (ω*a) ≠ 0) :
    track (coefB ω a b) (coefJ ω a b) (F-coefB ω a b*A) e x y z ↔
    ∃ X v, |X-x| ≤ e ∧ |osc X v ω a+A-y| ≤ e ∧ |osc X v ω b+F-z| ≤ e := by
  constructor
  · rintro ⟨X,Y,hx,hy,hz⟩
    obtain ⟨v,hv⟩ := lift_prefix X Y ω a A hw ha
    exact ⟨X,v,hx,by rwa [hv],by rwa [recurrence _ _ _ _ _ A _ hw ha,hv]⟩
  · rintro ⟨X,v,hx,hy,hz⟩
    rw [recurrence _ _ _ _ _ A _ hw ha] at hz
    exact ⟨X,_,hx,hy,hz⟩

-- Exact tube, including all three measurement errors.
theorem tube (B J D e x y z : ℝ) (hb : 0 ≤ B) (hj : 0 ≤ J) :
    track B J D e x y z ↔ |B*y-J*x+D-z| ≤ (1+B+J)*e := by
  constructor
  · rintro ⟨X,Y,hx,hy,hz⟩
    obtain ⟨hx1,hx2⟩ := abs_le.mp hx
    obtain ⟨hy1,hy2⟩ := abs_le.mp hy
    obtain ⟨hz1,hz2⟩ := abs_le.mp hz
    apply abs_le.mpr
    constructor <;> linarith [mul_le_mul_of_nonneg_left hy1 hb, mul_le_mul_of_nonneg_left hy2 hb,
      mul_le_mul_of_nonneg_left hx1 hj, mul_le_mul_of_nonneg_left hx2 hj]
  · intro h
    let t := (B*y-J*x+D-z)/(1+B+J)
    have ht : |t| ≤ e := by
      dsimp [t]
      rw [abs_div, abs_of_pos (show 0 < 1+B+J by linarith),
        div_le_iff₀ (by linarith : 0 < 1+B+J)]
      linarith
    refine ⟨x+t,y-t,?_,?_,?_⟩
    · simpa using ht
    · rwa [show y-t-y = -t by ring, abs_neg]
    · have hh : t*(1+B+J) = B*y-J*x+D-z := div_mul_cancel₀ _ (by linarith)
      rwa [show B*(y-t)-J*(x+t)+D-z=t by linarith]

theorem meet (u v r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃ x, |u-x| ≤ r ∧ |v-x| ≤ s) ↔ |u-v| ≤ r+s := by
  simp only [abs_le]
  constructor
  · rintro ⟨x,⟨h,i⟩,j,k⟩
    constructor <;> linarith
  · rintro ⟨h,i⟩
    refine ⟨max (u-r) (v-s), ?_⟩
    have p : max (u-r) (v-s) ≤ u+r := max_le (by linarith) (by linarith)
    have q : max (u-r) (v-s) ≤ v+s := max_le (by linarith) (by linarith)
    have l := le_max_left (u-r) (v-s)
    have g := le_max_right (u-r) (v-s)
    constructor <;> constructor <;> linarith

theorem diamond (u v k : ℝ) :
    (|u+v| ≤ k ∧ |u-v| ≤ k) ↔ |u| + |v| ≤ k := by
  simp only [abs_le]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv <;>
      simp only [abs_of_nonneg,abs_of_nonpos,hu,hv] <;> linarith
  · intro h
    have a := le_abs_self u
    have b := le_abs_self v
    have c := neg_le_abs u
    have d := neg_le_abs v
    constructor <;> constructor <;> linarith

-- Independent flips describe the two possible assignments at each time.
def sign (i : Bool) (x : ℝ) := if i then x else -x

def seen (B J D e m n p q x y : ℝ) : Prop :=
  ∃ i j : Bool, track B J D e (m+sign i p) (n+sign j q) x ∧
                track B J D e (m-sign i p) (n-sign j q) y

theorem rankMatch (a b x y e : ℝ) (h : x ≤ y) :
    (|min a b - x| ≤ e ∧ |max a b - y| ≤ e) ↔
    (|a-x| ≤ e ∧ |b-y| ≤ e) ∨ (|b-x| ≤ e ∧ |a-y| ≤ e) := by
  rcases le_total a b with h1|h1
  · rw [min_eq_left h1, max_eq_right h1]
    simp only [abs_le]
    constructor
    · exact Or.inl
    · rintro (h2|⟨⟨i,j⟩,k,l⟩)
      · exact h2
      · constructor <;> constructor <;> linarith
  · rw [min_eq_right h1, max_eq_left h1]
    simp only [abs_le]
    constructor
    · exact Or.inr
    · rintro (⟨⟨i,j⟩,k,l⟩|h2)
      · constructor <;> constructor <;> linarith
      · exact h2

theorem swap (B J D e m n p q x y : ℝ) (h : seen B J D e m n p q x y) :
    seen B J D e m n p q y x := by
  obtain ⟨i,j,h1,h2⟩ := h
  have s (k : Bool) (w : ℝ) : sign (!k) w = -sign k w := by cases k <;> simp [sign]
  exact ⟨!i,!j,by simpa only [s,← sub_eq_add_neg] using h2, by simpa only [s,sub_neg_eq_add] using h1⟩

def ambiguous (B J C K D F e m n p q : ℝ) : Prop :=
  ∃ x y : ℝ, x ≤ y ∧ seen B J D e m n p q x y ∧ seen C K F e m n p q x y

theorem fork (B J C K D F e m n p q : ℝ) :
    ambiguous B J C K D F e m n p q ↔
    ∃ i j k l : Bool,
      (∃ x, track B J D e (m+sign i p) (n+sign j q) x ∧
             track C K F e (m+sign k p) (n+sign l q) x) ∧
      (∃ y, track B J D e (m-sign i p) (n-sign j q) y ∧
             track C K F e (m-sign k p) (n-sign l q) y) := by
  constructor
  · rintro ⟨x,y,_,⟨i,j,u,v⟩,k,l,w,z⟩
    exact ⟨i,j,k,l,⟨x,u,w⟩,⟨y,v,z⟩⟩
  · rintro ⟨i,j,k,l,⟨x,u,w⟩,y,v,z⟩
    have r : seen B J D e m n p q x y := ⟨i,j,u,v⟩
    have s : seen C K F e m n p q x y := ⟨k,l,w,z⟩
    rcases le_total x y with h|h
    · exact ⟨x,y,h,r,s⟩
    · exact ⟨y,x,h,swap _ _ _ _ _ _ _ _ _ _ r,swap _ _ _ _ _ _ _ _ _ _ s⟩

def pairGap (B J C K p q : ℝ) (i j k l : Bool) : ℝ :=
    (B*sign j q - J*sign i p) - (C*sign l q - K*sign k p)

theorem matchCost (B J C K D F e m n p q : ℝ) (i j k l : Bool)
    (hb : 0 ≤ B) (hj : 0 ≤ J) (hc : 0 ≤ C) (hk : 0 ≤ K) (he : 0 ≤ e) :
    ((∃ x, track B J D e (m+sign i p) (n+sign j q) x ∧
             track C K F e (m+sign k p) (n+sign l q) x) ∧
      (∃ y, track B J D e (m-sign i p) (n-sign j q) y ∧
             track C K F e (m-sign k p) (n-sign l q) y)) ↔
    |(B-C)*n-(J-K)*m+D-F| + |pairGap B J C K p q i j k l| ≤ (2+B+C+J+K)*e := by
  have hr := mul_nonneg (by linarith : 0 ≤ 1+B+J) he
  have hs := mul_nonneg (by linarith : 0 ≤ 1+C+K) he
  simp only [tube B J D e _ _ _ hb hj,tube C K F e _ _ _ hc hk,meet _ _ _ _ hr hs]
  rw [← diamond]
  unfold pairGap
  ring_nf

theorem exact_pair (B J C K D F e m n p q : ℝ)
    (hb : 0 ≤ B) (hj : 0 ≤ J) (hc : 0 ≤ C) (hk : 0 ≤ K) (he : 0 ≤ e) :
    ambiguous B J C K D F e m n p q ↔
    ∃ i j k l : Bool, |(B-C)*n-(J-K)*m+D-F| +
      |pairGap B J C K p q i j k l| ≤ (2+B+C+J+K)*e := by
  rw [fork]
  simp only [matchCost B J C K D F e m n p q _ _ _ _ hb hj hc hk he]

-- A single model gives exactly two nonnegative half-gaps, allowing coincidences.
def hint (B J p q : ℝ) (s : Bool) : ℝ := |B*q - sign s (J*p)|

theorem choices (B J p q : ℝ) (i j : Bool) :
    ∃ s, |B*sign j q - J*sign i p| = hint B J p q s := by
  refine ⟨i == j, ?_⟩
  cases i <;> cases j <;> simp [hint,sign]
  · rw [show -(B*q) + J*p = -(B*q-J*p) by ring, abs_neg]
  · rw [show -(B*q) - J*p = -(B*q+J*p) by ring, abs_neg]

theorem realize (B J p q : ℝ) (s : Bool) :
    ∃ i j, B*sign j q - J*sign i p = hint B J p q s := by
  unfold hint
  rcases le_total 0 (B*q - sign s (J*p)) with h|h
  · rw [abs_of_nonneg h]
    refine ⟨s,true,?_⟩
    cases s <;> simp [sign]
  · rw [abs_of_nonpos h]
    refine ⟨!s,false,?_⟩
    cases s <;> simp [sign] <;> ring

def gap4 (B J C K p q : ℝ) : ℝ :=
    let f := fun s t => |hint B J p q s - hint C K p q t|
    min (min (f true true) (f true false)) (min (f false true) (f false false))

theorem gap4_le (B J C K p q r : ℝ) :
    gap4 B J C K p q ≤ r ↔ ∃ i j k l, |pairGap B J C K p q i j k l| ≤ r := by
  have aux : gap4 B J C K p q ≤ r ↔ ∃ s t, |hint B J p q s - hint C K p q t| ≤ r := by
    simp only [gap4, min_le_iff, Bool.exists_bool]
    tauto
  rw [aux]
  constructor
  · rintro ⟨s,t,h⟩
    obtain ⟨i,j,ij⟩ := realize B J p q s
    obtain ⟨k,l,kl⟩ := realize C K p q t
    exact ⟨i,j,k,l,by unfold pairGap; rwa [ij,kl]⟩
  · rintro ⟨i,j,k,l,h⟩
    obtain ⟨s,hs⟩ := choices B J p q i j
    obtain ⟨t,ht⟩ := choices C K p q k l
    refine ⟨s,t,?_⟩
    rw [← hs,← ht]
    exact le_trans (abs_abs_sub_abs_le_abs_sub _ _) h

theorem exact_pair4 (B J C K D F e m n p q : ℝ)
    (hb : 0 ≤ B) (hj : 0 ≤ J) (hc : 0 ≤ C) (hk : 0 ≤ K) (he : 0 ≤ e) :
    ambiguous B J C K D F e m n p q ↔
    |(B-C)*n-(J-K)*m+D-F| + gap4 B J C K p q ≤ (2+B+C+J+K)*e := by
  rw [exact_pair _ _ _ _ _ _ _ _ _ _ _ hb hj hc hk he,
      ← le_sub_iff_add_le',gap4_le]
  simp only [le_sub_iff_add_le']

#print axioms recurrence
#print axioms physical
#print axioms tube
#print axioms exact_pair
#print axioms exact_pair4
end
end Unequal
