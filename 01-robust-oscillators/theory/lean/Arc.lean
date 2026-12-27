import ArcDefs
namespace Arc
open Real Set MeasureTheory Obstruction Rate
noncomputable section

variable {w z T b x y : ℝ}

theorem positions (H : Window w z T) (hb : b ∈ Icc 0 T) (hx : x ∈ Icc 0 (width z T b)) :
    0 ≤ left z b x ∧ left z b x ≤ b ∧ b ≤ right z b x ∧ right z b x ≤ T ∧
    cos (z*left z b x) = cos (z*b)+x ∧ cos (z*right z b x) = cos (z*b)-x := by
  have hz := H.hw.trans H.hwz
  obtain ⟨a,d⟩ := le_min_iff.mp hx.2
  obtain ⟨i,j,k⟩ := Mass.inverse (q := cos (z*b)+x) hz H.hz (le_refl 0)
    hb.1 (hb.2.trans H.hT) (le_add_of_nonneg_right hx.1)
    (by rw [mul_zero,cos_zero]; linarith only [a])
  obtain ⟨l,m,n⟩ := Mass.inverse (q := cos (z*b)-x) hz H.hz hb.1 hb.2 H.hT
    (by linarith only [d]) (sub_le_self _ hx.1)
  exact ⟨i,j,l,m,k,n⟩

theorem spec (H : Window w z T) (hb : b ∈ Icc 0 T) (hx : x ∈ Icc 0 (width z T b)) :
    0 ≤ left z b x ∧ left z b x ≤ b ∧ b ≤ mid w z b x ∧ mid w z b x ≤ right z b x ∧
    right z b x ≤ T ∧
    (∫ r in left z b x..b, G w r) = (∫ r in b..mid w z b x, G w r) ∧
    (∫ r in left z b x..b, G z r) = (∫ r in b..right z b x, G z r) := by
  have hz := H.hw.trans H.hwz
  have hw1 := H.hwz.le.trans H.hz
  obtain ⟨i,j,l,m,k,n⟩ := positions H hb hx
  have hy : (∫ r in left z b x..b, G z r) = (∫ r in b..right z b x, G z r) := by
    rw [Mass.integral _ hz, Mass.integral _ hz,k,n]
    ring
  have he := Mass.compare H i j l m hy
  rw [Mass.integral _ H.hw,Mass.integral _ H.hw,div_le_div_iff_of_pos_right (pow_pos H.hw 2)] at he
  have hle := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg H.hw.le i)
    (Mass.to_pi hw1 hb.1 (hb.2.trans H.hT)) (mul_le_mul_of_nonneg_left j H.hw.le)
  obtain ⟨a,d,g⟩ := Mass.inverse (q := 2*cos (w*b)-cos (w*left z b x))
    H.hw hw1 hb.1 l (m.trans H.hT) (by linarith only [he]) (by linarith only [hle])
  refine ⟨i,j,a,d,m,?_,hy⟩
  change cos (w*mid w z b x) = _ at g
  rw [Mass.integral _ H.hw,Mass.integral _ H.hw,g]
  ring

theorem edges (H : Window w z T) (hb : b ∈ Icc 0 T) :
    0 ≤ width z T b ∧ (width z T b = 0 → b = 0 ∨ b = T) ∧
    (left z b (width z T b) = 0 ∨ right z b (width z T b) = T) ∧
    left z b 0 = b ∧ mid w z b 0 = b ∧ right z b 0 = b := by
  have hz := H.hw.trans H.hwz
  have a := mul_nonneg hz.le hb.1
  have d := Mass.to_pi H.hz H.ht.le H.hT
  have e := mul_le_mul_of_nonneg_left hb.2 hz.le
  have le := cos_le_cos_of_nonneg_of_le_pi a d e
  have nn : 0 ≤ width z T b :=
    le_min (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr le)
  have l : left z b 0 = b := by
    rw [left,add_zero,arccos_cos a (e.trans d),mul_div_cancel_left₀ _ hz.ne']
  have r : right z b 0 = b := by
    rw [right,sub_zero,arccos_cos a (e.trans d),mul_div_cancel_left₀ _ hz.ne']
  have m : mid w z b 0 = b := by
    rw [mid,l,show 2*cos (w*b)-cos (w*b) = cos (w*b) by ring,
      arccos_cos (mul_nonneg H.hw.le hb.1) (Mass.to_pi (H.hwz.le.trans H.hz) hb.1 (hb.2.trans H.hT)),
      mul_div_cancel_left₀ _ H.hw.ne']
  have edge : left z b (width z T b) = 0 ∨ right z b (width z T b) = T := by
    unfold width
    rcases le_total (1-cos (z*b)) (cos (z*b)-cos (z*T)) with ha|ha
    · left
      rw [min_eq_left ha,left,show cos (z*b)+(1-cos (z*b)) = 1 by ring,arccos_one,zero_div]
    · right
      rw [min_eq_right ha,right,show cos (z*b)-(cos (z*b)-cos (z*T)) = cos (z*T) by ring,
        arccos_cos (a.trans e) d,mul_div_cancel_left₀ _ hz.ne']
  refine ⟨nn,?_,edge,l,m,r⟩
  intro h
  rwa [h,l,r] at edge

theorem order (H : Window w z T) (hb : b ∈ Icc 0 T) (hx : x ∈ Icc 0 (width z T b))
    (hy : y ∈ Icc 0 (width z T b)) (h : x < y) :
    left z b y < left z b x ∧ mid w z b x ≤ mid w z b y ∧ right z b x < right z b y := by
  obtain ⟨i,j,l,m,k,n⟩ := positions H hb hx
  obtain ⟨i',j',l',m',k',n'⟩ := positions H hb hy
  have hz := H.hw.trans H.hwz
  have lc : left z b y < left z b x := by
    by_contra! he
    have hc := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hz.le i)
      (Mass.to_pi H.hz i' ((j'.trans hb.2).trans H.hT)) (mul_le_mul_of_nonneg_left he hz.le)
    rw [k',k] at hc
    linarith only [hc,h]
  refine ⟨lc,?_,?_⟩
  · have le := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg H.hw.le i')
      (Mass.to_pi (H.hwz.le.trans H.hz) i ((j.trans hb.2).trans H.hT))
      (mul_le_mul_of_nonneg_left lc.le H.hw.le)
    exact div_le_div_of_nonneg_right (arccos_le_arccos (sub_le_sub_left le _)) H.hw.le
  · by_contra! he
    have hc := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hz.le (hb.1.trans l'))
      (Mass.to_pi H.hz (hb.1.trans l) (m.trans H.hT)) (mul_le_mul_of_nonneg_left he hz.le)
    rw [n,n'] at hc
    linarith only [hc,h]

#print axioms spec
#print axioms edges
#print axioms order
end
end Arc
