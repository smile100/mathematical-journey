import Threshold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace Mass
open Real Set MeasureTheory Obstruction Rate
noncomputable section

/-!
Explicit inverse cumulative responses.  The common window parameter T
records the hypotheses; the two formulas are valid on 0 ≤ s ≤ t ≤ T.
-/

def b (z _T s t : ℝ) : ℝ := arccos ((cos (z*s)+cos (z*t))/2) / z
def c (w z T s t : ℝ) : ℝ := arccos (2*cos (w*b z T s t)-cos (w*s)) / w

variable {w z T s t : ℝ}

theorem b_cont (_H : Window w z T) : Continuous (fun p : ℝ × ℝ => b z T p.1 p.2) := by
  unfold b
  exact (continuous_arccos.comp
    (((continuous_cos.comp (continuous_const.mul continuous_fst)).add
      (continuous_cos.comp (continuous_const.mul continuous_snd))).div_const 2)).div_const z

theorem c_cont (H : Window w z T) : Continuous (fun p : ℝ × ℝ => c w z T p.1 p.2) := by
  unfold c
  exact (continuous_arccos.comp
    ((continuous_const.mul (continuous_cos.comp (continuous_const.mul (b_cont H)))).sub
      (continuous_cos.comp (continuous_const.mul continuous_fst)))).div_const w

theorem integral (v : ℝ) (hv : 0 < v) (x y : ℝ) :
    (∫ r in x..y, G v r) = (cos (v*x)-cos (v*y))/v^2 := by
  have hd (r : ℝ) : HasDerivAt (fun t => -cos (v*t)/v^2) (G v r) r := by
    convert ((((hasDerivAt_id' r).const_mul v).cos).neg.div_const (v^2)) using 1
    unfold G
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((cont v).intervalIntegrable x y)]
  ring

theorem to_pi {v t : ℝ} (hv : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 4/5) : v*t ≤ π := by
  linarith only [mul_le_mul_of_nonneg_right hv ht,ht',two_le_pi]

theorem inverse {v x y q : ℝ}
    (hv : 0 < v) (hv1 : v ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 4/5)
    (hq : cos (v*y) ≤ q) (hq' : q ≤ cos (v*x)) :
    x ≤ arccos q / v ∧ arccos q / v ≤ y ∧ cos (v*(arccos q/v)) = q := by
  have h0 := mul_nonneg hv.le hx
  have h1 := to_pi hv1 (hx.trans hxy) hy
  have h2 := mul_le_mul_of_nonneg_left hxy hv.le
  have a := arccos_le_arccos hq'
  have d := arccos_le_arccos hq
  rw [arccos_cos h0 (h2.trans h1)] at a
  rw [arccos_cos (h0.trans h2) h1] at d
  rw [le_div_iff₀ hv, div_le_iff₀ hv, mul_div_cancel₀ _ hv.ne', mul_comm x v, mul_comm y v]
  exact ⟨a,d,cos_arccos ((neg_one_le_cos _).trans hq) (hq'.trans (cos_le_one _))⟩

theorem b_spec (H : Window w z T) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    s ≤ b z T s t ∧ b z T s t ≤ t ∧ (s < t → s < b z T s t ∧ b z T s t < t) ∧
    (∫ r in s..b z T s t, G z r) = (∫ r in b z T s t..t, G z r) := by
  have hz := H.hw.trans H.hwz
  have small := mul_nonneg hz.le hs
  have big := to_pi H.hz (hs.trans hst) (ht.trans H.hT)
  have le := cos_le_cos_of_nonneg_of_le_pi small big (mul_le_mul_of_nonneg_left hst hz.le)
  obtain ⟨a,d,e⟩ := inverse (q := (cos (z*s)+cos (z*t))/2)
    hz H.hz hs hst (ht.trans H.hT) (by linarith only [le]) (by linarith only [le])
  change cos (z*b z T s t) = _ at e
  change s ≤ b z T s t at a
  change b z T s t ≤ t at d
  refine ⟨a,d,?_,?_⟩
  · intro hl
    have lt := cos_lt_cos_of_nonneg_of_le_pi small big (mul_lt_mul_of_pos_left hl hz)
    constructor
    · apply lt_of_le_of_ne a
      intro he
      rw [← he] at e
      linarith only [lt,e]
    · apply lt_of_le_of_ne d
      intro he
      rw [he] at e
      linarith only [lt,e]
  · rw [integral _ hz,integral _ hz, e]
    ring

theorem cross (H : Window w z T) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    G z y*G w x ≤ G z x*G w y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,G]
  have hr := (Critical.ratio_strict w z T H.hw H.hwz H.hz H.hT).antitoneOn
    (show x ∈ Ioc 0 T from ⟨h,hxy.trans hy⟩)
    (show y ∈ Ioc 0 T from ⟨h.trans_le hxy,hy⟩) hxy
  exact (div_le_div_iff₀
    (pos w y H.hw (H.hwz.le.trans H.hz) (h.trans_le hxy) (hy.trans H.hT))
    (pos w x H.hw (H.hwz.le.trans H.hz) h ((hxy.trans hy).trans H.hT))).mp hr

theorem compare (H : Window w z T) {u : ℝ}
    (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T)
    (hy : (∫ r in s..u, G z r) = (∫ r in u..t, G z r)) :
    (∫ r in s..u, G w r) ≤ (∫ r in u..t, G w r) := by
  rcases (hs.trans hsu).eq_or_lt with h|h
  · have hs0 : s = 0 := le_antisymm (hsu.trans h.ge) hs
    rw [← h,hs0,intervalIntegral.integral_same]
    exact intervalIntegral.integral_nonneg (h.le.trans hut)
      (fun r hr => (limits H r ⟨hr.1,hr.2.trans ht⟩).1.trans
        (limits H r ⟨hr.1,hr.2.trans ht⟩).2.1)
  have a := intervalIntegral.integral_mono_on hsu
    (((cont w).intervalIntegrable (μ := volume) s u).const_mul (G z u))
    (((cont z).intervalIntegrable s u).mul_const (G w u))
    (fun _ hr => cross H (hs.trans hr.1) hr.2 (hut.trans ht))
  have d := intervalIntegral.integral_mono_on hut
    (((cont z).intervalIntegrable (μ := volume) u t).mul_const (G w u))
    (((cont w).intervalIntegrable u t).const_mul (G z u))
    (fun _ hr => cross H (hs.trans hsu) hr.1 (hr.2.trans ht))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,hy] at a
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const] at d
  exact le_of_mul_le_mul_left (a.trans d)
    (pos z u (H.hw.trans H.hwz) H.hz h ((hut.trans ht).trans H.hT))

theorem spec (H : Window w z T) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    s ≤ b z T s t ∧ b z T s t ≤ c w z T s t ∧ c w z T s t ≤ t ∧
    (s < t → s < b z T s t ∧ b z T s t < t) ∧
    (∫ r in s..b z T s t, G z r) = (∫ r in b z T s t..t, G z r) ∧
    (∫ r in s..b z T s t, G w r) = (∫ r in b z T s t..c w z T s t, G w r) := by
  obtain ⟨a,d,e,g⟩ := b_spec H hs hst ht
  have hx := compare H hs a d ht g
  rw [integral _ H.hw,integral _ H.hw,div_le_div_iff_of_pos_right (pow_pos H.hw 2)] at hx
  have le := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg H.hw.le hs)
    (to_pi (H.hwz.le.trans H.hz) (hs.trans a) ((d.trans ht).trans H.hT))
    (mul_le_mul_of_nonneg_left a H.hw.le)
  obtain ⟨i,j,k⟩ := inverse (q := 2*cos (w*b z T s t)-cos (w*s))
    H.hw (H.hwz.le.trans H.hz) (hs.trans a) d (ht.trans H.hT)
    (by linarith only [hx]) (by linarith only [le])
  refine ⟨a,i,j,e,g,?_⟩
  change cos (w*c w z T s t) = _ at k
  rw [integral _ H.hw,integral _ H.hw,k]
  ring

#print axioms b_cont
#print axioms c_cont
#print axioms integral
#print axioms spec
end
end Mass
