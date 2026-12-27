import Profile
import Speed
import Weighted

namespace Rate
open Real Set MeasureTheory Obstruction Convolution Critical
noncomputable section
variable {w z T ρ L : ℝ}

private theorem scalar (d e f F g G a l k v : ℝ)
    (h0 : 0 ≤ d) (hd : d ≤ e) (he : e < 1)
    (ha : a ≤ F) (hf : f-F ≤ l) (hg : G-g ≤ l)
    (hp : 0 ≤ k*v) (hgap : k*v/2 ≤ a*(e-d)-l*(1-e)) :
    k*v ≤ ((1+e)/(1-e)*F - G) - ((1+d)/(1-d)*f-g) := by
  have h1 := sub_pos.mpr he
  have h2 := sub_pos.mpr (hd.trans_lt he)
  have hb := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hd)
  have h3 := mul_le_mul_of_nonneg_left hf (mul_nonneg (show 0 ≤ 1+d by linarith) h1.le)
  have h4 := mul_le_mul_of_nonneg_left hg (mul_nonneg h2.le h1.le)
  have h6 := mul_le_mul_of_nonneg_left hp
    (sub_nonneg.mpr (show (1-d)*(1-e) ≤ 1 by
      simpa using mul_le_mul (show 1-d ≤ 1 by linarith)
        (show 1-e ≤ 1 by linarith) h1.le zero_le_one))
  apply le_of_mul_le_mul_right _ (mul_pos h2 h1)
  have p1 : (1+e)/(1-e)*(1-e) = 1+e := div_mul_cancel₀ _ h1.ne'
  have p2 : (1+d)/(1-d)*(1-d) = 1+d := div_mul_cancel₀ _ h2.ne'
  linarith only [hb,h3,h4,h6,hgap,
    congrArg (fun u => u*F*(1-d)) p1, congrArg (fun u => u*f*(1-e)) p2]

theorem normalized (H : Window w z T) (f g : ℝ → ℝ) {r : ℝ} (hr : r ∈ Ioc 0 T) :
    field w z f g r / G z r = (1+threshold w z r)/(1-threshold w z r)*f r - g r := by
  have hp := pos z r (H.hw.trans H.hwz) H.hz hr.1 (hr.2.trans H.hT)
  have h := delta_id H (Ioc_subset_Icc_self hr)
  have h1 : 0 < 1-threshold w z r := by
    linarith only [(delta_range H (Ioc_subset_Icc_self hr)).2,hr.2,H.hT]
  unfold field
  field_simp
  linarith only [congrArg (fun a => a*f r) h]

theorem narrow_secant (H : Window w z T) (hr : ρ < 1) (ha : threshold w z T ≤ ρ)
    (hL : 0 ≤ L) {ε : ℝ} (he : ε = cutoff w z T ρ - L) (hp : 0 < ε)
    {x y : ℝ} (hx : 0 < x) (ht : T-x ≤ ε/20) (hxy : x ≤ y) (hy : y ≤ T) :
    (ε/5)*(y-x)/2 ≤ (1-ρ)*(threshold w z y-threshold w z x) - L*(y-x)*(1-threshold w z y) := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  obtain ⟨r,hv,hs⟩ := secant H hx.le h hy
  have hw := H.hw.trans H.hwz
  have hm := slope_small w z T H.hw H.hwz H.hz H.ht H.hT
  have hn := slope_nonneg w z T H.hw H.hwz H.hz H.ht H.hT
  obtain ⟨a,b,c⟩ := params H hr ha
  have hbase := delta_range H (show T ∈ Icc 0 T from ⟨H.ht.le,le_rfl⟩)
  have hL1 : L ≤ 1 := by
    unfold cutoff at he
    linarith only [he,hp,mul_le_mul b hm hn zero_le_one]
  have hu : slope w z T - slope w z r ≤ ε/20 := by
    have hgap : z^2-w^2 ≤ 1 := by
      linarith only [sq_nonneg w,pow_le_pow_left₀ hw.le H.hz 2]
    apply (speed w z T H.hw H.hwz H.hz H.ht H.hT r T
      (hx.trans hv.1) (hv.2.le.trans hy) le_rfl).2.trans
    linarith only [ht,hv.1,mul_le_mul_of_nonneg_right hgap (sub_nonneg.mpr (hv.2.le.trans hy))]
  have hl : threshold w z T - threshold w z y ≤ ε/20 := by
    apply (secant_bounds H (hx.le.trans hxy) hy le_rfl).2.trans
    linarith only [ht,hxy,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hy)]
  have hmain : ε/10 ≤ (1-ρ)*slope w z r - L*(1-threshold w z y) := by
    have hρ : 0 ≤ ρ := hbase.1.trans ha
    have hT2 : threshold w z T ≤ 4/5 := hbase.2.trans H.hT
    have e0 : ε*(1-threshold w z T) = (1-ρ)*slope w z T-L*(1-threshold w z T) := by
      rw [he,cutoff]
      linarith only [congrArg (fun u => u*slope w z T) c]
    linarith only [e0, mul_le_mul_of_nonneg_left hT2 hp.le,
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr.le),
      mul_le_mul_of_nonneg_left hl hL,mul_le_mul_of_nonneg_right hL1 hp.le,mul_nonneg hρ hp.le]
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_right hmain (sub_nonneg.mpr hxy)]

theorem lower (H : Window w z T) (hr : ρ < 1) (ha : threshold w z T ≤ ρ)
    (hL : 0 ≤ L) (he : 0 < cutoff w z T ρ - L) :
    ∃ u, legal T u ∧ ∀ f g, Law T ρ L f → Law T ρ L g →
      T^3/48000 * (cutoff w z T ρ - L)^3 ≤ drive w T f u - drive z T g u := by
  let ε := cutoff w z T ρ - L
  let δ := T*ε/40
  have ht := H.ht
  have hp : 0 < ε := he
  have hd : 0 < δ := by unfold δ;positivity
  have hs : ε ≤ 1 := by
    have hm := slope_small w z T H.hw H.hwz H.hz H.ht H.hT
    have hn := slope_nonneg w z T H.hw H.hwz H.hz H.ht H.hT
    unfold ε cutoff
    linarith only [hL,mul_le_mul (params H hr ha).2.1 hm hn zero_le_one]
  have hw : 2*δ ≤ T/2 := by
    calc
      2*δ = T*ε/20 := by unfold δ; ring
      _ ≤ T*1/20 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs ht.le) (by norm_num)
      _ ≤ T/2 := by linarith
  have hu : 2*δ ≤ ε/20 := by
    calc
      2*δ = T*ε/20 := by unfold δ; ring
      _ ≤ 1*ε/20 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (show T ≤ 1 by linarith only [H.hT]) hp.le) (by norm_num)
      _ = ε/20 := by rw [one_mul]
  let I := {f : ℝ → ℝ // Law T ρ L f}
  let F := fun v : I × I => field w z v.1.val v.2.val
  have hc (i : I × I) : ContinuousOn (F i) (Icc 0 T) :=
    ((cont w).continuousOn.mul (i.1.property.continuous hL)).sub
      ((cont z).continuousOn.mul (i.2.property.continuous hL))
  have hpY (r : ℝ) (h : r ∈ Icc (T-2*δ) T) : T/3 ≤ G z r := by
    have h0 : 0 ≤ r := by linarith only [h.1,hw,ht]
    apply le_trans _ (OneSign.impulse_lower z r (H.hw.trans H.hwz) H.hz h0 (h.2.trans H.hT))
    linarith only [h.1,hw,ht]
  have hgap (i : I × I) (x : ℝ) (hx : x ∈ Icc (T-2*δ) T) (y : ℝ) (hy : y ∈ Icc (T-2*δ) T)
      (hxy : x ≤ y) : ε/5*(y-x) ≤ F i y/G z y - F i x/G z x := by
    have x0 : 0 < x := by linarith only [ht,hw,hx.1]
    have y0 := x0.trans_le hxy
    have xi : x ∈ Icc 0 T := ⟨x0.le,hx.2⟩
    have yi : y ∈ Icc 0 T := ⟨y0.le,hy.2⟩
    unfold F
    rw [normalized H _ _ ⟨y0,hy.2⟩, normalized H _ _ ⟨x0,hx.2⟩]
    apply scalar _ _ _ _ _ _ (1-ρ) (L*(y-x)) _ _
    · exact (delta_range H xi).1
    · exact delta_mono H xi yi hxy
    · linarith only [(delta_range H yi).2,hy.2,H.hT]
    · linarith only [(abs_le.mp (i.1.property.band y yi)).1]
    · have hl := i.1.property.rate x xi y yi
      rw [abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)] at hl
      exact (abs_le.mp hl).2
    · have hl := i.2.property.rate y yi x xi
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hl
      exact (abs_le.mp hl).2
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
    · exact narrow_secant H hr ha hL rfl hp x0 (by linarith only [hx.1,hu]) hxy hy.2
  obtain ⟨u,hi,hm,hv⟩ := Weighted.separate F (G z) T δ (T/3) (ε/5) hd
    (by linarith) (by positivity) (by positivity) (cont z) hpY hc hgap
  refine ⟨u,⟨hi,hm⟩,?_⟩
  intro f g hf hg
  have e := hv (⟨f,hf⟩,⟨g,hg⟩)
  rw [← field_integral w z H.ht hL hf hg u hi]
  refine le_trans (le_of_eq ?_) e
  change T^3/48000 * ε^3 = T/3 * (ε/5) * δ^2 / 2
  unfold δ; ring

#print axioms narrow_secant
#print axioms lower
end
end Rate
