import Optimal

/-! Strict convexity forces every robustly optimal input to saturate
the peak bound almost everywhere in the support of a contact pulse.
This proves secondary energy minimality, without imposing any energy
budget beyond the command peak bound. -/
namespace Saturation
open Critical (threshold)
open Rate Set MeasureTheory Obstruction Saddle
noncomputable section
variable {w z T ρ L s b x y t : ℝ} {f g v : ℝ → ℝ}

private def E (w z L b F G x : ℝ) :=
  (F+G)*threshold w z x + (F-G) - 2*L*(x-b)

private theorem chord (H : Window w z T) {F G : ℝ} (h : 0 < F+G)
    (hx : 0 ≤ x) (hxy : x < y) (hyt : y < t) (ht : t ≤ T) :
    (E w z L b F G y-E w z L b F G x)*(t-y) <
      (E w z L b F G t-E w z L b F G y)*(y-x) := by
  obtain ⟨r,hr,er⟩ := secant H hx hxy (hyt.le.trans ht)
  obtain ⟨q,hq,eq⟩ := secant H (hx.trans hxy.le) hyt ht
  have hrq := hr.2.trans hq.1
  have hgap : 0 < z^2-w^2 := sub_pos.mpr (pow_lt_pow_left₀ H.hwz H.hw.le (by norm_num : (2:ℕ) ≠ 0))
  have hh := (speed w z T H.hw H.hwz H.hz H.ht H.hT r q
    (hx.trans_lt hr.1) hrq.le (hq.2.le.trans ht)).1
  have hp : Rate.slope w z r < Rate.slope w z q :=
    sub_pos.mp (lt_of_lt_of_le (mul_pos (div_pos hgap (by norm_num)) (sub_pos.mpr hrq)) hh)
  have h₁ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp (sub_pos.mpr hxy)) (sub_pos.mpr hyt)
  have h₂ : (threshold w z y-threshold w z x)*(t-y) <
      (threshold w z t-threshold w z y)*(y-x) := by
    rw [er,eq,mul_right_comm (Rate.slope w z q)]
    exact h₁
  unfold E
  linarith only [mul_lt_mul_of_pos_left h₂ h]

private theorem id (H : Window w z T) (F G₀ : ℝ) (hx : x ∈ Icc 0 T) :
    E w z L b F G₀ x * (G w x + G z x) =
    2 * (G w x*(F-L*(x-b))-G z x*(G₀+L*(x-b))) := by
  unfold E
  linarith only [congrArg (fun q => (F+G₀)*q) (delta_id H hx)]

private theorem sum_pos (H : Window w z T) (hx : 0 < x) (ht : x ≤ T) :
    0 < G w x + G z x :=
  add_pos (Rate.pos w x H.hw (H.hwz.le.trans H.hz) hx (ht.trans H.hT))
    (Rate.pos z x (H.hw.trans H.hwz) H.hz hx (ht.trans H.hT))

theorem strict (H : Window w z T) (hr : ρ < 1) (hs : 0 ≤ s) (hsb : s < b) (hb : b ≤ T)
    (hf : Law T ρ L f) (hg : Law T ρ L g)
    (hfr : ∀ r ∈ Icc s b, f r = f b - L*(r-b))
    (hgr : ∀ r ∈ Icc s b, g r = g b + L*(r-b))
    (hn : ∀ r ∈ Icc s b, field w z f g r ≤ 0)
    (hp : ∀ r ∈ Icc b T, 0 ≤ field w z f g r) :
    ∀ r ∈ Ioc s T, r ≠ b → field w z f g r ≠ 0 := by
  have hb' : b ∈ Icc 0 T := ⟨hs.trans hsb.le,hb⟩
  have hfg : 0 < f b + g b := by
    linarith only [hr,(abs_le.mp (hf.band b hb')).1,(abs_le.mp (hg.band b hb')).1]
  let P := E w z L b (f b) (g b)
  have point (r : ℝ) (hr : r ∈ Icc s b) :
      P r * (G w r+G z r) = 2*field w z f g r := by
    unfold P field
    rw [id H (f b) (g b) ⟨hs.trans hr.1,hr.2.trans hb⟩,hfr r hr,hgr r hr]
  have nn (r : ℝ) (hr : r ∈ Ioc s b) : P r ≤ 0 := by
    have hh := point r ⟨hr.1.le,hr.2⟩
    have i := sum_pos H (hs.trans_lt hr.1) (hr.2.trans hb)
    exact nonpos_of_mul_nonpos_left (hh.trans_le (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) (hn r ⟨hr.1.le,hr.2⟩))) i
  have bz : P b = 0 := by
    have eq := le_antisymm (hn b ⟨hsb.le,le_rfl⟩) (hp b ⟨le_rfl,hb⟩)
    have i := point b ⟨hsb.le,le_rfl⟩
    rw [eq,mul_zero] at i
    exact (mul_eq_zero.mp i).resolve_right (sum_pos H (hs.trans_lt hsb) hb).ne'
  intro r hrt hrb zero
  have pr := sum_pos H (hs.trans_lt hrt.1) hrt.2
  rcases lt_or_gt_of_ne hrb with h|h
  · obtain ⟨x,hx,hxr⟩ := exists_between hrt.1
    have ch := chord (L:=L) (b:=b) H hfg (hs.trans hx.le) hxr h hb
    have i := point r ⟨hrt.1.le,h.le⟩
    rw [zero,mul_zero] at i
    have rz := (mul_eq_zero.mp i).resolve_right pr.ne'
    change (P r-P x)*(b-r) < (P b-P r)*(r-x) at ch
    rw [rz,bz] at ch
    linarith only [ch,mul_nonpos_of_nonpos_of_nonneg (nn x ⟨hx,hxr.le.trans h.le⟩) (sub_nonneg.mpr h.le)]
  obtain ⟨x,hx,hxb⟩ := exists_between hsb
  have ch := chord (L:=L) (b:=b) H hfg (hs.trans hx.le) hxb h hrt.2
  change (P b-P x)*(r-b) < (P r-P b)*(b-x) at ch
  have p : 0 < P r := by
    rw [bz] at ch
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hxb.le)
    linarith only [ch,mul_nonpos_of_nonpos_of_nonneg (nn x ⟨hx,hxb.le⟩) (sub_nonneg.mpr h.le)]
  have ra : r ∈ Icc 0 T := ⟨hs.trans hrt.1.le,hrt.2⟩
  have a := (abs_le.mp (hf.rate r ra b hb')).1
  have d := (abs_le.mp (hg.rate r ra b hb')).2
  rw [abs_of_pos (sub_pos.mpr h)] at a d
  have m := mul_pos p pr
  unfold P at m
  rw [id H (f b) (g b) ra] at m
  obtain ⟨j,k,_⟩ := limits H r ra
  unfold field at zero
  linarith only [zero,m,mul_le_mul_of_nonneg_left a (j.trans k),mul_le_mul_of_nonneg_left d j]


def energy (T : ℝ) (u : ℝ → ℝ) := ∫ r in (0:ℝ)..T, (u r)^2

theorem pulse_energy (H : Window w z T) (hs : 0 ≤ s) (hb : b ≤ T) (hsb : s ≤ b) :
    energy T (pulse s b) = (T-s)/4 := by
  unfold energy
  have hi : (∫ r in (0:ℝ)..T, (pulse s b r)^2) =
      ∫ r in (0:ℝ)..T, (Ioc s T).indicator (fun _ => (0.25:ℝ)) r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le H.ht.le]
    intro r hr
    by_cases he : r ≤ s
    · have ha : r ∉ Ioc s T := fun a => (not_lt.mpr he) a.1
      simp [pulse,he,ha]
    have ha : r ∈ Ioc s T := ⟨lt_of_not_ge he,hr.2⟩
    simp only [pulse,if_neg he,indicator_of_mem ha]
    split <;> norm_num
  rw [hi,intervalIntegral.integral_of_le H.ht.le,MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc hs le_rfl),← intervalIntegral.integral_of_le (hsb.trans hb),
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem saturation (H : Window w z T) (hL : 0 ≤ L)
    (hf : Law T ρ L f) (hg : Law T ρ L g)
    (hzr : ∀ r ∈ Icc 0 s, field w z f g r = 0)
    (hn : ∀ r ∈ Icc s b, field w z f g r ≤ 0)
    (hp : ∀ r ∈ Icc b T, 0 ≤ field w z f g r)
    (hnz : ∀ r ∈ Ioc s T, r ≠ b → field w z f g r ≠ 0)
    (hv : legal T v)
    (hm : drive w T f (pulse s b) - drive z T g (pulse s b) ≤
      |drive w T f v - drive z T g v|) :
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) T), (pulse s b r)^2 ≤ (v r)^2 := by
  have hcont : ContinuousOn (field w z f g) (uIcc 0 T) := by
    rw [uIcc_of_le H.ht.le]
    exact ((cont w).continuousOn.mul (hf.continuous hL)).sub
      ((cont z).continuousOn.mul (hg.continuous hL))
  let F := field w z f g
  let M := fun r => F r * pulse s b r - |F r * v r|
  have hpu := (legal_pulse s b T).1
  have hP := hpu.continuousOn_mul hcont
  have hV := (hv.1.continuousOn_mul hcont).abs
  have hI : IntervalIntegrable M volume 0 T := hP.sub hV
  have nn (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ M r := by
    apply sub_nonneg.mpr
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (hv.2 r hr) (abs_nonneg _))
    unfold F
    by_cases hrs : r ≤ s
    · rw [hzr r ⟨hr.1,hrs⟩]; simp
    by_cases hrb : r ≤ b
    · rw [abs_of_nonpos (hn r ⟨(lt_of_not_ge hrs).le,hrb⟩),pulse,if_neg hrs,if_pos hrb]
      exact le_of_eq (by ring)
    rw [abs_of_nonneg (hp r ⟨(lt_of_not_ge hrb).le,hr.2⟩),pulse,if_neg hrs,if_neg hrb]
  have int0 : (∫ r in (0:ℝ)..T, M r) = 0 := by
    apply le_antisymm _ (intervalIntegral.integral_nonneg H.ht.le nn)
    rw [← field_integral _ _ H.ht hL hf hg _ hpu,← field_integral _ _ H.ht hL hf hg _ hv.1] at hm
    unfold M F
    rw [intervalIntegral.integral_sub hP hV]
    exact sub_nonpos.mpr (hm.trans (intervalIntegral.abs_integral_le_integral_abs H.ht.le))
  rw [intervalIntegral.integral_of_le H.ht.le] at int0
  have mem := ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=T))
  have zz := (integral_eq_zero_iff_of_nonneg_ae (f:=M)
      (mem.mono (fun r hr => nn r (Ioc_subset_Icc_self hr))) hI.1).mp int0
  have apart : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ b := by
    rw [ae_iff]
    simp
  filter_upwards [mem,zz,ae_restrict_of_ae apart] with r hr he hrb
  by_cases hrs : r ≤ s
  · rw [pulse,if_pos hrs,zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _
  have pn := hnz r ⟨lt_of_not_ge hrs,hr.2⟩ hrb
  change F r * pulse s b r - |F r * v r| = (0:ℝ) at he
  have a := congrArg abs (sub_eq_zero.mp he)
  rw [abs_abs,abs_mul,abs_mul] at a
  have b' := mul_left_cancel₀ (abs_ne_zero.mpr pn) a
  exact le_of_eq (by rw [←sq_abs,←sq_abs (v r),b'])


def optimalAbs (w z T ρ L : ℝ) (v : ℝ → ℝ) : Prop :=
  legal T v ∧ ∀ f g, Law T ρ L f → Law T ρ L g →
    value w z T ρ L ≤ |drive w T f v - drive z T g v|

def minimal (w z T ρ L s b : ℝ) : Prop :=
  Optimal.wins w z T ρ L s b ∧ energy T (pulse s b) = (T-s)/4 ∧
  ∀ v, optimalAbs w z T ρ L v →
    (∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) T), (pulse s b r)^2 ≤ (v r)^2) ∧
    energy T (pulse s b) ≤ energy T v

theorem build (H : Window w z T) (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b ≤ T)
    (win : Optimal.wins w z T ρ L s b)
    (dom : ∀ v, optimalAbs w z T ρ L v →
        ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) T), (pulse s b r)^2 ≤ (v r)^2) :
    minimal w z T ρ L s b := by
  refine ⟨win,pulse_energy H hs hb hsb,?_⟩
  intro v hv
  refine ⟨dom v hv,?_⟩
  unfold energy
  rw [intervalIntegral.integral_of_le H.ht.le,intervalIntegral.integral_of_le H.ht.le]
  exact integral_mono_ae (energy_cap H.ht H.hT _ win.1).1.1
    (energy_cap H.ht H.hT _ hv.1).1.1 (dom v hv)

#print axioms strict
#print axioms pulse_energy
#print axioms saturation

end
end Saturation
