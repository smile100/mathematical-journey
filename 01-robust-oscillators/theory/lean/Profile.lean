import RateBase
import Curvature

namespace Rate
open Real Set MeasureTheory Obstruction Convolution Critical
noncomputable section
variable {w z T ρ L : ℝ}

def factor (w z T ρ : ℝ) := (1-ρ)/(1-threshold w z T)
def cutoff (w z T ρ : ℝ) := factor w z T ρ * slope w z T
def hidden (w z T ρ L : ℝ) := threshold w z T ≤ ρ ∧ cutoff w z T ρ ≤ L
def mask (w z T ρ L : ℝ) := ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧
  ∀ r ∈ Icc 0 T, field w z f g r = 0
def success (w z T ρ L : ℝ) := ∃ (u : ℝ → ℝ) (m : ℝ),
  0 < m ∧ legal T u ∧ ∀ f g, Law T ρ L f → Law T ρ L g →
    m ≤ drive w T f u - drive z T g u

theorem delta_id (H : Window w z T) {r : ℝ} (hr : r ∈ Icc 0 T) :
    threshold w z r * (G w r + G z r) = G w r - G z r := by
  rcases hr.1.eq_or_lt with h|h
  · simp [← h,G]
  have hs := add_pos (pos w r H.hw (H.hwz.le.trans H.hz) h (hr.2.trans H.hT))
    (pos z r (H.hw.trans H.hwz) H.hz h (hr.2.trans H.hT))
  exact div_mul_cancel₀ _ hs.ne'

theorem delta_range (H : Window w z T) {r : ℝ} (hr : r ∈ Icc 0 T) :
    0 ≤ threshold w z r ∧ threshold w z r ≤ r := by
  rcases hr.1.eq_or_lt with h|h
  · simp [← h,threshold,G]
  have hr1 := hr.2.trans H.hT
  obtain ⟨a,b,c⟩ := limits H r hr
  have ps := add_pos (pos w r H.hw (H.hwz.le.trans H.hz) h hr1)
    (pos z r (H.hw.trans H.hwz) H.hz h hr1)
  refine ⟨div_nonneg (sub_nonneg.mpr b) ps.le,(div_le_iff₀ ps).2 ?_⟩
  apply (Kernel.secant w z r H.hw H.hwz.le H.hz h.le hr1).2.trans
  have hz2 : z^2-w^2 ≤ 1 := by
    linarith only [sq_nonneg w,pow_le_pow_left₀ (H.hw.trans H.hwz).le H.hz 2]
  have hh := mul_le_mul_of_nonneg_left hz2 (div_nonneg (pow_nonneg h.le 3) (by norm_num : (0:ℝ) ≤ 6))
  have hu := mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)
  have hl := mul_le_mul_of_nonneg_left (OneSign.impulse_lower z r (H.hw.trans H.hwz) H.hz h.le hr1) h.le
  linarith only [hh,hu,hl,mul_nonneg h.le (a.trans b),sq_nonneg r]

theorem delta_cont (H : Window w z T) : ContinuousOn (threshold w z) (Icc 0 T) := by
  intro r hr
  rcases hr.1.eq_or_lt with h|h
  · subst r
    rw [Metric.continuousWithinAt_iff]
    intro ε he
    refine ⟨ε,he,?_⟩
    intro x hx hxe
    have hz : threshold w z 0 = 0 := by simp [threshold,G]
    obtain ⟨l,u⟩ := delta_range H hx
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1] at hxe
    rw [Real.dist_eq,hz,sub_zero,abs_of_nonneg l]
    exact u.trans_lt hxe
  · exact (delta_deriv w z r H.hw H.hwz H.hz h (hr.2.trans H.hT)).continuousAt.continuousWithinAt

theorem secant (H : Window w z T) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ T) :
    ∃ r ∈ Ioo x y, threshold w z y - threshold w z x = slope w z r * (y-x) := by
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope (threshold w z) (slope w z) hxy
    ((delta_cont H).mono (Icc_subset_Icc hx hy))
    (fun s hs => delta_deriv w z s H.hw H.hwz H.hz (hx.trans_lt hs.1)
      ((hs.2.le.trans hy).trans H.hT))
  exact ⟨r,hr,((eq_div_iff (sub_pos.mpr hxy).ne').mp e).symm⟩

theorem secant_bounds (H : Window w z T) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    0 ≤ threshold w z y - threshold w z x ∧
    threshold w z y - threshold w z x ≤ slope w z T * (y-x) := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  obtain ⟨r,hr,e⟩ := secant H hx h hy
  have hr' := hr.2.le.trans hy
  have p := hx.trans_lt hr.1
  rw [e]
  exact ⟨mul_nonneg (slope_nonneg w z r H.hw H.hwz H.hz p (hr'.trans H.hT)) (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_right (slope_mono w z T H.hw H.hwz H.hz H.ht H.hT
      ⟨p,hr'⟩ ⟨H.ht,le_rfl⟩ hr') (sub_nonneg.mpr hxy)⟩

theorem delta_mono (H : Window w z T) : MonotoneOn (threshold w z) (Icc 0 T) :=
  fun _ hx _ hy h => sub_nonneg.mp (secant_bounds H hx.1 h hy.2).1

theorem delta_lip (H : Window w z T) (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T) :
    |threshold w z x - threshold w z y| ≤ slope w z T * |x-y| := by
  rcases le_total y x with h|h
  · obtain ⟨a,b⟩ := secant_bounds H hy.1 h hx.2
    rwa [abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr h)]
  · obtain ⟨a,b⟩ := secant_bounds H hx.1 h hy.2
    rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr h)]
    exact b

theorem params (_H : Window w z T) (hr : ρ < 1) (ha : threshold w z T ≤ ρ) :
    0 < factor w z T ρ ∧ factor w z T ρ ≤ 1 ∧
    factor w z T ρ * (1-threshold w z T) = 1-ρ := by
  have p := sub_pos.mpr (ha.trans_lt hr)
  exact ⟨div_pos (sub_pos.mpr hr) p,(div_le_iff₀ p).mpr (by linarith),div_mul_cancel₀ _ p.ne'⟩

theorem profiles (H : Window w z T) (hr : ρ < 1) (ha : threshold w z T ≤ ρ)
    {p : ℝ → ℝ} (hp : ∀ r ∈ Icc 0 T, 0 ≤ p r ∧ p r ≤ factor w z T ρ * threshold w z T)
    (hl : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |p x-p y| ≤ L*|x-y|) :
    Law T ρ L (fun r => factor w z T ρ - p r) ∧ Law T ρ L (fun r => factor w z T ρ + p r) := by
  obtain ⟨_,b,c⟩ := params H hr ha
  constructor
  · constructor
    · intro x hx
      obtain ⟨l,u⟩ := hp x hx
      rw [abs_le];constructor <;> linarith only [l,u,b,c]
    · intro x hx y hy
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact hl x hx y hy
  · constructor
    · intro x hx
      obtain ⟨l,u⟩ := hp x hx
      rw [abs_le];constructor <;> linarith only [l,u,b,c]
    · intro x hx y hy
      rw [add_sub_add_left_eq_sub]
      exact hl x hx y hy

theorem masking (H : Window w z T) (hr : ρ < 1) (h : hidden w z T ρ L) :
    mask w z T ρ L := by
  let A := factor w z T ρ
  let p := fun r => A * threshold w z r
  have hA : 0 ≤ A := (params H hr h.1).1.le
  have hp (r : ℝ) (ht : r ∈ Icc 0 T) : 0 ≤ p r ∧ p r ≤ A * threshold w z T :=
    ⟨mul_nonneg hA (delta_range H ht).1,
     mul_le_mul_of_nonneg_left (delta_mono H ht ⟨H.ht.le,le_rfl⟩ ht.2) hA⟩
  have hl (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T) :
      |p x-p y| ≤ L*|x-y| := by
    dsimp only [p]
    rw [← mul_sub,abs_mul,abs_of_nonneg hA]
    apply le_trans (mul_le_mul_of_nonneg_left (delta_lip H x hx y hy) hA)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)
  obtain ⟨f,g⟩ := profiles H hr h.1 hp hl
  refine ⟨_,_,f,g,?_⟩
  intro r hr'
  unfold field
  dsimp only [p,A]
  linarith only [congrArg (fun u => factor w z T ρ * u) (delta_id H hr')]

#print axioms delta_cont
#print axioms secant_bounds
#print axioms delta_lip
#print axioms profiles
#print axioms masking
end
end Rate
