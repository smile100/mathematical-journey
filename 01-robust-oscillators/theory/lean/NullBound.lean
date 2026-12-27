import Optimal

/- A positive interval of gain radii excludes ALL commands nulling the
   high-frequency nominal response, even with unrestricted switching. -/
namespace NullBound
open Set MeasureTheory Rate Saddle Obstruction Critical Convolution
noncomputable section
variable {w z T ρ L : ℝ}

def ceiling (w z T : ℝ) := |D w T (pulse 0 (Mass.b z T 0 T))|
def full (w z T ρ : ℝ) := ((1-ρ)*Formula.tail w 0 T - (1+ρ)*Formula.tail z 0 T)/2

theorem null_pulse (H : Window w z T) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ T) :
    D z T (pulse s (Mass.b z T s T)) = 0 := by
  obtain ⟨h₁,h₂,_,hb⟩ := Mass.b_spec H hs ht le_rfl
  have eq := Formula.pulse_int (G z) hs h₁ h₂ (cont z).continuousOn
  unfold D
  rw [hb] at eq
  linarith only [eq]

private theorem scaled (v k : ℝ) (u : ℝ → ℝ) :
    drive v T (fun _ => k) u = k * D v T u := by
  unfold drive D
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  ring

theorem bound (H : Window w z T) (u : ℝ → ℝ) (hu : legal T u) (hz : D z T u = 0) :
    |D w T u| ≤ ceiling w z T := by
  let b := Mass.b z T 0 T
  let p := threshold w z b
  obtain ⟨h₁,h₂,_,_⟩ := Mass.b_spec H le_rfl H.ht.le le_rfl
  have hb : b ∈ Icc (0:ℝ) T := ⟨h₁,h₂⟩
  have pp : 0 ≤ p := (delta_range H hb).1
  have pl : p < 1 := lt_of_le_of_lt ((delta_range H hb).2.trans hb.2) (by linarith [H.hT])
  have hf : Law T p 0 (fun _ => 1-p) := by
    constructor
    · intro r _
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg pp]
    · intros; simp
  have hg : Law T p 0 (fun _ => 1+p) := by
    constructor
    · intro r _
      rw [add_sub_cancel_left,abs_of_nonneg pp]
    · intros; simp
  let F := field w z (fun _ => 1-p) (fun _ => 1+p)
  have aux (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) :
      F r = (threshold w z r - p)*(G w r + G z r) := by
    unfold F field
    rw [sub_mul,delta_id H hr]
    ring
  have nn (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) : 0 ≤ G w r + G z r := by
    obtain ⟨a,c,_⟩ := limits H r hr
    exact add_nonneg (a.trans c) a
  have hn (r : ℝ) (hr : r ∈ Icc (0:ℝ) b) : F r ≤ 0 := by
    have ht : r ∈ Icc (0:ℝ) T := ⟨hr.1,hr.2.trans hb.2⟩
    rw [aux r ht]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (delta_mono H ht hb hr.2)) (nn r ht)
  have hp (r : ℝ) (hr : r ∈ Icc b T) : 0 ≤ F r := by
    have ht : r ∈ Icc (0:ℝ) T := ⟨hb.1.trans hr.1,hr.2⟩
    rw [aux r ht]
    exact mul_nonneg (sub_nonneg.mpr (delta_mono H hb ht hr.1)) (nn r ht)
  have h0 (r : ℝ) (hr : r ∈ Icc (0:ℝ) 0) : F r = 0 := by
    have h : r = 0 := le_antisymm hr.2 hr.1
    simp [F,field,h,G]
  have q := support (w:=w) (z:=z) H.ht le_rfl hf hg h0 hn hp u hu
  have zn : D z T (pulse 0 b) = 0 := null_pulse H le_rfl H.ht.le
  have pa := sub_pos.mpr pl
  rw [scaled,scaled,scaled,scaled,hz,zn,mul_zero,sub_zero,sub_zero,abs_mul,abs_of_pos pa] at q
  exact (le_of_mul_le_mul_left q pa).trans (le_abs_self _)

theorem strict (H : Window w z T) : ceiling w z T < full w z T 0 := by
  have h := Counter.not_balanced H (L:=0) le_rfl le_rfl H.ht.le
  dsimp only at h
  rw [scaled,scaled,null_pulse H le_rfl H.ht.le,one_mul,mul_zero,sub_zero] at h
  have hd : threshold w z 0 = 0 := by simp [threshold,G]
  have hl : slope w z 0 ≤ 0 := by simp [Rate.slope,Critical.wronskian,G]
  have eq := (Solve.one_way H (ρ:=0) le_rfl (L:=0) le_rfl ⟨le_rfl,H.ht.le⟩ hd hl).1
  rw [eq] at h
  simpa [Formula.score,ceiling,full] using h

theorem exclude (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (gap : ceiling w z T < full w z T ρ)
    (u : ℝ → ℝ) (hu : legal T u) (hz : D z T u = 0) :
    |drive w T (fun _ => 1) u - drive z T (fun _ => 1) u| < value w z T ρ L := by
  rw [scaled,scaled,hz,mul_zero,sub_zero,one_mul]
  refine ((bound H u hu hz).trans_lt gap).trans_le ?_
  have q := Envelope.raw H hρ hL (s:=0) le_rfl le_rfl le_rfl H.ht.le le_rfl H.ht.le rfl rfl
  unfold Formula.score Formula.loss at q
  unfold full
  linarith only [q]

theorem interval (H : Window w z T) :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ < η → ∀ L : ℝ, 0 ≤ L →
      ∀ u : ℝ → ℝ, legal T u → D z T u = 0 →
        |drive w T (fun _ => 1) u - drive z T (fun _ => 1) u| < value w z T ρ L := by
  have hc : Continuous (full w z T) := by unfold full; fun_prop
  have ho := isOpen_lt (continuous_const (y:=ceiling w z T)) hc
  obtain ⟨η,hη,he⟩ := Metric.isOpen_iff.mp ho 0 (strict H)
  refine ⟨η,hη,fun ρ hρ h L hL => exclude H hρ hL (he ?_)⟩
  simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg hρ] using h

#print axioms null_pulse
#print axioms bound
#print axioms strict
#print axioms exclude
#print axioms interval
end
end NullBound
