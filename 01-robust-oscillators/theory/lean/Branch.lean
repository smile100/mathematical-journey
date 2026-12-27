import CapRoot
import Arc

namespace Solve
open Set Real Rate Critical Obstruction Arc
noncomputable section
variable {w z T ρ L R b x : ℝ}

theorem strict_d (H : Window w z T) : StrictMonoOn (threshold w z) (Icc 0 T) := by
  intro u hu v hv huv
  obtain ⟨r,hr,eq⟩ := secant H hu.1 huv hv.2
  have hw2 : w^2 < z^2 := by
    nlinarith only [H.hw,H.hwz]
  have hp := hu.1.trans_lt hr.1
  have hd : 0 < r/2 := by linarith
  have hh := (speed w z T H.hw H.hwz H.hz H.ht H.hT (r/2) r hd
    (by linarith only [hp]) (hr.2.le.trans hv.2)).1
  have hz := slope_nonneg w z (r/2) H.hw H.hwz H.hz hd
    (by linarith only [hp,hr.2,hv.2,H.hT])
  have hs : 0 < slope w z r := by
    have h1 := mul_pos (div_pos (sub_pos.mpr hw2) (show (0:ℝ)<100 by norm_num))
      (show 0 < r-r/2 by linarith only [hp])
    linarith only [h1,hh,hz]
  exact sub_pos.mp (eq.symm ▸ mul_pos hs (sub_pos.mpr huv))

theorem top_zero (H : Window w z T) (ρ L : ℝ) (hb : b ∈ Icc 0 T) :
    scale w z ρ L b 0 = factor w z b ρ ∧
    (top w z ρ L b 0 ≤ 1+ρ ↔ threshold w z b ≤ ρ) ∧
    (top w z ρ L b 0 = 1+ρ ↔ threshold w z b = ρ) := by
  obtain ⟨_,_,_,_,hc,he⟩ := edges H hb
  unfold top scale factor
  rw [hc,he,sub_self,mul_zero,add_zero,add_zero,div_mul_eq_mul_div]
  refine ⟨rfl,?_,?_⟩
  · rw [div_le_iff₀ (denom H hb)]
    constructor <;> intro h <;> linarith only [h]
  · rw [div_eq_iff (denom H hb).ne']
    constructor <;> intro h <;> linarith only [h]

theorem top_inc (H : Window w z T) (ρ : ℝ) (hl : 0 < L) (hb : b ∈ Icc 0 T) :
    StrictMonoOn (top w z ρ L b) (Icc 0 (width z T b)) := by
  intro x hx y hy hxy
  obtain ⟨_,hc,he⟩ := Arc.order H hb hx hy hxy
  have hd := (delta_range H hb).1
  unfold top scale
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hc b) hl.le)) (denom H hb).le)
    (by linarith only [hd])) (mul_lt_mul_of_pos_left (sub_lt_sub_right he b) hl)

theorem scale_pos (H : Window w z T) (hr : ρ < 1) (hl : 0 ≤ L)
    (hb : b ∈ Icc 0 T) (hx : x ∈ Icc 0 (width z T b)) :
    0 < scale w z ρ L b x := by
  have hc := (Arc.spec H hb hx).2.2.1
  exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr hr)
    (mul_nonneg hl (sub_nonneg.mpr hc))) (denom H hb)

theorem width_zero (H : Window w z T) :
    width z T 0 = 0 ∧ width z T T = 0 := by
  constructor
  · apply le_antisymm _ (edges H ⟨le_rfl,H.ht.le⟩).1
    exact (min_le_left _ _).trans (by simp)
  · apply le_antisymm _ (edges H ⟨H.ht.le,le_rfl⟩).1
    exact (min_le_right _ _).trans (by simp)

def admissible (w z T ρ L b x : ℝ) : Prop :=
  x ∈ Icc 0 (width z T b) ∧ top w z ρ L b x ≤ 1+ρ ∧
    (x = width z T b ∨ top w z ρ L b x = 1+ρ)

theorem branch (H : Window w z T) (ρ : ℝ) (hL : 0 < L) (ht : R ≤ T)
    (hd : threshold w z R ≤ ρ) :
    ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 R) ∧
      ∀ b ∈ Icc 0 R, admissible w z T ρ L b (m b) := by
  have hi : Icc 0 R ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  refine at_clip (top w z ρ L) (1+ρ) (width_cont z T).continuousOn ?_
    (fun x => top_cont H ρ L ht (m := fun _ => x) continuousOn_const)
    (fun b _ => top_inner w z ρ L b) (fun b hb => top_inc H ρ hL (hi hb))
  intro b hb
  exact ⟨(edges H (hi hb)).1,(top_zero H ρ L (hi hb)).2.1.mpr
    ((delta_mono H (hi hb) ⟨hb.1.trans hb.2,ht⟩ hb.2).trans hd)⟩

theorem inner_pos (H : Window w z T) (ht : R ≤ T) (hd : threshold w z R ≤ ρ)
    (hb : b ∈ Ioo 0 R) (hx : admissible w z T ρ L b x) :
    left z b x < b := by
  have hb' : b ∈ Icc 0 T := ⟨hb.1.le,hb.2.le.trans ht⟩
  obtain ⟨h0,hw,_,hl,_,_⟩ := edges H hb'
  have hx0 : 0 < x := by
    apply lt_of_le_of_ne hx.1.1
    intro he
    rcases hx.2.2 with h|h
    · rcases hw (h.symm.trans he.symm) with h1|h1
      · exact hb.1.ne' h1
      · exact (hb.2.trans_le ht).ne h1
    · rw [← he] at h
      have h1 := (top_zero H ρ L hb').2.2.mp h
      exact not_le.mpr (strict_d H hb' ⟨hb.1.le.trans hb.2.le,ht⟩ hb.2) (hd.trans h1.ge)
  exact ((Arc.order H hb' ⟨le_rfl,h0⟩ hx.1 hx0).1).trans_eq hl

theorem end_zero (H : Window w z T) (hL : 0 < L) (hr : 0 ≤ R) (ht : R ≤ T)
    (ha : R = T ∨ threshold w z R = ρ)
    (hx : admissible w z T ρ L R x) : x = 0 := by
  rcases ha with h|h
  · subst R
    exact le_antisymm (hx.1.2.trans (width_zero H).2.le) hx.1.1
  · have he := (top_zero H ρ L ⟨hr,ht⟩).2.2.mpr h
    exact le_antisymm (le_of_not_gt fun hv =>
      not_le.mpr (top_inc H ρ hL ⟨hr,ht⟩ ⟨le_rfl,(edges H ⟨hr,ht⟩).1⟩ hx.1 hv)
        (hx.2.1.trans he.ge)) hx.1.1

#print axioms strict_d
#print axioms branch
#print axioms inner_pos
#print axioms end_zero
end
end Solve
