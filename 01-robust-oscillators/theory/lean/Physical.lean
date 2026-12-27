import Profile
import Floor

/-!
The same two admissible physical systems can share all three reports.
Conversely, positive drive separation gives a uniform positive noise
allowance for this pair for every zero-centre prefix.
-/
namespace Physical
open Real Set MeasureTheory Floor Rate Unequal
noncomputable section
variable {ρ L : ℝ} {u f : ℝ → ℝ}

theorem window : Window low high 0.8 := by
  obtain ⟨hl,hlt,hh,_,_⟩ := frequencies
  exact ⟨hl,hlt,hh,by norm_num,by norm_num⟩

private theorem applied (hl : 0 ≤ L) (hf : Law 0.8 ρ L f)
    (hu : IntervalIntegrable u volume 0 0.8) :
    IntervalIntegrable (fun r => f r*u r) volume 0 0.8 := by
  have h := hf.continuous hl
  rw [← uIcc_of_le (by norm_num : (0:ℝ) ≤ 0.8)] at h
  exact hu.continuousOn_mul h

private theorem translate_track {w x y z : ℝ} (h : Alias.shellTrack w 0 x y z) (d : ℝ) :
    Alias.shellTrack w d x y (z+d) := by
  obtain ⟨v,hl,hu,ha,hb⟩ := h
  rw [add_zero] at hb
  exact ⟨v,hl,hu,ha,congrArg (fun a => a+d) hb⟩

private theorem translate {w x y : ℝ} (h : shellSeen w 0 x y) (d : ℝ) :
    shellSeen w d (x+d) (y+d) := by
  obtain ⟨i,j,hi,hj⟩ := h
  exact ⟨i,j,translate_track hi d,translate_track hj d⟩

theorem unforced : ∃ x y, x ≤ y ∧ shellSeen low 0 x y ∧ shellSeen high 0 x y := by
  obtain ⟨hl,hlt,_,l,t⟩ := frequencies
  obtain ⟨_,_,hb,hc⟩ := prefix_data
  have joint : ambiguous B 1 C 1 0 0 0 0 0 p q := by
    apply (exact_pair4 _ _ _ _ _ _ _ _ _ _ _ hb zero_le_one hc zero_le_one le_rfl).2
    simp only [mul_zero,sub_zero,zero_add,abs_zero]
    exact gap
  obtain ⟨x,y,hxy,hx,hy⟩ := joint
  exact ⟨x,y,hxy,lift_seen _ _ _ _ hl (by linarith only [l]) hx,
    lift_seen _ _ _ _ (hl.trans hlt) t.le hy⟩

-- The gain laws and the free terminal pair (x,y) precede the command.
-- Both driven terminal reports are translations by the same scalar d.
theorem alias_floor (hL : 0 ≤ L) (h : mask low high 0.8 ρ L) :
    ∃ f g x y, Law 0.8 ρ L f ∧ Law 0.8 ρ L g ∧ x ≤ y ∧
    shellSeen low 0 x y ∧ shellSeen high 0 x y ∧
    ∀ u : ℝ → ℝ, IntervalIntegrable u volume 0 0.8 →
      IntervalIntegrable (fun r => f r*u r) volume 0 0.8 ∧
      IntervalIntegrable (fun r => g r*u r) volume 0 0.8 ∧
      ∃ d, d = drive low 0.8 f u ∧ d = drive high 0.8 g u ∧ x+d ≤ y+d ∧
      shellSeen low (drive low 0.8 f u) (x+d) (y+d) ∧
      shellSeen high (drive high 0.8 g u) (x+d) (y+d) ∧
      ∀ estimate : ℝ → ℝ → ℝ,
        0.0525 ≤ max |estimate (x+d) (y+d)-low^2| |estimate (x+d) (y+d)-high^2| := by
  obtain ⟨f,g,hf,hg,eq⟩ := h
  obtain ⟨x,y,hxy,hx,hy⟩ := unforced
  refine ⟨f,g,x,y,hf,hg,hxy,hx,hy,?_⟩
  intro u hu
  have he : drive low 0.8 f u = drive high 0.8 g u := by
    apply sub_eq_zero.mp
    rw [← field_integral low high window.ht hL hf hg u hu]
    calc
      _ = ∫ _r in (0:ℝ)..0.8, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le window.ht.le]
        intro r hr
        simp only [eq r hr,zero_mul]
      _ = 0 := by simp
  refine ⟨applied hL hf hu,applied hL hg hu,drive low 0.8 f u,rfl,he,
    add_le_add_right hxy _,translate hx _,?_,?_⟩
  · rw [he]
    exact translate hy _
  intro est
  obtain ⟨_,_,_,l,t⟩ := frequencies
  rw [l,t]
  exact Obstruction.accuracy_floor _

-- Positive signed centre separation suffices without knowing either gap.
theorem separation (hL : 0 ≤ L) (h : success low high 0.8 ρ L) :
    ∃ (u : ℝ → ℝ) (m : ℝ), 0 < m ∧ legal 0.8 u ∧
      (∫ r in (0:ℝ)..0.8, (u r)^2) ≤ 0.2 ∧
      ∀ f g, Law 0.8 ρ L f → Law 0.8 ρ L g →
        IntervalIntegrable (fun r => f r*u r) volume 0 0.8 ∧
        IntervalIntegrable (fun r => g r*u r) volume 0 0.8 ∧
        ∀ e : ℝ, 0 ≤ e → 8*e < m → ∀ p q : ℝ,
        ¬ ambiguous B 1 C 1 (drive low 0.8 f u) (drive high 0.8 g u) e 0 0 p q := by
  obtain ⟨u,m,hm,hu,d⟩ := h
  refine ⟨u,m,hm,hu,(energy_cap window.ht window.hT u hu).2,?_⟩
  intro f g hf hg
  refine ⟨applied hL hf hu.1,applied hL hg hu.1,?_⟩
  intro e he hme p q
  obtain ⟨_,_,hb,hc⟩ := prefix_data
  rw [exact_pair4 _ _ _ _ _ _ _ _ _ _ _ hb zero_le_one hc zero_le_one he,not_le]
  simp only [mul_zero,sub_zero,zero_add]
  have hgap : 0 ≤ gap4 B 1 C 1 p q := by
    unfold gap4
    exact le_min (le_min (abs_nonneg _) (abs_nonneg _)) (le_min (abs_nonneg _) (abs_nonneg _))
  have hsum : 2+B+C+1+1 ≤ 8 := by
    unfold B C coeff Alias.coeff
    linarith only [cos_le_one (low*0.8),cos_le_one (high*0.8)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsum he)
    (hme.trans_le (le_trans ((d f g hf hg).trans (le_abs_self _)) (le_add_of_nonneg_right hgap)))

#print axioms window
#print axioms unforced
#print axioms alias_floor
#print axioms separation
end
end Physical
