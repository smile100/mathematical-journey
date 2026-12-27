import Branch
import LastZero
import Cross

/-! A scalar branch of intervals. The actual switch b is chosen at or
after the last zero stop. No monotonicity of the outer residual is needed. -/
namespace Solve
open Set Real Rate Critical Obstruction Arc MeasureTheory
noncomputable section
variable {w z T ρ L R b s c e : ℝ}

structure Contact (w z T ρ L s b c e : ℝ) : Prop where
  hs : 0 ≤ s
  hsb : s < b
  hbc : b ≤ c
  hce : c ≤ e
  he : e ≤ T
  hx : (∫ r in s..b, G w r) = (∫ r in b..c, G w r)
  hy : (∫ r in s..b, G z r) = (∫ r in b..e, G z r)
  cert : ∃ C : ℝ, 0 < C ∧
    C*(1-threshold w z b) = 1-ρ+L*(c-b) ∧
    L*(b-s) ≤ C*(threshold w z b-threshold w z s) ∧
    (0 < s → L*(b-s) = C*(threshold w z b-threshold w z s)) ∧
    C*(1+threshold w z b)+L*(e-b) ≤ 1+ρ ∧
    (e < T → C*(1+threshold w z b)+L*(e-b) = 1+ρ)

def chosen (w z T ρ L b x : ℝ) : Prop :=
  admissible w z T ρ L b x ∧ (L = 0 → x = width z T b)

def root (w z T ρ L b x : ℝ) : Prop :=
  b ∈ Icc 0 T ∧ threshold w z b ≤ ρ ∧ chosen w z T ρ L b x ∧
  Contact w z T ρ L (left z b x) b (mid w z b x) (right z b x)

theorem positive (H : Window w z T) (hρ : 0 < ρ) (hr : ρ < 1)
    (hL : 0 < L) (hR : 0 < R) (ht : R ≤ T)
    (hd : threshold w z R ≤ ρ) (ha : R = T ∨ threshold w z R = ρ)
    (hl : L < cutoff w z R ρ) :
    ∃ b x, root w z T ρ L b x := by
  obtain ⟨m,hm,hp⟩ := branch H ρ hL ht hd
  have sub : Icc 0 R ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  have h0 : m 0 = 0 := le_antisymm
    ((hp 0 ⟨le_rfl,hR.le⟩).1.2.trans (width_zero H).1.le) (hp 0 ⟨le_rfl,hR.le⟩).1.1
  have h1 := end_zero H hL hR.le ht ha (hp R ⟨hR.le,le_rfl⟩)
  let s (t : ℝ) := left z t (m t)
  let e (t : ℝ) := right z t (m t)
  let C (t : ℝ) := scale w z ρ L t (m t)
  let P (t : ℝ) := top w z ρ L t (m t)
  have cs : ContinuousOn s (Icc 0 R) := left_cont z hm
  have ce : ContinuousOn e (Icc 0 R) := right_cont z hm
  have cp : ContinuousOn P (Icc 0 R) := top_cont H ρ L ht hm
  have cc : ContinuousOn C (Icc 0 R) := scale_cont H ρ L ht hm
  have er0 : e 0 < T := by
    unfold e
    rw [h0,(edges H ⟨le_rfl,H.ht.le⟩).2.2.2.2.2]
    exact H.ht
  have pr0 : P 0 < 1+ρ := by
    unfold P
    rw [h0]
    obtain ⟨_,le,eq⟩ := top_zero H ρ L ⟨le_rfl,H.ht.le⟩
    have hz : threshold w z 0 = 0 := by simp [threshold,G]
    exact lt_of_le_of_ne (le.mpr (hz.le.trans hρ.le)) (fun h => hρ.ne (hz.symm.trans (eq.mp h)))
  have sr : s R = R := by
    unfold s
    rw [h1,(edges H ⟨hR.le,ht⟩).2.2.2.1]
  have alt (b : ℝ) (hb : b ∈ Icc 0 R) :
      s b = 0 ∨ e b = T ∨ P b = 1+ρ := by
    rcases (hp b hb).2.2 with hx|hx
    · unfold s e
      rw [hx]
      exact ((edges H (sub hb)).2.2.1).imp_right Or.inl
    · exact Or.inr (Or.inr hx)
  obtain ⟨b0,hb0,hz,hv⟩ := LastZero.start hR cs ce cp er0 pr0 (hR.trans_eq sr.symm) alt
  have pos (b : ℝ) (hb : b ∈ Icc 0 R) :
      0 < C b ∧ 0 ≤ s b ∧ s b ≤ b := by
    have hx := (hp b hb).1
    obtain ⟨i,j,_⟩ := Arc.spec H (sub hb) hx
    exact ⟨scale_pos H hr hL.le (sub hb) hx,i,j⟩
  have inside (b : ℝ) (hb : b ∈ Ioo 0 R) : s b < b :=
    inner_pos H ht hd hb (hp b (Ioo_subset_Icc_self hb))
  have hc : L < C R * slope w z R := by
    unfold C
    rw [h1,(top_zero H ρ L ⟨hR.le,ht⟩).1]
    exact hl
  obtain ⟨b,hb,hbb,hh,hi⟩ := Cross.exists_switch H hR ht cs cc pos inside sr hc b0 hb0 hz
  obtain ⟨hx,hk,_⟩ := hp b (Ioo_subset_Icc_self hb)
  have hbt := sub (Ioo_subset_Icc_self hb)
  obtain ⟨hs,_,hbc,hce,he,X,Y⟩ := Arc.spec H hbt hx
  refine ⟨b,m b,hbt,(delta_mono H hbt ⟨hR.le,ht⟩ hb.2.le).trans hd,
    ⟨hp b (Ioo_subset_Icc_self hb),fun h => (hL.ne' h).elim⟩,
    hs,inside b hb,hbc,hce,he,X,Y,C b,
    (pos b (Ioo_subset_Icc_self hb)).1,div_mul_cancel₀ _ (denom H hbt).ne',hh,hi,hk,?_⟩
  intro he'
  exact (hv b ⟨hbb,hb.2.le⟩).resolve_left he'.ne

#print axioms positive
end
end Solve
