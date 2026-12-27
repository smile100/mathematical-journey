import ArcDefs

/-! A continuous monotone scalar solve, allowing the answer to hit a moving cap. -/
namespace Solve
open Set Real Filter Topology
noncomputable section

theorem at_clip {I : Set ℝ} {W : ℝ → ℝ} (G : ℝ → ℝ → ℝ)
    (p : ℝ) (hw : ContinuousOn W I)
    (low : ∀ b ∈ I, 0 ≤ W b ∧ G b 0 ≤ p)
    (cont : ∀ x, ContinuousOn (fun b => G b x) I)
    (cv : ∀ b ∈ I, Continuous (G b))
    (inc : ∀ b ∈ I, StrictMonoOn (G b) (Icc 0 (W b))) :
    ∃ m : ℝ → ℝ, ContinuousOn m I ∧ ∀ b ∈ I,
      m b ∈ Icc 0 (W b) ∧ G b (m b) ≤ p ∧ (m b = W b ∨ G b (m b) = p) := by
  have ex (b : ℝ) : ∃ x, b ∈ I →
      x ∈ Icc 0 (W b) ∧ G b x ≤ p ∧ (x = W b ∨ G b x = p) := by
    by_cases hb : b ∈ I
    · obtain ⟨h1,h2⟩ := low b hb
      rcases le_total (G b (W b)) p with h|h
      · exact ⟨W b,fun _ => ⟨⟨h1,le_rfl⟩,h,Or.inl rfl⟩⟩
      obtain ⟨x,hx,eq⟩ := intermediate_value_Icc h1 (cv b hb).continuousOn
        (show p ∈ Icc _ _ from ⟨h2,h⟩)
      exact ⟨x,fun _ => ⟨hx,eq.le,Or.inr eq⟩⟩
    · exact ⟨0,fun h => (hb h).elim⟩
  choose m hm using ex
  refine ⟨m,?_,hm⟩
  intro b hb
  obtain ⟨hm1,hm2,hm3⟩ := hm b hb
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases az : a < 0
    · filter_upwards [self_mem_nhdsWithin] with t ht using az.trans_le (hm t ht).1.1
    have aw := ha.trans_le hm1.2
    have ag := (inc b hb ⟨not_lt.mp az,aw.le⟩ hm1 ha).trans_le hm2
    filter_upwards [self_mem_nhdsWithin,(hw b hb).eventually (lt_mem_nhds aw),
      ((cont a) b hb).eventually (gt_mem_nhds ag)] with t ht htw htg
    change a < W t at htw
    change G t a < p at htg
    obtain ⟨mt,_,mt'⟩ := hm t ht
    rcases mt' with h|h
    · exact h.symm ▸ htw
    apply (inc t ht).lt_iff_lt ⟨not_lt.mp az,htw.le⟩ mt |>.mp
    exact htg.trans_eq h.symm
  · intro a ha
    rcases lt_or_ge (W b) a with wa|wa
    · filter_upwards [self_mem_nhdsWithin,(hw b hb).eventually (gt_mem_nhds wa)] with t ht h
      exact (hm t ht).1.2.trans_lt h
    have hz := hm1.1.trans ha.le
    have eq := hm3.resolve_left (ne_of_lt (ha.trans_le wa))
    have ag := eq.symm.trans_lt (inc b hb hm1 ⟨hz,wa⟩ ha)
    filter_upwards [self_mem_nhdsWithin,((cont a) b hb).eventually (lt_mem_nhds ag)] with t ht htg
    change p < G t a at htg
    obtain ⟨mt,hg,_⟩ := hm t ht
    rcases lt_or_ge (W t) a with h|h
    · exact mt.2.trans_lt h
    exact ((inc t ht).lt_iff_lt mt ⟨hz,h⟩).mp (hg.trans_lt htg)

def scale (w z ρ L b x : ℝ) :=
  (1-ρ+L*(Arc.mid w z b x-b))/(1-Critical.threshold w z b)

def top (w z ρ L b x : ℝ) :=
  scale w z ρ L b x * (1+Critical.threshold w z b)+ L*(Arc.right z b x-b)

open Rate Critical Obstruction
variable {w z T ρ L R : ℝ}
theorem denom (H : Window w z T) {b : ℝ} (hb : b ∈ Icc 0 T) :
    0 < 1 - threshold w z b := by
  linarith only [(delta_range H hb).2,hb.2,H.hT]

theorem left_cont (z : ℝ) {m : ℝ → ℝ} {I : Set ℝ} (hm : ContinuousOn m I) :
    ContinuousOn (fun b => Arc.left z b (m b)) I := by
  unfold Arc.left
  exact (continuous_arccos.comp_continuousOn
    (((continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).add hm)).div_const z

theorem right_cont (z : ℝ) {m : ℝ → ℝ} {I : Set ℝ} (hm : ContinuousOn m I) :
    ContinuousOn (fun b => Arc.right z b (m b)) I := by
  unfold Arc.right
  exact (continuous_arccos.comp_continuousOn
    (((continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).sub hm)).div_const z

theorem mid_cont (w z : ℝ) {m : ℝ → ℝ} {I : Set ℝ} (hm : ContinuousOn m I) :
    ContinuousOn (fun b => Arc.mid w z b (m b)) I := by
  unfold Arc.mid
  exact (continuous_arccos.comp_continuousOn
    ((continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn.sub
    (continuous_cos.comp_continuousOn (continuousOn_const.mul (left_cont z hm))))).div_const w

theorem scale_cont (H : Window w z T) (ρ L : ℝ) (ht : R ≤ T)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 R)) :
    ContinuousOn (fun b => scale w z ρ L b (m b)) (Icc 0 R) := by
  unfold scale
  have hi : Icc 0 R ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  exact (continuousOn_const.add (continuousOn_const.mul
    ((mid_cont w z hm).sub continuousOn_id))).div (continuousOn_const.sub ((delta_cont H).mono hi))
      (fun b hb => (denom H (hi hb)).ne')

theorem top_cont (H : Window w z T) (ρ L : ℝ) (ht : R ≤ T)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 R)) :
    ContinuousOn (fun b => top w z ρ L b (m b)) (Icc 0 R) := by
  unfold top
  exact ((scale_cont H ρ L ht hm).mul
    (continuousOn_const.add ((delta_cont H).mono (Icc_subset_Icc le_rfl ht)))).add
      (continuousOn_const.mul ((right_cont z hm).sub continuousOn_id))

theorem top_inner (w z ρ L b : ℝ) : Continuous (top w z ρ L b) := by
  unfold top scale Arc.mid Arc.left Arc.right
  fun_prop

theorem width_cont (z T : ℝ) : Continuous (Arc.width z T) := by
  unfold Arc.width
  fun_prop

#print axioms at_clip
end
end Solve
