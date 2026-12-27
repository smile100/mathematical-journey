import Threshold
open Set Filter Topology
namespace LastZero

/-- Whenever one of three continuous alternatives is active, the last
point of the first branch also belongs to one of the two others. -/
theorem start {s e P : ℝ → ℝ} {R T p : ℝ} (hR : 0 < R)
    (hs : ContinuousOn s (Icc 0 R)) (he : ContinuousOn e (Icc 0 R))
    (hp : ContinuousOn P (Icc 0 R)) (hz : e 0 < T) (hz' : P 0 < p)
    (hend : 0 < s R) (alt : ∀ b ∈ Icc 0 R, s b = 0 ∨ e b = T ∨ P b = p) :
    ∃ b0 ∈ Ioo 0 R, s b0 = 0 ∧ ∀ b ∈ Icc b0 R, e b = T ∨ P b = p := by
  let Z := {b | b ∈ Icc 0 R ∧ s b = 0}
  let D := {b | b ∈ Icc 0 R ∧ e b = T} ∪ {b | b ∈ Icc 0 R ∧ P b = p}
  have closed : IsClosed D := (isClosed_Icc.isClosed_eq he
    (continuousOn_const (c := T))).union (isClosed_Icc.isClosed_eq hp
      (continuousOn_const (c := p)))
  have next_zero (a : ℝ) (ha : 0 ≤ a) (ha' : a < R) (ne : e a ≠ T) (np : P a ≠ p) :
      ∃ b ∈ Z, a < b := by
    have hn : a ∈ Dᶜ := by
      rintro (⟨_,h⟩|⟨_,h⟩)
      · exact ne h
      · exact np h
    haveI : (𝓝[Ioo a R] a).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ha']
      exact nhdsWithin_Ioi_neBot le_rfl
    have ev : ∀ᶠ b in 𝓝[Ioo a R] a, b ∈ Dᶜ ∧ b ∈ Ioo a R :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (closed.isOpen_compl.mem_nhds hn)) self_mem_nhdsWithin
    obtain ⟨b,hd,hb⟩ := ev.exists
    have hi : b ∈ Icc 0 R := ⟨ha.trans hb.1.le,hb.2.le⟩
    refine ⟨b,⟨hi,?_⟩,hb.1⟩
    rcases alt b hi with h|h|h
    · exact h
    · exact False.elim (hd (Or.inl ⟨hi,h⟩))
    · exact False.elim (hd (Or.inr ⟨hi,h⟩))
  obtain ⟨b,hb,hpos⟩ := next_zero 0 le_rfl hR hz.ne hz'.ne
  have hc : IsClosed Z := isClosed_Icc.isClosed_eq hs (continuousOn_const (c := (0:ℝ)))
  have hk : IsCompact Z := isCompact_Icc.of_isClosed_subset hc (fun _ h => h.1)
  obtain ⟨x,hx,hm⟩ := hk.exists_isGreatest ⟨b,hb⟩
  have h0 : 0 < x := hpos.trans_le (hm hb)
  have hxR : x < R := lt_of_le_of_ne hx.1.2 (fun h => hend.ne (h ▸ hx.2.symm))
  refine ⟨x,⟨h0,hxR⟩,hx.2,?_⟩
  intro y hy
  rcases hy.1.eq_or_lt with rfl|hlt
  · by_contra! h
    obtain ⟨c,hc',hg⟩ := next_zero _ h0.le hxR h.1 h.2
    exact not_le.mpr hg (hm hc')
  · have hy' : y ∈ Icc 0 R := ⟨h0.le.trans hy.1,hy.2⟩
    exact (alt y hy').resolve_left (fun h => not_le.mpr hlt (hm ⟨hy',h⟩))

#print axioms start
end LastZero
