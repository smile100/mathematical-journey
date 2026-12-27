import Contact

/-! The coordinate x is a uniquely specified function of b. At L=0 use
the whole available width, even at a contact with the amplitude wall. -/
namespace Solve
open Set Real Rate Critical Obstruction Arc MeasureTheory
noncomputable section
variable {w z T ρ L R b x y : ℝ}

theorem choose_iff (H : Window w z T) (hL : 0 ≤ L) (hb : b ∈ Icc 0 T)
    (hd : threshold w z b ≤ ρ) :
    ∃! x, chosen w z T ρ L b x := by
  rcases hL.eq_or_lt with hl|hl
  · subst L
    have eq : top w z ρ 0 b (width z T b) = top w z ρ 0 b 0 := by simp [top,scale]
    exact ⟨width z T b,
      ⟨⟨⟨(edges H hb).1,le_rfl⟩,eq.trans_le ((top_zero H ρ 0 hb).2.1.mpr hd),
        Or.inl rfl⟩,fun _ => rfl⟩,fun _ h => h.2 rfl⟩
  obtain ⟨m,_,hm⟩ := branch H ρ hl hb.2 hd
  have ha := hm b ⟨hb.1,le_rfl⟩
  have aux (x y : ℝ) (hx : admissible w z T ρ L b x) (hy : admissible w z T ρ L b y) :
      y ≤ x := by
    rcases hx.2.2 with h|h
    · exact hy.1.2.trans_eq h.symm
    exact le_of_not_gt fun hlt =>
      (not_le.mpr (top_inc H ρ hl hb hx.1 hy.1 hlt)) (hy.2.1.trans h.ge)
  exact ⟨m b,⟨ha,fun h => (hl.ne' h).elim⟩,fun t h =>
    le_antisymm (aux _ _ ha h.1) (aux _ _ h.1 ha)⟩

theorem largest (H : Window w z T) (hL : 0 ≤ L) (hb : b ∈ Icc 0 T)
    (hx : chosen w z T ρ L b x) :
    IsGreatest {y | y ∈ Icc 0 (width z T b) ∧ top w z ρ L b y ≤ 1+ρ} x := by
  refine ⟨⟨hx.1.1,hx.1.2.1⟩,?_⟩
  intro y hy
  by_cases he : x = width z T b
  · exact hy.1.2.trans_eq he.symm
  have hm := hx.1.2.2.resolve_left he
  have hl := lt_of_le_of_ne hL (fun h => he (hx.2 h.symm))
  exact le_of_not_gt fun hlt =>
    (not_le.mpr (top_inc H ρ hl hb hx.1.1 hy.1 hlt)) (hy.2.trans hm.ge)

theorem zero_case (H : Window w z T) (hρ : 0 < ρ) (hr : ρ < 1)
    (hR : 0 < R) (ht : R ≤ T)
    (hd : threshold w z R ≤ ρ) (ha : R = T ∨ threshold w z R = ρ) :
    ∃ b x, root w z T ρ 0 b x := by
  let s := fun b => left z b (width z T b)
  let e := fun b => right z b (width z T b)
  let P := fun b => top w z ρ 0 b (width z T b)
  have sub : Icc 0 R ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  have sel (b : ℝ) (hb : b ∈ Icc 0 R) :
      chosen w z T ρ 0 b (width z T b) := by
    have hd' := (delta_mono H (sub hb) ⟨hR.le,ht⟩ hb.2).trans hd
    obtain ⟨x,hx,_⟩ := choose_iff H le_rfl (sub hb) hd'
    rwa [← hx.2 rfl]
  have eq (b : ℝ) : P b = top w z ρ 0 b 0 := by simp [P,top,scale]
  have target : ∃ b ∈ Ioc 0 R, s b = 0 ∧ (e b = T ∨ P b = 1+ρ) := by
    have al (b : ℝ) (hb : b ∈ Icc 0 R) : s b = 0 ∨ e b = T ∨ P b = 1+ρ :=
      (edges H (sub hb)).2.2.1.imp_right Or.inl
    have eb : e 0 < T := by
      unfold e
      rw [(width_zero H).1,(edges H ⟨le_rfl,H.ht.le⟩).2.2.2.2.2]
      exact H.ht
    have pb : P 0 < 1+ρ := by
      rw [eq]
      obtain ⟨_,le,eq'⟩ := top_zero H ρ 0 ⟨le_rfl,H.ht.le⟩
      have hz : threshold w z 0 = 0 := by simp [threshold,G]
      exact lt_of_le_of_ne (le.mpr (hz.le.trans hρ.le)) (fun h => hρ.ne (hz.symm.trans (eq'.mp h)))
    have nn : 0 ≤ s R := (Arc.spec H ⟨hR.le,ht⟩ (sel R ⟨hR.le,le_rfl⟩).1.1).1
    rcases nn.eq_or_lt with h|h
    · refine ⟨R,⟨hR,le_rfl⟩,h.symm,?_⟩
      rcases ha with h1|h1
      · left
        unfold e
        rw [h1,(width_zero H).2,(edges H ⟨H.ht.le,le_rfl⟩).2.2.2.2.2]
      exact Or.inr ((eq R).trans ((top_zero H ρ 0 ⟨hR.le,ht⟩).2.2.mpr h1))
    have hw := (width_cont z T).continuousOn (s := Icc 0 R)
    obtain ⟨b,hb,hs,hv⟩ := LastZero.start hR (left_cont z hw) (right_cont z hw)
      (top_cont H ρ 0 ht hw) eb pb h al
    exact ⟨b,⟨hb.1,hb.2.le⟩,hs,hv b ⟨le_rfl,hb.2.le⟩⟩
  obtain ⟨b,hb,hz,hcap⟩ := target
  have hb' : b ∈ Icc 0 R := ⟨hb.1.le,hb.2⟩
  have bt := sub hb'
  have hc := sel b hb'
  obtain ⟨hs,hsb,hbc,hce,he,hx,hy⟩ := Arc.spec H bt hc.1.1
  have hpos := scale_pos H hr (le_refl (0:ℝ)) bt hc.1.1
  change left z b (width z T b) = 0 at hz
  refine ⟨b,width z T b,bt,(delta_mono H bt ⟨hR.le,ht⟩ hb.2).trans hd,hc,
    hs,hz.trans_lt hb.1,hbc,hce,he,hx,hy,_,hpos,div_mul_cancel₀ _ (denom H bt).ne',
    ?_,?_,hc.1.2.1,fun h => hcap.resolve_left h.ne⟩
  · rw [zero_mul]
    exact mul_nonneg hpos.le (secant_bounds H hs hsb bt.2).1
  · intro h
    exact (h.ne' hz).elim

theorem radius (H : Window w z T) (hρ : 0 ≤ ρ) :
    ∃ R ∈ Icc 0 T, threshold w z R ≤ ρ ∧ (R = T ∨ threshold w z R = ρ) := by
  rcases le_total (threshold w z T) ρ with h|h
  · exact ⟨T,⟨H.ht.le,le_rfl⟩,h,Or.inl rfl⟩
  have d0 : threshold w z 0 = 0 := by simp [threshold,G]
  obtain ⟨R,hR,e⟩ := intermediate_value_Icc H.ht.le (delta_cont H)
    (show ρ ∈ Icc _ _ from ⟨d0.le.trans hρ,h⟩)
  exact ⟨R,hR,e.le,Or.inr e⟩

#print axioms choose_iff
#print axioms largest
#print axioms zero_case
#print axioms radius
end
end Solve
