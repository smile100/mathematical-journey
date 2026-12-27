import NoiseShell

/-!
Compactness for fixed commands, including the closed end of the noise floor.
Work in the pointwise product topology. A finite net upgrades convergence of
admissible gains to uniform convergence on the time window.
-/
namespace Attain
open Real Set MeasureTheory Floor Rate Unequal Noise NoiseShell Filter Obstruction Convolution
open scoped Topology
noncomputable section
variable {ρ L e T w z : ℝ} {u : ℝ → ℝ}

def box (T ρ L : ℝ) : Set (ℝ → ℝ) :=
  {f | ∀ x, f x ∈ Icc (1-ρ) (1+ρ)} ∩
    (⋂ x ∈ Icc 0 T, ⋂ y ∈ Icc 0 T, {f | |f x - f y| ≤ L*|x-y|})

theorem compact (T ρ L : ℝ) : IsCompact (box T ρ L) := by
  unfold box
  refine IsCompact.inter_right ?_ ?_
  · exact isCompact_pi_infinite (s := fun _ : ℝ => Icc (1-ρ) (1+ρ)) (fun _ => isCompact_Icc)
  · refine isClosed_biInter fun x _ => isClosed_biInter fun y _ => ?_
    exact isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const

theorem law {f : ℝ → ℝ} (hf : f ∈ box T ρ L) : Law T ρ L f := by
  constructor
  · intro x _
    obtain ⟨a,b⟩ := hf.1 x
    rw [abs_le]; constructor <;> linarith
  · intro x hx y hy
    exact mem_iInter₂.mp (mem_iInter₂.mp hf.2 x hx) y hy

def clip (T : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ := if r ∈ Icc 0 T then f r else 1

theorem clipped (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : Law T ρ L f) : clip T f ∈ box T ρ L := by
  constructor
  · intro x
    by_cases hx : x ∈ Icc 0 T
    · obtain ⟨a,b⟩ := abs_le.mp (hf.band x hx)
      rw [clip,if_pos hx]
      constructor <;> linarith
    · rw [clip,if_neg hx]
      constructor <;> linarith
  · refine mem_iInter₂.mpr fun x hx => mem_iInter₂.mpr fun y hy => ?_
    simp only [mem_setOf_eq,clip,if_pos hx,if_pos hy]
    exact hf.rate x hx y hy

theorem drive_clip (ht : 0 ≤ T) (w : ℝ) (f u : ℝ → ℝ) :
    drive w T (clip T f) u = drive w T f u := by
  unfold drive D
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro x hx
  simp only [clip,if_pos hx]

private theorem close {f : ℝ → ℝ} (hf : f ∈ box T ρ L) (hL : 0 ≤ L) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ g in 𝓝[box T ρ L] f, ∀ x ∈ Icc 0 T, |g x - f x| ≤ a := by
  let δ := a / (3*(L+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall : L*δ ≤ a/3 := by
    dsimp [δ]
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨s,hs,hfin,hcover⟩ := (isCompact_Icc (a := 0) (b := T)).finite_cover_balls hd
  have near : ∀ᶠ g in 𝓝[box T ρ L] f, ∀ y ∈ s, dist (g y) (f y) < a/3 := by
    refine (eventually_all_finite hfin).mpr fun y _ => ?_
    have h : ContinuousWithinAt (fun g : ℝ → ℝ => g y) (box T ρ L) f :=
      (continuous_apply y).continuousWithinAt
    exact Metric.tendsto_nhds.mp h _ (by positivity)
  filter_upwards [near,self_mem_nhdsWithin] with g hg hg' x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcover hx)
  rw [Metric.mem_ball,Real.dist_eq] at hxy
  have hy' := hg y hy
  rw [Real.dist_eq] at hy'
  have ht := (mul_le_mul_of_nonneg_left hxy.le hL).trans hsmall
  obtain ⟨a₁,a₂⟩ := abs_le.mp (((law hf).rate x hx y (hs hy)).trans ht)
  obtain ⟨b₁,b₂⟩ := abs_le.mp (((law hg').rate x hx y (hs hy)).trans ht)
  obtain ⟨c₁,c₂⟩ := abs_le.mp hy'.le
  rw [abs_le]
  constructor <;> linarith only [a₁,a₂,b₁,b₂,c₁,c₂]

theorem continuous_drive (hw : 0 < w) (ht : 0 < T) (ht' : T ≤ 4/5)
    (hL : 0 ≤ L) (hu : legal T u) :
    ContinuousOn (fun f => drive w T f u) (box T ρ L) := by
  intro f hf
  apply Metric.tendsto_nhds.mpr
  intro a ha
  filter_upwards [close hf hL a ha,self_mem_nhdsWithin] with g hg hg'
  rw [Real.dist_eq,← field_integral w w ht hL (law hg') (law hf) u hu.1,← Real.norm_eq_abs]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := a) ?_) ?_
  · rw [uIoc_of_le ht.le]
    intro r hr
    have h := Ioc_subset_Icc_self hr
    have b : |G w r| ≤ 1 := by
      unfold G
      rw [abs_div,abs_of_pos hw,div_le_iff₀ hw,one_mul]
      refine (Real.abs_sin_le_abs (x := w*r)).trans ?_
      rw [abs_of_nonneg (mul_nonneg hw.le h.1)]
      exact mul_le_of_le_one_right hw.le (by linarith only [h.2,ht'])
    rw [Real.norm_eq_abs,Rate.field,← mul_sub,abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul b (hg r h) (abs_nonneg _) zero_le_one)
      (hu.2 r h) (abs_nonneg _) (by positivity)).trans (by linarith)
  · rw [sub_zero,abs_of_pos ht]
    exact mul_lt_of_lt_one_right ha (by linarith)

theorem minimum (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hu : legal T u) :
    ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧ ∀ i j, Law T ρ L i → Law T ρ L j →
      |drive w T f u - drive z T g u| ≤ |drive w T i u - drive z T j u| := by
  have one : Law T ρ L (fun _ => 1) :=
    ⟨fun _ _ => by simpa using hρ,fun _ _ _ _ => by
      simp only [sub_self,abs_zero]; exact mul_nonneg hL (abs_nonneg _)⟩
  have ne : (box T ρ L).Nonempty := ⟨_,clipped hρ one⟩
  have c := compact T ρ L
  have cw := continuous_drive (ρ := ρ) H.hw H.ht H.hT hL hu
  have cz := continuous_drive (ρ := ρ) (H.hw.trans H.hwz) H.ht H.hT hL hu
  have ct : ContinuousOn (fun p : (ℝ → ℝ) × (ℝ → ℝ) =>
      |drive w T p.1 u - drive z T p.2 u|) (box T ρ L ×ˢ box T ρ L) :=
    ((cw.comp continuous_fst.continuousOn (fun _ h => h.1)).sub
      (cz.comp continuous_snd.continuousOn (fun _ h => h.2))).abs
  obtain ⟨⟨f,g⟩,hfg,hm⟩ := (c.prod c).exists_isMinOn (ne.prod ne) ct
  refine ⟨f,g,law hfg.1,law hfg.2,?_⟩
  intro i j hi hj
  rw [← drive_clip H.ht.le w i u,← drive_clip H.ht.le z j u]
  exact @hm (clip T i,clip T j) ⟨clipped hρ hi,clipped hρ hj⟩

theorem at_value (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hu : legal T u) :
    ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧
      |drive w T f u - drive z T g u| ≤ value w z T ρ L := by
  obtain ⟨f,g,hf,hg,hm⟩ := minimum H hρ hL hu
  exact ⟨f,g,hf,hg,le_csSup (Rate.bounded H hρ hL) ⟨u,hu,hm⟩⟩

theorem impossible (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hv : value low high 0.8 ρ L ≤ R*e) (hu : legal 0.8 u) :
    ∃ f g, Law 0.8 ρ L f ∧ Law 0.8 ρ L g ∧
      ambiguous B 1 C 1 (drive low 0.8 f u) (drive high 0.8 g u) e 0 0 p q := by
  obtain ⟨f,g,hf,hg,h⟩ := at_value Physical.window hρ hL hu
  exact ⟨f,g,hf,hg,(Noise.exact _ _ he).mpr (h.trans hv)⟩

theorem separates_iff (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    (∃ u, legal 0.8 u ∧ separates ρ L e u) ↔ R*e < value low high 0.8 ρ L := by
  refine ⟨?_,fun h => Noise.possible he hρ hL h⟩
  rintro ⟨u,hu,hs⟩
  by_contra! hv
  obtain ⟨f,g,hf,hg,h⟩ := impossible he hρ hL hv hu
  exact hs _ _ hf hg h

theorem all_frame_floor (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hv : value low high 0.8 ρ L ≤ R*e) (hu : legal 0.8 u) :
    ∃ f g x y, Law 0.8 ρ L f ∧ Law 0.8 ρ L g ∧ x ≤ y ∧
      noisySeen low (drive low 0.8 f u) e x y ∧
      noisySeen high (drive high 0.8 g u) e x y ∧
      ∀ estimate : ℝ → ℝ → ℝ,
        0.0525 ≤ max |estimate x y-low^2| |estimate x y-high^2| := by
  have hv' : value low high 0.8 ρ L ≤ R*min e 0.01 := by
    rcases le_total e 0.01 with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      exact (value_small hL hρ).le
  obtain ⟨f,g,hf,hg,x,y,hxy,hx,hy⟩ :=
    Attain.impossible (le_min he (by norm_num)) hρ hL hv' hu
  obtain ⟨hl,hlt,_,l,t⟩ := frequencies
  refine ⟨f,g,x,y,hf,hg,hxy,NoiseShell.lift hl (by linarith only [l]) hx,
    NoiseShell.lift (hl.trans hlt) t.le hy,?_⟩
  intro est
  rw [l,t]
  exact Obstruction.accuracy_floor _

private theorem relax {d x y : ℝ} (hw : 0 < w) (hw' : w^2 ≤ 0.605)
    (h : noisySeen w d e x y) : seen (Floor.coeff w) 1 d e 0 0 p q x y := by
  have hs := (Obstruction.prefix_bound w hw hw').2.2.2
  have hb : coefB w 0.8 1.6 = Floor.coeff w := by
    unfold coefB Floor.coeff Alias.coeff
    rw [show w*1.6 = 2*(w*0.8) by ring, Real.sin_two_mul, div_eq_iff hs.ne']
    ring
  have hj : coefJ w 0.8 1.6 = 1 := by
    unfold coefJ
    rw [show (1.6:ℝ)-0.8 = 0.8 by norm_num, div_self hs.ne']
  have aux : ∀ a b c, noisyTrack w d e a b c → track (Floor.coeff w) 1 d e a b c := by
    rintro a b c ⟨X,v,_,_,h₁,h₂,h₃⟩
    have hp := physical w 0.8 1.6 0 d e a b c hw.ne' hs.ne'
    simp only [hb,hj,mul_zero,sub_zero,add_zero] at hp
    exact hp.mpr ⟨X,v,h₁,h₂,h₃⟩
  obtain ⟨i,j,h₁,h₂⟩ := h
  refine ⟨i,j,?_⟩
  simp only [zero_add,zero_sub]
  exact ⟨aux _ _ _ h₁,aux _ _ _ h₂⟩

/-- Closed noise balls and the annulus-constrained physical system,
including coincidence exactly at the threshold. -/
theorem physical_iff (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    (∃ u, legal 0.8 u ∧ ∀ f g x y, Law 0.8 ρ L f → Law 0.8 ρ L g → x ≤ y →
       noisySeen low (drive low 0.8 f u) e x y →
       ¬ noisySeen high (drive high 0.8 g u) e x y) ↔ R*e < value low high 0.8 ρ L := by
  constructor
  · rintro ⟨u,hu,hs⟩
    by_contra! hv
    obtain ⟨f,g,x,y,hf,hg,hxy,hx,hy,_⟩ := Attain.all_frame_floor he hρ hL hv hu
    exact hs f g x y hf hg hxy hx hy
  · intro h
    obtain ⟨u,hu,hs⟩ := Noise.possible he hρ hL h
    obtain ⟨hl,hlt,_,l,t⟩ := frequencies
    refine ⟨u,hu,?_⟩
    intro f g x y hf hg hxy hx hy
    exact hs _ _ hf hg ⟨x,y,hxy,relax hl (by linarith only [l]) hx,
      relax (hl.trans hlt) t.le hy⟩

#print axioms minimum
#print axioms at_value
#print axioms separates_iff
#print axioms all_frame_floor
#print axioms physical_iff
end
end Attain
