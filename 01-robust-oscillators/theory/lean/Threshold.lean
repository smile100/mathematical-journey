import Amp
import Lower
import Upper
namespace Rate
open Real Set MeasureTheory Obstruction Convolution Critical
noncomputable section
variable {w z T ρ L : ℝ}

/-- A level is a uniform absolute drive separation, achievable before either gain is known. -/
def levels (w z T ρ L : ℝ) : Set ℝ :=
  {m | ∃ u, legal T u ∧ ∀ f g, Law T ρ L f → Law T ρ L g →
    m ≤ |drive w T f u - drive z T g u|}

def value (w z T ρ L : ℝ) := sSup (levels w z T ρ L)

theorem zero_level (w z T ρ L : ℝ) : 0 ∈ levels w z T ρ L :=
  ⟨fun _ => 0,⟨intervalIntegrable_const,fun _ _ => by norm_num⟩,fun _ _ _ _ => abs_nonneg _⟩

theorem bounded (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    BddAbove (levels w z T ρ L) := by
  have one : Law T ρ L (fun _ => 1) :=
    ⟨fun _ _ => by simpa using hρ,fun _ _ _ _ => by
      simp only [sub_self,abs_zero]; exact mul_nonneg hL (abs_nonneg _)⟩
  refine ⟨(z^2-w^2)*0.5*T^4/24,?_⟩
  rintro a ⟨u,hu,ha⟩
  apply le_trans (ha _ _ one one)
  simp only [drive,one_mul]
  exact bounded_difference w z T 0.5 u H.hw H.hwz.le H.hz H.ht.le H.hT hu.1 hu.2

theorem good (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L)
    (hh : ¬hidden w z T ρ L) : success w z T ρ L := by
  rcases lt_or_ge ρ (threshold w z T) with hl|ha
  · exact amplitude H hρ hL hl
  have he := sub_pos.mpr (lt_of_not_ge (fun h => hh ⟨ha,h⟩))
  obtain ⟨u,hu,hm⟩ := lower H hr ha hL he
  have ht := H.ht
  exact ⟨u,_,by positivity,hu,hm⟩

theorem equal_all (H : Window w z T) (hL : 0 ≤ L) (h : mask w z T ρ L) :
    ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧ ∀ u : ℝ → ℝ, IntervalIntegrable u volume 0 T →
      drive w T f u = drive z T g u := by
  obtain ⟨f,g,hf,hg,hfg⟩ := h
  refine ⟨f,g,hf,hg,?_⟩
  intro u hu
  apply sub_eq_zero.mp
  rw [← field_integral w z H.ht hL hf hg u hu]
  calc
    _ = ∫ _r in (0:ℝ)..T, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le H.ht.le]
      intro r hr
      simp only [hfg r hr,zero_mul]
    _ = 0 := by simp

theorem dichotomy (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L) :
    (hidden w z T ρ L ↔ mask w z T ρ L) ∧
    (¬hidden w z T ρ L ↔ success w z T ρ L) ∧
    (hidden w z T ρ L ↔ ∀ u, legal T u → ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧
      drive w T f u = drive z T g u) := by
  have excl (h : success w z T ρ L)
      (h' : ∀ u, legal T u → ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧
        drive w T f u = drive z T g u) : False := by
    obtain ⟨u,m,hm,hu,sep⟩ := h
    obtain ⟨f,g,hf,hg,e⟩ := h' u hu
    linarith only [hm,e,sep f g hf hg]
  have weak (h : mask w z T ρ L) :
      ∀ u, legal T u → ∃ f g, Law T ρ L f ∧ Law T ρ L g ∧ drive w T f u = drive z T g u := by
    obtain ⟨f,g,hf,hg,he⟩ := equal_all H hL h
    exact fun u hu => ⟨f,g,hf,hg,he u hu.1⟩
  have s := good H hρ hr hL
  have m := masking H hr (L:=L)
  exact ⟨⟨m,fun h => Classical.byContradiction fun ht => excl (s ht) (weak h)⟩,
    ⟨s,fun h ht => excl h (weak (m ht))⟩,
    ⟨fun h => weak (m h),fun h => Classical.byContradiction fun ht => excl (s ht) h⟩⟩

theorem value_zero (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L) :
    value w z T ρ L = 0 ↔ hidden w z T ρ L := by
  have hb := bounded H hρ hL
  have hn := zero_level w z T ρ L
  constructor
  · intro hv
    by_contra h
    obtain ⟨u,m,hm,hu,hg⟩ := good H hρ hr hL h
    have hmem : m ∈ levels w z T ρ L :=
      ⟨u,hu,fun f g hf hg' => (hg f g hf hg').trans (le_abs_self _)⟩
    exact (not_le.mpr hm ((le_csSup hb hmem).trans hv.le))
  intro h
  refine le_antisymm (csSup_le ⟨_,hn⟩ ?_) (le_csSup hb hn)
  rintro a ⟨u,hu,hg⟩
  obtain ⟨f,g,hf,hg',he⟩ := (dichotomy H hρ hr hL).2.2.mp h u hu
  simpa only [he,sub_self,abs_zero] using hg f g hf hg'

theorem cubic (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (ha : threshold w z T ≤ ρ)
    (hL : 0 ≤ L) (he : 0 < cutoff w z T ρ - L)
    (ht : 2*(cutoff w z T ρ - L)/(factor w z T ρ * ((z^2-w^2)/200)) < T) :
    T^3/48000 * (cutoff w z T ρ - L)^3 ≤ value w z T ρ L ∧
    value w z T ρ L ≤ 4/(factor w z T ρ * ((z^2-w^2)/200))^2 * (cutoff w z T ρ - L)^3 := by
  obtain ⟨u,hu,hl⟩ := lower H hr ha hL he
  obtain ⟨f,g,hf,hg,hupp⟩ := upper H hr ha hL he ht
  constructor
  · exact le_csSup (bounded H hρ hL) ⟨u,hu,fun i j hi hj => (hl i j hi hj).trans (le_abs_self _)⟩
  · apply csSup_le ⟨_,zero_level w z T ρ L⟩
    rintro a ⟨v,hv,hgu⟩
    exact (hgu f g hf hg).trans (hupp v hv)

#print axioms bounded
#print axioms good
#print axioms equal_all
#print axioms dichotomy
#print axioms value_zero
#print axioms cubic
end
end Rate
