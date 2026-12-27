import Realize
import Counter

/-!
Main results. pulse s b runs in remaining time. In physical time
it is positive until T-b, negative until T-s, then zero (a.e.).
The maximizing coordinate need not be unique.
-/
namespace Optimal
open Set Real Rate Critical Obstruction Arc MeasureTheory Saddle Solve
noncomputable section
variable {w z T ρ L b x s : ℝ}

def wins (w z T ρ L s b : ℝ) :=
  legal T (pulse s b) ∧ ∀ f g, Law T ρ L f → Law T ρ L g →
    value w z T ρ L ≤ drive w T f (pulse s b) - drive z T g (pulse s b)

def domain (w z T ρ : ℝ) := {b | b ∈ Icc (0:ℝ) T ∧ threshold w z b ≤ ρ}

/-- The bounded monotone inner equation fixes a unique width, not an
independent optimization variable. -/
def size (w z T ρ L b : ℝ) :=
  sSup {x | x ∈ Icc 0 (width z T b) ∧ top w z ρ L b x ≤ 1+ρ}

def score (w z T ρ L b : ℝ) :=
  let x := size w z T ρ L b
  Formula.score w z T ρ L (left z b x) b (mid w z b x) (right z b x)

theorem inner (H : Window w z T) (hL : 0 ≤ L) (hb : b ∈ domain w z T ρ) :
    chosen w z T ρ L b (size w z T ρ L b) := by
  obtain ⟨x,hx,_⟩ := choose_iff H hL hb.1 hb.2
  rw [size,(largest H hL hb.1 hx).csSup_eq]
  exact hx

theorem dominates (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hb : b ∈ domain w z T ρ) :
    score w z T ρ L b ≤ value w z T ρ L ∧
    (score w z T ρ L b = value w z T ρ L →
      wins w z T ρ L (left z b (size w z T ρ L b)) b) := by
  obtain ⟨hs,hsb,hbc,hce,he,hx,hy⟩ := Arc.spec H hb.1 (inner H hL hb).1.1
  refine ⟨Envelope.raw H hρ hL hs hsb hbc (hce.trans he) (hbc.trans hce) he hx hy,?_⟩
  intro heq
  refine ⟨legal_pulse _ _ _,?_⟩
  rw [← heq]
  exact Envelope.lower H hρ hL hs hsb hbc (hce.trans he) (hbc.trans hce) he hx hy

/-- Global exact one-variable formula in all regimes. -/
theorem scalar (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L) :
    IsGreatest (score w z T ρ L '' domain w z T ρ) (value w z T ρ L) := by
  constructor
  · obtain ⟨b,x,bt,hd,hx,heq⟩ := realize H hρ hr hL
    refine ⟨b,⟨bt,hd⟩,?_⟩
    simp only [score,size,(largest H hL bt hx).csSup_eq]
    exact heq.1.symm
  · rintro _ ⟨b,hb,rfl⟩
    exact (dominates H hρ hL hb).1

/-- A legal signed optimizer exists with at most one reversal followed by rest. -/
theorem one_switch (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hL : 0 ≤ L) :
    ∃ s b, 0 ≤ s ∧ s ≤ b ∧ b ≤ T ∧ wins w z T ρ L s b := by
  obtain ⟨b,hb,hb'⟩ := (scalar H hρ hr hL).1
  obtain ⟨hs,hsb,_⟩ := Arc.spec H hb.1 (inner H hL hb).1.1
  exact ⟨_,b,hs,hsb,hb.1.2,(dominates H hρ hL hb).2 hb'⟩

def balancedScore (w z T ρ L s : ℝ) :=
  Formula.score w z T ρ L s (Mass.b z T s T) (Mass.c w z T s T) T

/-- In the large-amplitude region there is no inner equation at all.
Choose only the stop, and the switch is the high-frequency weighted median. -/
theorem stop_only (H : Window w z T) (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hL : 0 ≤ L) (ha : threshold w z T ≤ ρ) :
    IsGreatest (balancedScore w z T ρ L '' Icc 0 T) (value w z T ρ L) ∧
    ∀ s ∈ Icc 0 T, balancedScore w z T ρ L s = value w z T ρ L →
       wins w z T ρ L s (Mass.b z T s T) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨b,x,bt,_,hx,heq⟩ := realize H hρ hr hL
    obtain ⟨hs,hsb,_⟩ := Arc.spec H bt hx.1.1
    refine ⟨_,⟨hs,hsb.trans bt.2⟩,?_⟩
    obtain ⟨et,be,ce⟩ := heq.2 ha
    unfold balancedScore
    have hh := heq.1
    generalize left z b x = s at be ce hh ⊢
    rw [et,ce,be] at hh
    exact hh.symm
  · rintro _ ⟨s,hs,rfl⟩
    exact Envelope.bound H hρ hL hs
  · intro s hs hv
    obtain ⟨hb,hc,ht,_,hy,hx⟩ := Mass.spec H hs.1 hs.2 le_rfl
    refine ⟨legal_pulse _ _ _,?_⟩
    rw [← hv]
    exact Envelope.lower H hρ hL hs.1 hb hc ht (hc.trans ht) le_rfl hx hy

#print axioms inner
#print axioms dominates
#print axioms scalar
#print axioms one_switch
#print axioms stop_only
end
end Optimal
