import Threshold
import Physical

/-!
Noise budget for the two fixed candidate squared frequencies 0.5, 0.605.
The two initial reports are the zero-centred pairs with half-gaps Floor.p and
Floor.q. A uniform margin means a command remains valid at a larger error
radius. It does not presume the optimal separation supremum is attained.
-/
namespace Noise
open Real Set MeasureTheory Floor Rate Unequal
noncomputable section
variable {ρ L e : ℝ} {u : ℝ → ℝ}

def R : ℝ := 2+B+C+1+1

theorem R_pos : 0 < R := by
  obtain ⟨_,_,hb,hc⟩ := prefix_data
  unfold R
  linarith only [hb,hc]

theorem exact (a b : ℝ) (he : 0 ≤ e) :
    ambiguous B 1 C 1 a b e 0 0 p q ↔ |a-b| ≤ R*e := by
  obtain ⟨_,_,hb,hc⟩ := prefix_data
  have hg : gap4 B 1 C 1 p q = 0 := by
    refine le_antisymm gap ?_
    unfold gap4
    exact le_min (le_min (abs_nonneg _) (abs_nonneg _)) (le_min (abs_nonneg _) (abs_nonneg _))
  rw [exact_pair4 _ _ _ _ _ _ _ _ _ _ _ hb zero_le_one hc zero_le_one he,hg]
  simp only [R,mul_zero,sub_zero,zero_add,add_zero]

def separates (ρ L e : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ f g, Law 0.8 ρ L f → Law 0.8 ρ L g →
    ¬ ambiguous B 1 C 1 (drive low 0.8 f u) (drive high 0.8 g u) e 0 0 p q

def uniform (ρ L e : ℝ) : Prop :=
  ∃ u : ℝ → ℝ, legal 0.8 u ∧ ∃ e' : ℝ, e < e' ∧ separates ρ L e' u

theorem uniform_iff (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (he : 0 ≤ e) :
    uniform ρ L e ↔ R*e < value low high 0.8 ρ L := by
  constructor
  · rintro ⟨u,hu,e',hee',hs⟩
    have hmem : R*e' ∈ levels low high 0.8 ρ L := by
      refine ⟨u,hu,?_⟩
      intro f g hf hg
      exact le_of_not_ge (fun h => hs f g hf hg ((exact _ _ (he.trans hee'.le)).mpr h))
    exact (mul_lt_mul_of_pos_left hee' R_pos).trans_le
      (le_csSup (bounded Physical.window hρ hL) hmem)
  intro hv
  have hm : ∃ m ∈ levels low high 0.8 ρ L, R*e < m := by
    by_contra hs
    apply not_le_of_gt hv
    apply csSup_le ⟨_,zero_level low high 0.8 ρ L⟩
    intro a ha
    exact le_of_not_gt (fun hg => hs ⟨a,ha,hg⟩)
  obtain ⟨m,⟨u,hu,hm⟩,hlt⟩ := hm
  obtain ⟨a,hlo,hhi⟩ := exists_between hlt
  have hat : e < a/R := (lt_div_iff₀ R_pos).mpr (by rwa [mul_comm])
  refine ⟨u,hu,a/R,hat,?_⟩
  intro f g hf hg
  rw [exact _ _ (he.trans hat.le),not_le,mul_div_cancel₀ _ R_pos.ne']
  exact hhi.trans_le (hm f g hf hg)

theorem possible (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hv : R*e < value low high 0.8 ρ L) :
    ∃ u, legal 0.8 u ∧ ∀ f g, Law 0.8 ρ L f → Law 0.8 ρ L g →
      ¬ ambiguous B 1 C 1 (drive low 0.8 f u) (drive high 0.8 g u) e 0 0 p q := by
  obtain ⟨u,hu,e',hee',hs⟩ := (uniform_iff hρ hL he).mpr hv
  refine ⟨u,hu,?_⟩
  intro f g hf hg ha
  exact hs f g hf hg ((exact _ _ (he.trans hee'.le)).mpr
    (((exact _ _ he).mp ha).trans (mul_le_mul_of_nonneg_left hee'.le R_pos.le)))

theorem bad_pair (hρ : 0 ≤ ρ) (hL : 0 ≤ L) {m : ℝ}
    (hv : value low high 0.8 ρ L < m) (hu : legal 0.8 u) :
    ∃ f g, Law 0.8 ρ L f ∧ Law 0.8 ρ L g ∧
      |drive low 0.8 f u - drive high 0.8 g u| < m := by
  by_contra hn
  apply not_le_of_gt hv
  apply le_csSup (bounded Physical.window hρ hL)
  refine ⟨u,hu,?_⟩
  intro f g hf hg
  exact le_of_not_gt (fun h => hn ⟨f,g,hf,hg,h⟩)

theorem impossible (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hv : value low high 0.8 ρ L < R*e) (hu : legal 0.8 u) :
    ∃ f g, Law 0.8 ρ L f ∧ Law 0.8 ρ L g ∧
      ambiguous B 1 C 1 (drive low 0.8 f u) (drive high 0.8 g u) e 0 0 p q := by
  obtain ⟨f,g,hf,hg,h⟩ := bad_pair hρ hL hv hu
  exact ⟨f,g,hf,hg,(exact _ _ he).mpr h.le⟩

private theorem translate_track {w x y z : ℝ} (h : Alias.shellTrack w 0 x y z) (d : ℝ) :
    Alias.shellTrack w d x y (z+d) := by
  obtain ⟨v,hl,hu,ha,hb⟩ := h
  rw [add_zero] at hb
  exact ⟨v,hl,hu,ha,congrArg (fun a => a+d) hb⟩

private theorem translate {w x y : ℝ} (h : shellSeen w 0 x y) (d : ℝ) :
    shellSeen w d (x+d) (y+d) := by
  obtain ⟨i,j,hi,hj⟩ := h
  exact ⟨i,j,translate_track hi d,translate_track hj d⟩

-- The free trajectories are chosen before the command. Each hypothesis
-- uses the same scalar readout error for its two terminal positions.
theorem terminal_floor (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hv : value low high 0.8 ρ L < 2*e) :
    ∃ x y, x ≤ y ∧ shellSeen low 0 x y ∧ shellSeen high 0 x y ∧
      ∀ u : ℝ → ℝ, legal 0.8 u →
        ∃ f g d, Law 0.8 ρ L f ∧ Law 0.8 ρ L g ∧ x+d ≤ y+d ∧
          shellSeen low (drive low 0.8 f u) (x+drive low 0.8 f u) (y+drive low 0.8 f u) ∧
          shellSeen high (drive high 0.8 g u) (x+drive high 0.8 g u) (y+drive high 0.8 g u) ∧
          |drive low 0.8 f u - d| ≤ e ∧ |drive high 0.8 g u - d| ≤ e ∧
          ∀ estimate : ℝ → ℝ → ℝ,
            0.0525 ≤ max |estimate (x+d) (y+d)-low^2| |estimate (x+d) (y+d)-high^2| := by
  obtain ⟨x,y,hxy,hx,hy⟩ := Physical.unforced
  refine ⟨x,y,hxy,hx,hy,?_⟩
  intro v hv'
  obtain ⟨f,g,hf,hg,h⟩ := bad_pair hρ hL hv hv'
  obtain ⟨d,hd,hd'⟩ := (meet _ _ e e he he).mpr
    (show |drive low 0.8 f v - drive high 0.8 g v| ≤ e+e by linarith only [h])
  refine ⟨f,g,d,hf,hg,add_le_add_right hxy _,translate hx _,translate hy _,hd,hd',?_⟩
  intro est
  obtain ⟨_,_,_,l,t⟩ := frequencies
  rw [l,t]
  exact Obstruction.accuracy_floor _

#print axioms exact
#print axioms uniform_iff
#print axioms possible
#print axioms impossible
#print axioms terminal_floor

end
end Noise
