import Threshold

/-!
Monotonicity of guaranteed separation for the *driven centre* only.
The zero extension is in time remaining, so the physical command is
delayed to the final t units of the larger observation window.
-/
namespace Rate
open Real Set MeasureTheory Obstruction Convolution
noncomputable section
variable {t T w z ρ ρ' L L' : ℝ} {f u : ℝ → ℝ}

def delay (t : ℝ) (u : ℝ → ℝ) := (Ioc 0 t).indicator u

theorem delay_legal (hu : legal t u) (T : ℝ) : legal T (delay t u) := by
  constructor
  · exact intervalIntegrable_iff.mpr
      ((hu.1.1.integrable_indicator measurableSet_Ioc).integrableOn)
  intro r _
  unfold delay
  by_cases h : r ∈ Ioc 0 t
  · rw [indicator_of_mem h]
    exact hu.2 r (Ioc_subset_Icc_self h)
  norm_num [h]

theorem delay_drive (w : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) (f u : ℝ → ℝ) :
    drive w T f (delay t u) = drive w t f u := by
  have eq : (fun r => G w r * (f r * delay t u r)) =
      (Ioc 0 t).indicator (fun r => G w r * (f r * u r)) := by
    funext r
    unfold delay
    by_cases h : r ∈ Ioc 0 t <;> simp [h]
  have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl htT
  unfold drive D
  rw [eq, intervalIntegral.integral_of_le (ht.trans htT), intervalIntegral.integral_of_le ht,
      MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr sub]

theorem Law.restrict_relax (hf : Law T ρ L f) (htT : t ≤ T) (hr : ρ ≤ ρ') (hl : L ≤ L') :
    Law t ρ' L' f := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl htT
  exact ⟨fun x hx => (hf.band x (sub hx)).trans hr,
    fun x hx y hy => (hf.rate x (sub hx) y (sub hy)).trans
      (mul_le_mul_of_nonneg_right hl (abs_nonneg _))⟩

theorem levels_inclusion (w z : ℝ) (ht : 0 ≤ t) (htT : t ≤ T)
    (hr : ρ ≤ ρ') (hl : L ≤ L') : levels w z t ρ' L' ⊆ levels w z T ρ L := by
  rintro m ⟨v,hv,hsep⟩
  refine ⟨delay t v,delay_legal hv T,?_⟩
  intro f g hf hg
  rw [delay_drive w ht htT,delay_drive z ht htT]
  exact hsep f g (hf.restrict_relax htT hr hl) (hg.restrict_relax htT hr hl)

theorem value_inclusion (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (ht : 0 ≤ t) (htT : t ≤ T) (hr : ρ ≤ ρ') (hl : L ≤ L') :
    value w z t ρ' L' ≤ value w z T ρ L :=
  csSup_le ⟨_,zero_level w z t ρ' L'⟩ fun _ hm =>
    le_csSup (bounded H hρ hL) (levels_inclusion w z ht htT hr hl hm)

theorem horizon (h : Window w z t) (H : Window w z T) (htT : t ≤ T)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    value w z t ρ L ≤ value w z T ρ L :=
  value_inclusion H hρ hL h.ht.le htT le_rfl le_rfl

theorem uncertainty_antitone (H : Window w z T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hr : ρ ≤ ρ') (hl : L ≤ L') :
    value w z T ρ' L' ≤ value w z T ρ L :=
  value_inclusion H hρ hL H.ht.le le_rfl hr hl

#print axioms delay_legal
#print axioms delay_drive
#print axioms Law.restrict_relax
#print axioms levels_inclusion
#print axioms value_inclusion
#print axioms horizon
#print axioms uncertainty_antitone
end
end Rate
