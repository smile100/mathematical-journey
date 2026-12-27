import Profile
import Boundary

/- Below the amplitude boundary, one continuous input of one sign suffices
   for every admissible Lipschitz gain, with a common positive margin. -/
namespace Rate
open Real Set MeasureTheory Obstruction Convolution
noncomputable section

theorem amplitude {w z T ρ L : ℝ} (H : Window w z T) (hr : 0 ≤ ρ)
    (hL : 0 ≤ L) (ha : ρ < Critical.threshold w z T) : success w z T ρ L := by
  have hp := add_pos (pos w T H.hw (H.hwz.le.trans H.hz) H.ht H.hT)
    (pos z T (H.hw.trans H.hwz) H.hz H.ht H.hT)
  obtain ⟨u,hu,hn,_,hs,_⟩ := Critical.pulse w z T ρ T H.hw H.hwz H.hz H.ht H.hT H.ht
    ((lt_div_iff₀ hp).mp ha)
  let v : ℝ → ℝ := fun r => u r / 2
  have hv : Continuous v := hu.div_const 2
  have vv (r : ℝ) : 0 ≤ v r := div_nonneg (hn r).1 (by norm_num)
  have hi : IntervalIntegrable v volume 0 T := hv.intervalIntegrable _ _
  have legalv : legal T v := by
    refine ⟨hi,fun r _ => ?_⟩
    rw [abs_of_nonneg (vv r)]
    dsimp only [v]
    linarith only [(hn r).2]
  have halfD (x : ℝ) : D x T v = D x T u / 2 := by
    unfold D v
    simp only [← mul_div_assoc,intervalIntegral.integral_div]
  have margin : 0 < (1-ρ)*D w T v - (1+ρ)*D z T v := by
    rw [halfD,halfD]
    have aux := mul_le_mul_of_nonneg_left (add_le_add (le_abs_self (D w T u))
      (le_abs_self (D z T u))) hr
    linarith only [aux,hs]
  refine ⟨v,_,margin,legalv,?_⟩
  intro f g hf hg
  have hfi := hf.continuous hL
  have hgi := hg.continuous hL
  rw [← uIcc_of_le H.ht.le] at hfi hgi
  have a := (Boundary.compare w T (1-ρ) f v H.hw (H.hwz.le.trans H.hz) H.ht H.hT
    hi vv (hi.continuousOn_mul hfi)).1 (fun r e => by linarith only [(abs_le.mp (hf.band r e)).1])
  have b := (Boundary.compare z T (1+ρ) g v (H.hw.trans H.hwz) H.hz H.ht H.hT
    hi vv (hi.continuousOn_mul hgi)).2 (fun r e => by linarith only [(abs_le.mp (hg.band r e)).2])
  exact sub_le_sub a b

#print axioms amplitude
end
end Rate
