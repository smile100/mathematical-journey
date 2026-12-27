import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Bounds on frequency differences of the response to a unit impulse.
   We apply derivative comparison on three intervals, ending with [u,v]. -/
namespace Kernel
open Real Set
noncomputable section

private theorem increment_le {x y : ℝ} (hxy : x ≤ y) (f f' g g' : ℝ → ℝ)
    (hf : ∀ z ∈ Icc x y, HasDerivAt f (f' z) z)
    (hg : ∀ z ∈ Icc x y, HasDerivAt g (g' z) z)
    (hle : ∀ z ∈ Icc x y, f' z ≤ g' z) :
    f y - f x ≤ g y - g x := by
  have hd (z : ℝ) (hz : z ∈ Icc x y) := (hg z hz).sub (hf z hz)
  have hmono : MonotoneOn (fun z => g z - f z) (Icc x y) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (f' := fun z => g' z - f' z)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => sub_nonneg.mpr (hle z (interior_subset hz)))
  have h := hmono (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  dsimp only at h
  linarith only [h]

theorem cubic_sin (x : ℝ) (hx : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => t - t^3/6) (1-z^2/2) z := by
    convert (hasDerivAt_id' z).sub ((hasDerivAt_pow 3 z).div_const 6) using 1
    norm_num
    ring
  have h := increment_le hx _ _ sin cos fd (fun z _ => Real.hasDerivAt_sin z)
    (fun _ _ => Real.one_sub_sq_div_two_le_cos)
  simpa using h

theorem aux_bounds (x : ℝ) (hx : 0 ≤ x) :
    x^3/3 - x^5/30 ≤ sin x - x*cos x ∧ sin x - x*cos x ≤ x^3/3 := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => t^3/3 - t^5/30) (z*(z-z^3/6)) z := by
    convert ((hasDerivAt_pow 3 z).div_const 3).sub ((hasDerivAt_pow 5 z).div_const 30) using 1
    norm_num
    ring
  have gd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => sin t - t*cos t) (z*sin z) z := by
    convert (Real.hasDerivAt_sin z).sub ((hasDerivAt_id' z).mul (Real.hasDerivAt_cos z)) using 1
    ring
  have kd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => t^3/3) (z*z) z := by
    convert ((hasDerivAt_pow 3 z).div_const 3) using 1
    norm_num
    ring
  have lo := increment_le hx _ _ _ _ fd gd
    (fun z hz => mul_le_mul_of_nonneg_left (cubic_sin z hz.1) hz.1)
  have hi := increment_le hx _ _ _ _ gd kd
    (fun _ hz => mul_le_mul_of_nonneg_left (Real.sin_le hz.1) hz.1)
  simpa using And.intro lo hi

theorem aux_short (x : ℝ) (hx : 0 ≤ x) (hmax : x ≤ 4/5) :
    (117/125)*(x^3/3) ≤ sin x - x*cos x ∧ sin x - x*cos x ≤ x^3/3 := by
  obtain ⟨lo,hi⟩ := aux_bounds x hx
  refine ⟨le_trans ?_ lo,hi⟩
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hmax 2) (pow_nonneg hx 3)
  linarith only [h]

theorem secant (u v r : ℝ) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1)
    (hr : 0 ≤ r) (hmax : r ≤ 4/5) :
    (117/125)*(r^3/6)*(v^2-u^2) ≤ sin (u*r)/u - sin (v*r)/v ∧
    sin (u*r)/u - sin (v*r)/v ≤ (r^3/6)*(v^2-u^2) := by
  have fd (c x : ℝ) (_ : x ∈ Icc u v) :
      HasDerivAt (fun z => c*z^2) (c*(2*x)) x := by
    convert (hasDerivAt_pow 2 x).const_mul c using 1
    norm_num
  have gd (x : ℝ) (hx : x ∈ Icc u v) :
      HasDerivAt (fun z => -(sin (z*r)/z)) ((sin (x*r)-x*r*cos (x*r))/x^2) x := by
    convert ((((hasDerivAt_id' x).mul_const r).sin).div
      (hasDerivAt_id' x) (hu.trans_le hx.1).ne').neg using 1
    ring
  have bd (x : ℝ) (hx : x ∈ Icc u v) :
      (117/125)*(r^3/6)*(2*x) ≤ (sin (x*r)-x*r*cos (x*r))/x^2 ∧
      (sin (x*r)-x*r*cos (x*r))/x^2 ≤ (r^3/6)*(2*x) := by
    have hp := hu.trans_le hx.1
    have hlim := (mul_le_mul_of_nonneg_right (hx.2.trans hv) hr).trans
      (by simpa using hmax : 1*r ≤ 4/5)
    obtain ⟨l,h⟩ := aux_short (x*r) (mul_nonneg hp.le hr) hlim
    rw [le_div_iff₀ (pow_pos hp 2),div_le_iff₀ (pow_pos hp 2)]
    constructor <;> linarith only [l,h]
  have lo := increment_le huv _ _ _ _ (fd ((117/125)*(r^3/6))) gd (fun z hz => (bd z hz).1)
  have hi := increment_le huv _ _ _ _ gd (fd (r^3/6)) (fun z hz => (bd z hz).2)
  constructor <;> linarith only [lo,hi]

#print axioms cubic_sin
#print axioms aux_bounds
#print axioms secant
end
end Kernel
