import Physical
/-!
Certified decimal enclosures. Endpoints are rational numerals. Repeated
derivative comparisons bound sine and cosine without floating point.
-/
namespace Numeric
open Real Set Floor Rate Obstruction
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

private theorem cos4 (x : ℝ) (hx : 0 ≤ x) :
    cos x ≤ 1 - x^2/2 + x^4/24 := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => 1 - t^2/2 + t^4/24) (-(z - z^3/6)) z := by
    convert ((((hasDerivAt_pow 2 z).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 z).div_const 24)) using 1
    norm_num
    ring
  have h := increment_le hx cos (fun t => -sin t) _ _ (fun z _ => hasDerivAt_cos z) fd
    (fun z hz => neg_le_neg (Kernel.cubic_sin z hz.1))
  simp at h
  linarith only [h]

private theorem sin5 (x : ℝ) (hx : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^5/120 := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => t - t^3/6 + t^5/120) (1 - z^2/2 + z^4/24) z := by
    convert (((hasDerivAt_id' z).sub ((hasDerivAt_pow 3 z).div_const 6)).add
      ((hasDerivAt_pow 5 z).div_const 120)) using 1
    norm_num
    ring
  have h := increment_le hx sin cos _ _ (fun z _ => hasDerivAt_sin z) fd
    (fun z hz => cos4 z hz.1)
  simp at h
  linarith only [h]

private theorem cos6 (x : ℝ) (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ cos x := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => 1 - t^2/2 + t^4/24 - t^6/720) (-(z - z^3/6 + z^5/120)) z := by
    convert (((((hasDerivAt_pow 2 z).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 z).div_const 24)).sub
      ((hasDerivAt_pow 6 z).div_const 720)) using 1
    norm_num
    ring
  have h := increment_le hx _ _ cos (fun t => -sin t) fd (fun z _ => hasDerivAt_cos z)
    (fun z hz => neg_le_neg (sin5 z hz.1))
  simp at h
  linarith only [h]

private theorem sin7 (x : ℝ) (hx : 0 ≤ x) :
    x - x^3/6 + x^5/120 - x^7/5040 ≤ sin x := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => t - t^3/6 + t^5/120 - t^7/5040) (1 - z^2/2 + z^4/24 - z^6/720) z := by
    convert ((((hasDerivAt_id' z).sub ((hasDerivAt_pow 3 z).div_const 6)).add
      ((hasDerivAt_pow 5 z).div_const 120)).sub
      ((hasDerivAt_pow 7 z).div_const 5040)) using 1
    norm_num
    ring
  have h := increment_le hx _ _ sin cos fd (fun z _ => hasDerivAt_sin z)
    (fun z hz => cos6 z hz.1)
  simp at h
  linarith only [h]

private theorem cos8 (x : ℝ) (hx : 0 ≤ x) :
    cos x ≤ 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => 1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320) (-(z - z^3/6 + z^5/120 - z^7/5040)) z := by
    convert ((((((hasDerivAt_pow 2 z).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 z).div_const 24)).sub
      ((hasDerivAt_pow 6 z).div_const 720)).add
      ((hasDerivAt_pow 8 z).div_const 40320)) using 1
    norm_num
    ring
  have h := increment_le hx cos (fun t => -sin t) _ _ (fun z _ => hasDerivAt_cos z) fd
    (fun z hz => neg_le_neg (sin7 z hz.1))
  simp at h
  linarith only [h]

private theorem sin9 (x : ℝ) (hx : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880) (1 - z^2/2 + z^4/24 - z^6/720 + z^8/40320) z := by
    convert (((((hasDerivAt_id' z).sub ((hasDerivAt_pow 3 z).div_const 6)).add
      ((hasDerivAt_pow 5 z).div_const 120)).sub
      ((hasDerivAt_pow 7 z).div_const 5040)).add
      ((hasDerivAt_pow 9 z).div_const 362880)) using 1
    norm_num
    ring
  have h := increment_le hx sin cos _ _ (fun z _ => hasDerivAt_sin z) fd
    (fun z hz => cos8 z hz.1)
  simp at h
  linarith only [h]

private theorem cos10 (x : ℝ) (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 ≤ cos x := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => 1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320 - t^10/3628800) (-(z - z^3/6 + z^5/120 - z^7/5040 + z^9/362880)) z := by
    convert (((((((hasDerivAt_pow 2 z).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 z).div_const 24)).sub
      ((hasDerivAt_pow 6 z).div_const 720)).add
      ((hasDerivAt_pow 8 z).div_const 40320)).sub
      ((hasDerivAt_pow 10 z).div_const 3628800)) using 1
    norm_num
    ring
  have h := increment_le hx _ _ cos (fun t => -sin t) fd (fun z _ => hasDerivAt_cos z)
    (fun z hz => neg_le_neg (sin9 z hz.1))
  simp at h
  linarith only [h]

private theorem sin11 (x : ℝ) (hx : 0 ≤ x) :
    x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 ≤ sin x := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880 - t^11/39916800) (1 - z^2/2 + z^4/24 - z^6/720 + z^8/40320 - z^10/3628800) z := by
    convert ((((((hasDerivAt_id' z).sub ((hasDerivAt_pow 3 z).div_const 6)).add
      ((hasDerivAt_pow 5 z).div_const 120)).sub
      ((hasDerivAt_pow 7 z).div_const 5040)).add
      ((hasDerivAt_pow 9 z).div_const 362880)).sub
      ((hasDerivAt_pow 11 z).div_const 39916800)) using 1
    norm_num
    ring
  have h := increment_le hx _ _ sin cos fd (fun z _ => hasDerivAt_sin z)
    (fun z hz => cos10 z hz.1)
  simp at h
  linarith only [h]

private theorem cos12 (x : ℝ) (hx : 0 ≤ x) :
    cos x ≤ 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => 1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320 - t^10/3628800 + t^12/479001600) (-(z - z^3/6 + z^5/120 - z^7/5040 + z^9/362880 - z^11/39916800)) z := by
    convert ((((((((hasDerivAt_pow 2 z).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 z).div_const 24)).sub
      ((hasDerivAt_pow 6 z).div_const 720)).add
      ((hasDerivAt_pow 8 z).div_const 40320)).sub
      ((hasDerivAt_pow 10 z).div_const 3628800)).add
      ((hasDerivAt_pow 12 z).div_const 479001600)) using 1
    norm_num
    ring
  have h := increment_le hx cos (fun t => -sin t) _ _ (fun z _ => hasDerivAt_cos z) fd
    (fun z hz => neg_le_neg (sin11 z hz.1))
  simp at h
  linarith only [h]

private theorem sin13 (x : ℝ) (hx : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880 - t^11/39916800 + t^13/6227020800) (1 - z^2/2 + z^4/24 - z^6/720 + z^8/40320 - z^10/3628800 + z^12/479001600) z := by
    convert (((((((hasDerivAt_id' z).sub ((hasDerivAt_pow 3 z).div_const 6)).add
      ((hasDerivAt_pow 5 z).div_const 120)).sub
      ((hasDerivAt_pow 7 z).div_const 5040)).add
      ((hasDerivAt_pow 9 z).div_const 362880)).sub
      ((hasDerivAt_pow 11 z).div_const 39916800)).add
      ((hasDerivAt_pow 13 z).div_const 6227020800)) using 1
    norm_num
    ring
  have h := increment_le hx sin cos _ _ (fun z _ => hasDerivAt_sin z) fd
    (fun z hz => cos12 z hz.1)
  simp at h
  linarith only [h]

private theorem cos14 (x : ℝ) (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 ≤ cos x := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => 1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320 - t^10/3628800 + t^12/479001600 - t^14/87178291200) (-(z - z^3/6 + z^5/120 - z^7/5040 + z^9/362880 - z^11/39916800 + z^13/6227020800)) z := by
    convert (((((((((hasDerivAt_pow 2 z).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 z).div_const 24)).sub
      ((hasDerivAt_pow 6 z).div_const 720)).add
      ((hasDerivAt_pow 8 z).div_const 40320)).sub
      ((hasDerivAt_pow 10 z).div_const 3628800)).add
      ((hasDerivAt_pow 12 z).div_const 479001600)).sub
      ((hasDerivAt_pow 14 z).div_const 87178291200)) using 1
    norm_num
    ring
  have h := increment_le hx _ _ cos (fun t => -sin t) fd (fun z _ => hasDerivAt_cos z)
    (fun z hz => neg_le_neg (sin13 z hz.1))
  simp at h
  linarith only [h]

private theorem sin15 (x : ℝ) (hx : 0 ≤ x) :
    x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000 ≤ sin x := by
  have fd (z : ℝ) (_ : z ∈ Icc 0 x) :
      HasDerivAt (fun t => t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880 - t^11/39916800 + t^13/6227020800 - t^15/1307674368000) (1 - z^2/2 + z^4/24 - z^6/720 + z^8/40320 - z^10/3628800 + z^12/479001600 - z^14/87178291200) z := by
    convert ((((((((hasDerivAt_id' z).sub ((hasDerivAt_pow 3 z).div_const 6)).add
      ((hasDerivAt_pow 5 z).div_const 120)).sub
      ((hasDerivAt_pow 7 z).div_const 5040)).add
      ((hasDerivAt_pow 9 z).div_const 362880)).sub
      ((hasDerivAt_pow 11 z).div_const 39916800)).add
      ((hasDerivAt_pow 13 z).div_const 6227020800)).sub
      ((hasDerivAt_pow 15 z).div_const 1307674368000)) using 1
    norm_num
    ring
  have h := increment_le hx _ _ sin cos fd (fun z _ => hasDerivAt_sin z)
    (fun z hz => cos14 z hz.1)
  simp at h
  linarith only [h]


-- The four polynomials in t = w² allow rational evaluation without
-- approximating either square root.
private def s13 (t : ℝ) :=
    0.8 - t*0.8^3/6 + t^2*0.8^5/120 - t^3*0.8^7/5040 +
    t^4*0.8^9/362880 - t^5*0.8^11/39916800 + t^6*0.8^13/6227020800
private def s15 (t : ℝ) := s13 t - t^7*0.8^15/1307674368000
private def c12 (t : ℝ) :=
    1 - t*0.8^2/2 + t^2*0.8^4/24 - t^3*0.8^6/720 +
    t^4*0.8^8/40320 - t^5*0.8^10/3628800 + t^6*0.8^12/479001600
private def c14 (t : ℝ) := c12 t - t^7*0.8^14/87178291200

private theorem evaluate (w : ℝ) (hw : 0 < w) :
    s15 (w^2) ≤ G w 0.8 ∧ G w 0.8 ≤ s13 (w^2) ∧
    c14 (w^2) ≤ cos (w*0.8) ∧ cos (w*0.8) ≤ c12 (w^2) := by
  have h := mul_nonneg hw.le (by norm_num : (0:ℝ) ≤ 0.8)
  unfold G
  rw [le_div_iff₀ hw, div_le_iff₀ hw]
  refine ⟨?_,?_,?_,?_⟩
  · refine le_trans ?_ (sin15 _ h)
    unfold s15 s13
    exact le_of_eq (by ring)
  · refine le_trans (sin13 _ h) ?_
    unfold s13
    exact le_of_eq (by ring)
  · refine le_trans ?_ (cos14 _ h)
    unfold c14 c12
    exact le_of_eq (by ring)
  · refine le_trans (cos12 _ h) ?_
    unfold c12
    exact le_of_eq (by ring)

private theorem eval_low :
    0.75801082177980 ≤ G low 0.8 ∧ G low 0.8 ≤ 0.75801082177981 ∧
    0.84422141469661 ≤ cos (low*0.8) ∧ cos (low*0.8) ≤ 0.84422141469663 := by
  obtain ⟨hw,_,_,hl,_⟩ := frequencies
  have h := evaluate low hw
  rw [hl] at h
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨le_trans ?_ a,b.trans ?_,le_trans ?_ c,d.trans ?_⟩ <;> norm_num [s15,s13,c14,c12]

private theorem eval_high :
    0.74936366061202 ≤ G high 0.8 ∧ G high 0.8 ≤ 0.74936366061203 ∧
    0.81256675603501 ≤ cos (high*0.8) ∧ cos (high*0.8) ≤ 0.81256675603503 := by
  obtain ⟨hw,hwz,_,_,hz⟩ := frequencies
  have h := evaluate high (hw.trans hwz)
  rw [hz] at h
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨le_trans ?_ a,b.trans ?_,le_trans ?_ c,d.trans ?_⟩ <;> norm_num [s15,s13,c14,c12]

theorem threshold_bound :
    0.0057365712825 < Critical.threshold low high 0.8 ∧
    Critical.threshold low high 0.8 < 0.0057365712827 := by
  obtain ⟨a,b,_⟩ := eval_low
  obtain ⟨c,d,_⟩ := eval_high
  have h : 0 < G low 0.8 + G high 0.8 := by linarith only [a,c]
  unfold Critical.threshold
  rw [lt_div_iff₀ h,div_lt_iff₀ h]
  constructor <;> linarith only [a,b,c,d]

private theorem ratio_rewrite (x y a b : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ((1-0.02)/(1-(x-y)/(x+y)))*(-2*(b*x-y*a)/(x+y)^2) =
    0.98*(a*y-b*x)/(y*(x+y)) := by
  have hp := add_pos hx hy
  have hD : 0 < 1-(x-y)/(x+y) := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  field_simp
  ring

theorem cutoff_bound :
    0.0144838673507 < cutoff low high 0.8 0.02 ∧
    cutoff low high 0.8 0.02 < 0.0144838673510 := by
  obtain ⟨xl,xu,al,au⟩ := eval_low
  obtain ⟨yl,yu,bl,bu⟩ := eval_high
  have xp : 0 < G low 0.8 := by linarith only [xl]
  have yp : 0 < G high 0.8 := by linarith only [yl]
  have ap : 0 < cos (low*0.8) := by linarith only [al]
  have bp : 0 < cos (high*0.8) := by linarith only [bl]
  have hp := mul_pos yp (add_pos xp yp)
  unfold cutoff factor Critical.threshold Rate.slope Critical.wronskian
  rw [ratio_rewrite _ _ _ _ xp yp,lt_div_iff₀ hp,div_lt_iff₀ hp]
  have a := mul_le_mul al yl (by norm_num) ap.le
  have b := mul_le_mul bu xu xp.le (by norm_num)
  have c := mul_le_mul au yu yp.le (by norm_num)
  have d := mul_le_mul bl xl (by norm_num) bp.le
  have l := mul_le_mul yl (add_le_add xl yl) (by norm_num) yp.le
  have u := mul_le_mul yu (add_le_add xu yu) (add_pos xp yp).le (by norm_num)
  constructor
  · linarith only [a,b,u]
  · linarith only [c,d,l]

#print axioms threshold_bound
#print axioms cutoff_bound
end
end Numeric
