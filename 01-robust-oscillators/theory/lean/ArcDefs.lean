import Mass
namespace Arc
open Real Set MeasureTheory Obstruction Rate
noncomputable section

/-!
A half mass x in cosine coordinates.  The two endpoints either side of b
balance the high-frequency kernel.  A shorter right interval ending at
mid balances the low-frequency kernel. The endpoint maps are ordered.
-/

def width (z T b : ℝ) := min (1-cos (z*b)) (cos (z*b)-cos (z*T))
def left (z b x : ℝ) := arccos (cos (z*b)+x)/z
def right (z b x : ℝ) := arccos (cos (z*b)-x)/z
def mid (w z b x : ℝ) := arccos (2*cos (w*b)-cos (w*left z b x))/w

end
end Arc
