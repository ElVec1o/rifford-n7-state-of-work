import LRSpectrumFull.Delta5.NdLe28

/-! `N_29 ≥ 2`. Speeds are `p / 542`. -/

set_option Elab.async false

namespace CoveringAtInfinity

/-- Numerators over 542 of the 29 speeds of the witness. -/
def q29 : List ℕ := [3074, 3506, 3732, 3977, 4239, 4520, 4814, 5142, 5447, 5803, 6479, 6581, 6904, 7348, 7851,
  8355, 8911, 9475, 10083, 10724, 11409, 12142, 12424, 12793, 13278, 14062, 14352, 15259, 16270]

lemma chkq29 : chk 31 542 (542 :: q29) [] 2000 1 31 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 3 is rejected. -/
lemma chkq29_control : chk 31 542 (542 :: 3077 :: q29.tail) [] 2000 1 31 = false := by
  decide +kernel

theorem two_le_riffordN_29 : 2 ≤ riffordN 29 :=
  two_le_of_chk_den 29 31 542 (by decide) rfl q29 (by decide) (by decide) chkq29

end CoveringAtInfinity

#print axioms CoveringAtInfinity.two_le_riffordN_29
#print axioms CoveringAtInfinity.chkq29_control
