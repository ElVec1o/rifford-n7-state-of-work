import LRSpectrumFull.Delta5.NdLe27

/-! `N_28 ≥ 2`, hence `N_d ≥ 2` for `4 ≤ d ≤ 28`. Speeds are `p / 140`. -/

set_option Elab.async false

namespace CoveringAtInfinity

/-- Numerators over 140 of the 28 speeds of the witness. -/
def q28 : List ℕ := [778, 884, 940, 1003, 1070, 1140, 1216, 1296, 1374, 1462, 1633, 1658, 1739, 1852, 1978, 2105,
  2244, 2387, 2540, 2702, 2874, 3060, 3128, 3343, 3540, 3613, 3844, 4100]

lemma chkq28 : chk 30 140 (140 :: q28) [] 2000 1 30 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 9 is rejected. -/
lemma chkq28_control : chk 30 140 (140 :: 787 :: q28.tail) [] 2000 1 30 = false := by
  decide +kernel

theorem two_le_riffordN_28 : 2 ≤ riffordN 28 :=
  two_le_of_chk_den 28 30 140 (by decide) rfl q28 (by decide) (by decide) chkq28

/-- `N_d ≥ 2` for `4 ≤ d ≤ 28`. -/
theorem two_le_riffordN_le28 (d : ℕ) (h4 : 4 ≤ d) (h28 : d ≤ 28) : 2 ≤ riffordN d := by
  by_cases h27 : d ≤ 27
  · exact two_le_riffordN_le27 d h4 h27
  · obtain rfl : d = 28 := by omega
    exact two_le_riffordN_28

end CoveringAtInfinity

#print axioms CoveringAtInfinity.two_le_riffordN_28
#print axioms CoveringAtInfinity.chkq28_control
#print axioms CoveringAtInfinity.two_le_riffordN_le28
