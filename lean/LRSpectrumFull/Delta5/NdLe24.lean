import LRSpectrumFull.Delta5.NdLe22

/-! `N_23 ≥ 2` and `N_24 ≥ 2`, hence `N_d ≥ 2` for `4 ≤ d ≤ 24`. Speeds are `p / 92` and
`p / 96`. -/

set_option Elab.async false

namespace CoveringAtInfinity

/-- Numerators over 92 of the 23 speeds of the witness. -/
def q23 : List ℕ := [493, 568, 602, 672, 753, 807, 869, 917, 931, 982, 1036, 1059, 1096, 1172,
  1265, 1358, 1434, 1542, 1663, 1783, 1930, 2090, 2247]

lemma chkq23 : chk 25 92 (92 :: q23) [] 2000 1 25 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 9 is rejected. -/
lemma chkq23_control : chk 25 92 (92 :: 502 :: q23.tail) [] 2000 1 25 = false := by
  decide +kernel

theorem two_le_riffordN_23 : 2 ≤ riffordN 23 :=
  two_le_of_chk_den 23 25 92 (by decide) rfl q23 (by decide) (by decide) chkq23

/-- Numerators over 96 of the 24 speeds of the witness. -/
def q24 : List ℕ := [591, 620, 664, 701, 757, 809, 857, 916, 957, 1020, 1085, 1157, 1252, 1335,
  1418, 1482, 1580, 1682, 1799, 1942, 2077, 2201, 2346, 2413]

lemma chkq24 : chk 26 96 (96 :: q24) [] 2000 1 26 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 9 is rejected. -/
lemma chkq24_control : chk 26 96 (96 :: 600 :: q24.tail) [] 2000 1 26 = false := by
  decide +kernel

theorem two_le_riffordN_24 : 2 ≤ riffordN 24 :=
  two_le_of_chk_den 24 26 96 (by decide) rfl q24 (by decide) (by decide) chkq24

/-- `N_d ≥ 2` for `4 ≤ d ≤ 24`. -/
theorem two_le_riffordN_le24 (d : ℕ) (h4 : 4 ≤ d) (h24 : d ≤ 24) : 2 ≤ riffordN d := by
  by_cases h22 : d ≤ 22
  · exact two_le_riffordN_le22 d h4 h22
  · have h23 : 23 ≤ d := by omega
    interval_cases d
    · exact two_le_riffordN_23
    · exact two_le_riffordN_24

end CoveringAtInfinity

#print axioms CoveringAtInfinity.two_le_riffordN_23
#print axioms CoveringAtInfinity.two_le_riffordN_24
#print axioms CoveringAtInfinity.chkq23_control
#print axioms CoveringAtInfinity.chkq24_control
#print axioms CoveringAtInfinity.two_le_riffordN_le24
