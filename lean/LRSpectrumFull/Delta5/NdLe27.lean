import LRSpectrumFull.Delta5.NdLe24

/-! `N_25 ≥ 2`, `N_26 ≥ 2`, `N_27 ≥ 2`, hence `N_d ≥ 2` for `4 ≤ d ≤ 27`. Speeds are `p / 100`,
`p / 104` and `p / 135`. -/

set_option Elab.async false

namespace CoveringAtInfinity

/-- Numerators over 100 of the 25 speeds of the witness. -/
def q25 : List ℕ := [568, 756, 835, 898, 963, 987, 1031, 1056, 1091, 1167, 1218, 1305, 1379, 1423, 1482, 1592, 1706,
  1782, 1870, 2011, 2157, 2206, 2359, 2540, 2663]

lemma chkq25 : chk 27 100 (100 :: q25) [] 2000 1 27 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 9 is rejected. -/
lemma chkq25_control : chk 27 100 (100 :: 577 :: q25.tail) [] 2000 1 27 = false := by
  decide +kernel

theorem two_le_riffordN_25 : 2 ≤ riffordN 25 :=
  two_le_of_chk_den 25 27 100 (by decide) rfl q25 (by decide) (by decide) chkq25

/-- Numerators over 104 of the 26 speeds of the witness. -/
def q26 : List ℕ := [608, 654, 696, 741, 794, 842, 941, 1001, 1066, 1136, 1190, 1285, 1370, 1456, 1552, 1655, 1763,
  1790, 1908, 2030, 2168, 2304, 2468, 2635, 2698, 2871]

lemma chkq26 : chk 28 104 (104 :: q26) [] 2000 1 28 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 9 is rejected. -/
lemma chkq26_control : chk 28 104 (104 :: 617 :: q26.tail) [] 2000 1 28 = false := by
  decide +kernel

theorem two_le_riffordN_26 : 2 ≤ riffordN 26 :=
  two_le_of_chk_den 26 28 104 (by decide) rfl q26 (by decide) (by decide) chkq26

/-- Numerators over 135 of the 27 speeds of the witness. -/
def q27 : List ℕ := [565, 873, 1247, 1293, 1383, 1479, 1524, 1580, 1632, 1765, 1821, 1883, 1951, 2008, 2109, 2138,
  2234, 2325, 2386, 2519, 2696, 2888, 3076, 3288, 3396, 3627, 3833]

lemma chkq27 : chk 29 135 (135 :: q27) [] 2000 1 29 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 9 is rejected. -/
lemma chkq27_control : chk 29 135 (135 :: 574 :: q27.tail) [] 2000 1 29 = false := by
  decide +kernel

theorem two_le_riffordN_27 : 2 ≤ riffordN 27 :=
  two_le_of_chk_den 27 29 135 (by decide) rfl q27 (by decide) (by decide) chkq27

/-- `N_d ≥ 2` for `4 ≤ d ≤ 27`. -/
theorem two_le_riffordN_le27 (d : ℕ) (h4 : 4 ≤ d) (h27 : d ≤ 27) : 2 ≤ riffordN d := by
  by_cases h24 : d ≤ 24
  · exact two_le_riffordN_le24 d h4 h24
  · have h25 : 25 ≤ d := by omega
    interval_cases d
    · exact two_le_riffordN_25
    · exact two_le_riffordN_26
    · exact two_le_riffordN_27

end CoveringAtInfinity

#print axioms CoveringAtInfinity.two_le_riffordN_25
#print axioms CoveringAtInfinity.chkq25_control
#print axioms CoveringAtInfinity.two_le_riffordN_26
#print axioms CoveringAtInfinity.chkq26_control
#print axioms CoveringAtInfinity.two_le_riffordN_27
#print axioms CoveringAtInfinity.chkq27_control
#print axioms CoveringAtInfinity.two_le_riffordN_le27
