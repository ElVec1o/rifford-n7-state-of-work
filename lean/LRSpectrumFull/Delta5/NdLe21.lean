import LRSpectrumFull.Delta5.NdLe19

/-! `N_20 ≥ 2` and `N_21 ≥ 2`, hence `N_d ≥ 2` for `4 ≤ d ≤ 21`. Speeds are `p / 100000`. -/

set_option Elab.async false

namespace CoveringAtInfinity

def w20 : List ℕ := [356654, 546548, 619580, 669312, 747252, 790673, 848140, 911841, 978949, 1156594, 1198934, 1212943, 1288247, 1404961, 1524805, 1630566, 1763438, 1896654, 2068420, 2163723]

lemma chkw20 : chk 22 100000 (100000 :: w20) [] 2000 1 22 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 100 is rejected. -/
lemma chkw20_control : chk 22 100000 (100000 :: 356754 :: w20.tail) [] 2000 1 22 = false := by
  decide +kernel

theorem two_le_riffordN_20 : 2 ≤ riffordN 20 :=
  two_le_of_chk 20 22 rfl w20 (by decide) (by decide) chkw20

def w21 : List ℕ := [353134, 550360, 619616, 670785, 747140, 789814, 850431, 910948, 977150, 1066125, 1154169, 1199406, 1286571, 1402725, 1519644, 1622705, 1756954, 1893713, 2064640, 2172076, 2215826]

lemma chkw21 : chk 23 100000 (100000 :: w21) [] 2000 1 23 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 100 is rejected. -/
lemma chkw21_control : chk 23 100000 (100000 :: 353234 :: w21.tail) [] 2000 1 23 = false := by
  decide +kernel

theorem two_le_riffordN_21 : 2 ≤ riffordN 21 :=
  two_le_of_chk 21 23 rfl w21 (by decide) (by decide) chkw21

/-- `N_d ≥ 2` for `4 ≤ d ≤ 21`. -/
theorem two_le_riffordN_le21 (d : ℕ) (h4 : 4 ≤ d) (h21 : d ≤ 21) : 2 ≤ riffordN d := by
  by_cases h19 : d ≤ 19
  · exact two_le_riffordN_le19 d h4 h19
  · have h20 : 20 ≤ d := by omega
    interval_cases d
    · exact two_le_riffordN_20
    · exact two_le_riffordN_21

end CoveringAtInfinity

#print axioms CoveringAtInfinity.two_le_riffordN_20
#print axioms CoveringAtInfinity.two_le_riffordN_21
#print axioms CoveringAtInfinity.chkw20_control
#print axioms CoveringAtInfinity.chkw21_control
#print axioms CoveringAtInfinity.two_le_riffordN_le21
