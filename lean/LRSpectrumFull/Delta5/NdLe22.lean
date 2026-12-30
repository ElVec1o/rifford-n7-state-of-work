import LRSpectrumFull.Delta5.NdLe21

/-! `N_22 ≥ 2`, hence `N_d ≥ 2` for `4 ≤ d ≤ 22`. Speeds are `p / 88`. -/

set_option Elab.async false

namespace CoveringAtInfinity

/-- Numerators over 88 of the 22 speeds of the witness. -/
def q22 : List ℕ := [506, 567, 619, 653, 667, 733, 790, 834, 899, 959, 1065, 1154, 1173, 1210,
  1292, 1375, 1404, 1503, 1632, 1744, 1894, 2043]

lemma chkq22 : chk 24 88 (88 :: q22) [] 2000 1 24 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 9 is rejected. -/
lemma chkq22_control : chk 24 88 (88 :: 515 :: q22.tail) [] 2000 1 24 = false := by
  decide +kernel

theorem two_le_riffordN_22 : 2 ≤ riffordN 22 :=
  two_le_of_chk_den 22 24 88 (by decide) rfl q22 (by decide) (by decide) chkq22

/-- `N_d ≥ 2` for `4 ≤ d ≤ 22`. -/
theorem two_le_riffordN_le22 (d : ℕ) (h4 : 4 ≤ d) (h22 : d ≤ 22) : 2 ≤ riffordN d := by
  by_cases h21 : d ≤ 21
  · exact two_le_riffordN_le21 d h4 h21
  · obtain rfl : d = 22 := by omega
    exact two_le_riffordN_22

end CoveringAtInfinity

#print axioms CoveringAtInfinity.two_le_riffordN_22
#print axioms CoveringAtInfinity.chkq22_control
#print axioms CoveringAtInfinity.two_le_riffordN_le22
