import LRSpectrumFull.Delta5.NdLe28

/-! `N_30 ≥ 2`. Speeds are `p / 150`. -/

set_option Elab.async false

namespace CoveringAtInfinity

/-- Numerators over 150 of the 30 speeds of the witness. -/
def q30 : List ℕ := [509, 952, 1065, 1123, 1252, 1322, 1394, 1472, 1556, 1642, 1732, 1811, 1831, 1934, 2040, 2156,
  2277, 2403, 2540, 2681, 2829, 2990, 3152, 3341, 3524, 3721, 3961, 4151, 4378, 4657]

lemma chkq30 : chk 32 150 (150 :: q30) [] 2000 1 32 = true := by decide +kernel

/-- Negative control: the witness with the first numerator raised by 9 is rejected. -/
lemma chkq30_control : chk 32 150 (150 :: 518 :: q30.tail) [] 2000 1 32 = false := by
  decide +kernel

theorem two_le_riffordN_30 : 2 ≤ riffordN 30 :=
  two_le_of_chk_den 30 32 150 (by decide) rfl q30 (by decide) (by decide) chkq30

end CoveringAtInfinity

#print axioms CoveringAtInfinity.two_le_riffordN_30
#print axioms CoveringAtInfinity.chkq30_control
