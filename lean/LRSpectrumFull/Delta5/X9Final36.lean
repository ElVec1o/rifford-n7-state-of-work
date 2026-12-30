/-
# Unconditional: X9 and `riffordN 7 < ⊤`

Inputs, all theorems of this tree: the THIRTY-SIX nine-runner per-prime certificates (none for 47, 59, 73, 251; sum bound, `X9Sieve36`) `PrimeData p` (`NineSound.G<p>.PD`), LRC for
seven speeds (`X9LRC7`, from the seven-speed classification), and `X9 → riffordN 7 ≤ (9·72^7)^7` (`X9Finite`).

Credit: the per-prime sieve is M. Rosenfeld's lemma for nine runners; the `p, 3p, 9p` certificate chain is due to
T. Trakulthongchai.  The classification of the tight eight-speed sets has been announced by others
(GitHub author 1337isnot1337); it is not used.
No `sorry`, no `native_decide`, no axiom.
-/
import LRSpectrumFull.Delta5.X9LRC7
import LRSpectrumFull.Delta5.X9Sieve36
import LRSpectrumFull.NineSound.G53.PD
import LRSpectrumFull.NineSound.G61.PD
import LRSpectrumFull.NineSound.G67.PD
import LRSpectrumFull.NineSound.G71.PD
import LRSpectrumFull.NineSound.G79.PD
import LRSpectrumFull.NineSound.G83.PD
import LRSpectrumFull.NineSound.G89.PD
import LRSpectrumFull.NineSound.G97.PD
import LRSpectrumFull.NineSound.G101.PD
import LRSpectrumFull.NineSound.G103.PD
import LRSpectrumFull.NineSound.G107.PD
import LRSpectrumFull.NineSound.G109.PD
import LRSpectrumFull.NineSound.G113.PD
import LRSpectrumFull.NineSound.G127.PD
import LRSpectrumFull.NineSound.G131.PD
import LRSpectrumFull.NineSound.G137.PD
import LRSpectrumFull.NineSound.G139.PD
import LRSpectrumFull.NineSound.G149.PD
import LRSpectrumFull.NineSound.G151.PD
import LRSpectrumFull.NineSound.G157.PD
import LRSpectrumFull.NineSound.G163.PD
import LRSpectrumFull.NineSound.G167.PD
import LRSpectrumFull.NineSound.G173.PD
import LRSpectrumFull.NineSound.G179.PD
import LRSpectrumFull.NineSound.G181.PD
import LRSpectrumFull.NineSound.G191.PD
import LRSpectrumFull.NineSound.G193.PD
import LRSpectrumFull.NineSound.G197.PD
import LRSpectrumFull.NineSound.G199.PD
import LRSpectrumFull.NineSound.G211.PD
import LRSpectrumFull.NineSound.G223.PD
import LRSpectrumFull.NineSound.G227.PD
import LRSpectrumFull.NineSound.G229.PD
import LRSpectrumFull.NineSound.G233.PD
import LRSpectrumFull.NineSound.G239.PD
import LRSpectrumFull.NineSound.G241.PD

namespace Delta5.X9C36

open LRSpectrumFull LRSpectrumFull.NineSound LRSpectrumFull.NineSound.Plan9 CoveringAtInfinity Delta5.Tilt Delta5.X9F Delta5.X9C

theorem primeData36 : ∀ p ∈ S36L, PrimeData p := by
  intro p hp
  simp only [S36L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LRSpectrumFull.NineSound.G53.PD.primeData_53
  · exact LRSpectrumFull.NineSound.G61.PD.primeData_61
  · exact LRSpectrumFull.NineSound.G67.PD.primeData_67
  · exact LRSpectrumFull.NineSound.G71.PD.primeData_71
  · exact LRSpectrumFull.NineSound.G79.PD.primeData_79
  · exact LRSpectrumFull.NineSound.G83.PD.primeData_83
  · exact LRSpectrumFull.NineSound.G89.PD.primeData_89
  · exact LRSpectrumFull.NineSound.G97.PD.primeData_97
  · exact LRSpectrumFull.NineSound.G101.PD.primeData_101
  · exact LRSpectrumFull.NineSound.G103.PD.primeData_103
  · exact LRSpectrumFull.NineSound.G107.PD.primeData_107
  · exact LRSpectrumFull.NineSound.G109.PD.primeData_109
  · exact LRSpectrumFull.NineSound.G113.PD.primeData_113
  · exact LRSpectrumFull.NineSound.G127.PD.primeData_127
  · exact LRSpectrumFull.NineSound.G131.PD.primeData_131
  · exact LRSpectrumFull.NineSound.G137.PD.primeData_137
  · exact LRSpectrumFull.NineSound.G139.PD.primeData_139
  · exact LRSpectrumFull.NineSound.G149.PD.primeData_149
  · exact LRSpectrumFull.NineSound.G151.PD.primeData_151
  · exact LRSpectrumFull.NineSound.G157.PD.primeData_157
  · exact LRSpectrumFull.NineSound.G163.PD.primeData_163
  · exact LRSpectrumFull.NineSound.G167.PD.primeData_167
  · exact LRSpectrumFull.NineSound.G173.PD.primeData_173
  · exact LRSpectrumFull.NineSound.G179.PD.primeData_179
  · exact LRSpectrumFull.NineSound.G181.PD.primeData_181
  · exact LRSpectrumFull.NineSound.G191.PD.primeData_191
  · exact LRSpectrumFull.NineSound.G193.PD.primeData_193
  · exact LRSpectrumFull.NineSound.G197.PD.primeData_197
  · exact LRSpectrumFull.NineSound.G199.PD.primeData_199
  · exact LRSpectrumFull.NineSound.G211.PD.primeData_211
  · exact LRSpectrumFull.NineSound.G223.PD.primeData_223
  · exact LRSpectrumFull.NineSound.G227.PD.primeData_227
  · exact LRSpectrumFull.NineSound.G229.PD.primeData_229
  · exact LRSpectrumFull.NineSound.G233.PD.primeData_233
  · exact LRSpectrumFull.NineSound.G239.PD.primeData_239
  · exact LRSpectrumFull.NineSound.G241.PD.primeData_241

/-- **X9, no hypothesis.** No primitive tight set of eight speeds contains a multiple of `9`. -/
theorem X9_holds : X9 := X9_of_data36 lrc7_sext primeData36

/-- **`N_7 ≤ (9·72^7)^7`, no hypothesis.** -/
theorem riffordN_seven_le : riffordN 7 ≤ (((9 * 72 ^ 7) ^ 7 : ℕ) : ℕ∞) :=
  riffordN_seven_le_of_X9 lrc7_sext X9_holds

/-- **`N_7` is finite, no hypothesis.** -/
theorem riffordN_seven_lt_top : riffordN 7 < ⊤ := riffordN_seven_lt_top_of_X9 lrc7_sext X9_holds

end Delta5.X9C36

#print axioms Delta5.X9C36.X9_holds
#print axioms Delta5.X9C36.riffordN_seven_le
#print axioms Delta5.X9C36.riffordN_seven_lt_top
