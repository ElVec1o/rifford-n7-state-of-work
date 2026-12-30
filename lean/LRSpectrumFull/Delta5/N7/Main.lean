import LRSpectrumFull.Delta5.N7.LRC7
import LRSpectrumFull.Delta5.N7.Sieve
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

/-!
# Seven speeds: `N_7` is finite

**Main theorem** (`N7_explicit`).  Rifford's Definition 1 (arXiv:2111.13688) at `d = 7`, `δ_7 = 1/9`, written
out with no project definition: there is `N` with `1 ≤ N ≤ (9·72^7)^7` such that for every
`z ∈ [1, ∞)^7` some time `t` lies in one of the first `N` rounds `[k + 1/9, k + 1 - 1/9]` and puts every
`t z_i` in some `[k + 1/9, k + 1 - 1/9]`.  The same statement through the project definition is
`riffordN_seven_le`.  About `4.9 · 10^97`; this is finiteness, not `N_7 = 2`.

Chain: `Delta5.N7.Basic` → `Reduction` (`LRC 7 ∧ X9 → bound`) → `LRC7` (`LRC 7`); `L1Height` (strict sum
bound) → `Sieve` (`X9` from certificates) → this file (the thirty-six certificates `NineSound.G<p>.PD.primeData_p`
of the released nine-runner proof; no other certificate).

Credit: Rifford (Definition 1, the covering form); Malikiosis-Santos-Schymura (sum bound) and M. Rosenfeld
(Corollary 3 count, per-prime sieve) for nine runners; T. Trakulthongchai (`p, 3p, 9p` certificate chain).
The classification of tight eight-speed sets announced by GitHub author 1337isnot1337 is not used.

No `sorry`, no `native_decide`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Delta5.N7

open CoveringAtInfinity LRSpectrumFull.NineSound LRSpectrumFull.NineSound.Plan9

/-- the thirty-six certificates of the released nine-runner proof, in the order of `S36L` -/
theorem primeData36 : ∀ p ∈ S36L, PrimeData p := by
  intro p hp
  simp only [S36L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact G53.PD.primeData_53
  · exact G61.PD.primeData_61
  · exact G67.PD.primeData_67
  · exact G71.PD.primeData_71
  · exact G79.PD.primeData_79
  · exact G83.PD.primeData_83
  · exact G89.PD.primeData_89
  · exact G97.PD.primeData_97
  · exact G101.PD.primeData_101
  · exact G103.PD.primeData_103
  · exact G107.PD.primeData_107
  · exact G109.PD.primeData_109
  · exact G113.PD.primeData_113
  · exact G127.PD.primeData_127
  · exact G131.PD.primeData_131
  · exact G137.PD.primeData_137
  · exact G139.PD.primeData_139
  · exact G149.PD.primeData_149
  · exact G151.PD.primeData_151
  · exact G157.PD.primeData_157
  · exact G163.PD.primeData_163
  · exact G167.PD.primeData_167
  · exact G173.PD.primeData_173
  · exact G179.PD.primeData_179
  · exact G181.PD.primeData_181
  · exact G191.PD.primeData_191
  · exact G193.PD.primeData_193
  · exact G197.PD.primeData_197
  · exact G199.PD.primeData_199
  · exact G211.PD.primeData_211
  · exact G223.PD.primeData_223
  · exact G227.PD.primeData_227
  · exact G229.PD.primeData_229
  · exact G233.PD.primeData_233
  · exact G239.PD.primeData_239
  · exact G241.PD.primeData_241

/-- **X9, no hypothesis.** No primitive tight set of eight speeds contains a multiple of `9`. -/
theorem X9_holds : X9 := X9_of_data lrc7_sext primeData36

/-- `N_7 ≤ (9·72^7)^7`, through the project definition `riffordN`. -/
theorem riffordN_seven_le : riffordN 7 ≤ (((9 * 72 ^ 7) ^ 7 : ℕ) : ℕ∞) :=
  riffordN_seven_le_of_X9 lrc7_sext X9_holds

theorem riffordN_seven_lt_top : riffordN 7 < ⊤ :=
  lt_of_le_of_lt riffordN_seven_le (ENat.coe_lt_top _)

/-- **Main theorem: `N_7` is finite**, Rifford's Definition 1 written out at `d = 7`. -/
theorem N7_explicit : ∃ N : ℕ, 1 ≤ N ∧ N ≤ (9 * 72 ^ 7) ^ 7 ∧
    ∀ z : Fin 7 → ℝ, (∀ i, 1 ≤ z i) →
      ∃ t : ℝ, (∃ k : ℕ, k < N ∧ (k : ℝ) + 1 / 9 ≤ t ∧ t ≤ (k : ℝ) + 1 - 1 / 9) ∧
        ∀ i, ∃ k : ℕ, (k : ℝ) + 1 / 9 ≤ t * z i ∧ t * z i ≤ (k : ℝ) + 1 - 1 / 9 := by
  have h : riffordN 7 < (((9 * 72 ^ 7) ^ 7 + 1 : ℕ) : ℕ∞) :=
    riffordN_seven_le.trans_lt (ENat.coe_lt_coe.2 (Nat.lt_succ_self _))
  unfold riffordN at h
  obtain ⟨_, ⟨N, ⟨h1, h2⟩, rfl⟩, hN⟩ := sInf_lt_iff.1 h
  refine ⟨N, h1, Nat.lt_succ_iff.1 (ENat.coe_lt_coe.1 hN), fun z hz => ?_⟩
  obtain ⟨t, ht, hi⟩ := h2 z hz
  rw [delta_seven] at ht hi
  exact ⟨t, ht, hi⟩

end Delta5.N7

#print axioms Delta5.N7.N7_explicit
#print axioms Delta5.N7.riffordN_seven_lt_top
