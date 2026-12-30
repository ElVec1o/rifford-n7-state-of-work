import LRSpectrumFull.Sext7.Final7b
import LRSpectrumFull.Sext6.Height

/-!
# Seven speeds, part 2: LRC for seven speeds (eight runners)

`Sext7.theoremA7_unconditional` says `ML v ≤ 1/8` forces `v = c ·` (a permutation of one of three shapes); no
shape entry is divisible by `8`, so at time `1/(8c)` every distance is `≥ 1/8`.  Hence `1/8 ≤ ML v`.

No `sorry`, no `native_decide`, no axiom.
-/

namespace Delta5.N7

open LRSpectrumFull

theorem eight_runners (v : Fin 7 → ℤ) (hv : ∀ i, 0 < v i) : 1 / 8 ≤ ML v := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, x, hx, σ, hc, hσ⟩ := Sext7.theoremA7_unconditional v hv hlt.le
  have h8 : ∀ j : Fin 7, ¬ ((8 : ℤ) ∣ x.getD j 0) := by
    simp only [Sext7.shapes7, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hg : 1 / 8 ≤ gap v (1 / (8 * (c : ℝ))) := by
    apply le_gap
    intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    have hcr : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [hσ j, show ((c * x.getD j 0 : ℤ) : ℝ) * (1 / (8 * (c : ℝ))) = ((x.getD j 0 : ℤ) : ℝ) / 8 by
      push_cast; field_simp]
    exact Sext7.cv_nid_ge _ (h8 j)
  exact absurd (hg.trans (gap_le_ML _ _)) (not_le.2 hlt)

theorem lrc7_sext : Sext6.LRC 7 := by
  intro k hk v _ hpos
  have hk6 : k = 6 := by omega
  subst hk6
  have e : (1 : ℝ) / (((7 : ℕ) : ℝ) + 1) = 1 / 8 := by norm_num
  exact e.trans_le (eight_runners v hpos)


end Delta5.N7

#print axioms Delta5.N7.lrc7_sext
