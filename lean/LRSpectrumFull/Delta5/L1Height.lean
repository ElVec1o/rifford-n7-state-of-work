/-
# L1Height: the SUM of the speeds is at most Q^k

Strengthens `Sext6.heightBound_gen` (each `v m <= Q^k`) to `sum v <= Q^k`, same hypotheses.
Pigeonhole on events: cells of side 1/Q on the torus, grid of coordinate `j` shifted by a generic offset `phi_j`;
`two_dir_gen` gives `ML v >= 1/(k+1) - delta/2 > tau` from two events in one cell.
The non-strict form of the bound is already in `NineSound.Stair9` / `Plan9`; no novelty is claimed.
No `sorry`, no `native_decide`, no axiom.
-/
import LRSpectrumFull.Sext6.Gen.TwoDir
import LRSpectrumFull.Sext6.T2Height
import LRSpectrumFull.GoNUpstream

namespace LRSpectrumFull
namespace Sext6

section L1

variable {k : ℕ} (Q : ℕ) (v : Fin (k + 1) → ℤ)

/-- base for the generic offsets: exceeds every speed -/
noncomputable def offB : ℕ := (∑ i, (v i).toNat) + 2

/-- generic grid offset of coordinate `j`: `B^j / B^(k+2)`, in `[0,1)` -/
noncomputable def phi (j : Fin (k + 1)) : ℝ := ((offB v : ℝ) ^ (j : ℕ)) / ((offB v : ℝ) ^ (k + 2))

/-- events: coordinate `i` crosses its grid line number `a` -/
def events : Finset (Σ _ : Fin (k + 1), ℕ) :=
  Finset.univ.sigma (fun i => Finset.range (Q * (v i).toNat))

noncomputable def etime (e : Σ _ : Fin (k + 1), ℕ) : ℝ :=
  ((e.2 : ℝ) + phi v e.1) / ((Q : ℝ) * (v e.1 : ℝ))

/-- shifted coordinate `j` at time `t`, in grid units -/
noncomputable def xc (t : ℝ) (j : Fin (k + 1)) : ℝ := (Q : ℝ) * t * (v j : ℝ) - phi v j

/-- the cell of a time: floors reduced mod `Q` -/
noncomputable def cell (hQ : 0 < Q) (t : ℝ) : Fin (k + 1) → Fin Q :=
  fun j => ⟨(⌊xc Q v t j⌋ % (Q : ℤ)).toNat, by
    have h1 := Int.emod_nonneg ⌊xc Q v t j⌋ (by exact_mod_cast hQ.ne' : (Q : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos ⌊xc Q v t j⌋ (by exact_mod_cast hQ : (0 : ℤ) < Q)
    omega⟩

lemma card_events (hpos : ∀ i, 0 < v i) : ((events Q v).card : ℤ) = Q * ∑ i, v i := by
  rw [events, Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.card_range, Nat.cast_mul, Int.toNat_of_nonneg (hpos i).le]

lemma phi_mem (j : Fin (k + 1)) : 0 ≤ phi v j ∧ phi v j < 1 := by
  have h2 : 2 ≤ offB v := by unfold offB; omega
  have hB : (1 : ℝ) < (offB v : ℝ) := by exact_mod_cast (show 1 < offB v by omega)
  have hB0 : (0 : ℝ) < (offB v : ℝ) := lt_trans one_pos hB
  unfold phi
  refine ⟨div_nonneg (pow_nonneg hB0.le _) (pow_nonneg hB0.le _), ?_⟩
  rw [div_lt_one (pow_pos hB0 _)]
  exact pow_lt_pow_right₀ hB (by have := j.isLt; omega)

lemma etime_mem (hQ : 0 < Q) (hpos : ∀ i, 0 < v i) {e : Σ _ : Fin (k + 1), ℕ} (he : e ∈ events Q v) :
    0 ≤ etime Q v e ∧ etime Q v e < 1 := by
  unfold events at he
  rw [Finset.mem_sigma, Finset.mem_range] at he
  have h1 : (e.2 : ℤ) + 1 ≤ (Q : ℤ) * v e.1 := by
    have h2 : ((v e.1).toNat : ℤ) = v e.1 := Int.toNat_of_nonneg (hpos e.1).le
    rw [← h2]; exact_mod_cast he.2
  have h3 : (e.2 : ℝ) + 1 ≤ (Q : ℝ) * (v e.1 : ℝ) := by exact_mod_cast h1
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hvr : (0 : ℝ) < (v e.1 : ℝ) := by exact_mod_cast hpos e.1
  have hden : (0 : ℝ) < (Q : ℝ) * (v e.1 : ℝ) := mul_pos hQr hvr
  obtain ⟨p0, p1⟩ := phi_mem v e.1
  unfold etime
  constructor
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) p0) hden.le
  · rw [div_lt_one hden]; linarith

/-- at its own time, the crossing coordinate is exactly the integer `a` -/
lemma xc_etime (hQ : 0 < Q) (hpos : ∀ i, 0 < v i) (e : Σ _ : Fin (k + 1), ℕ) :
    xc Q v (etime Q v e) e.1 = e.2 := by
  unfold xc etime
  have h1 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h2 : (v e.1 : ℝ) ≠ 0 := by exact_mod_cast (hpos e.1).ne'
  rw [show (Q : ℝ) * (((e.2 : ℝ) + phi v e.1) / ((Q : ℝ) * (v e.1 : ℝ))) * (v e.1 : ℝ)
      = (e.2 : ℝ) + phi v e.1 by field_simp]
  ring

/-- genericity: distinct events have distinct times.
Proof: same coordinate -> different `a`. Coordinates i ≠ j: equality gives
`a v_j - b v_i = (B^j v_i - B^i v_j)/B^(k+2)`; the right side is nonzero (base-`B` digits, `B > v`)
and of absolute value < 1, the left side is an integer. -/
lemma etime_inj (hQ : 0 < Q) (hpos : ∀ i, 0 < v i) {e f : Σ _ : Fin (k + 1), ℕ}
    (hne : e ≠ f) : etime Q v e ≠ etime Q v f := by
  intro h
  obtain ⟨i, a⟩ := e
  obtain ⟨j, b⟩ := f
  unfold etime at h
  simp only at h
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hvi : (v i : ℝ) ≠ 0 := by exact_mod_cast (hpos i).ne'
  have hvj : (v j : ℝ) ≠ 0 := by exact_mod_cast (hpos j).ne'
  rw [div_eq_div_iff (mul_ne_zero hQr hvi) (mul_ne_zero hQr hvj)] at h
  have h' : ((a : ℝ) + phi v i) * (v j : ℝ) = ((b : ℝ) + phi v j) * (v i : ℝ) := by
    apply mul_right_cancel₀ hQr
    linear_combination h
  by_cases hij : i = j
  · subst hij
    have h1 := mul_right_cancel₀ hvi h'
    have h2 : (a : ℝ) = (b : ℝ) := by linarith
    have h3 : a = b := by exact_mod_cast h2
    exact hne (by rw [h3])
  · have h2B : 2 ≤ offB v := by unfold offB; omega
    have hvB : ∀ l, v l < (offB v : ℤ) := by
      intro l
      have h1 : (v l).toNat ≤ ∑ i, (v i).toNat :=
        Finset.single_le_sum (f := fun i => (v i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      have h2 : (v l).toNat < offB v := by unfold offB; omega
      have h3 : ((v l).toNat : ℤ) = v l := Int.toNat_of_nonneg (hpos l).le
      rw [← h3]; exact_mod_cast h2
    have hBz : (1 : ℤ) ≤ (offB v : ℤ) := by exact_mod_cast (show 1 ≤ offB v by omega)
    have hBz0 : (0 : ℤ) < (offB v : ℤ) := lt_of_lt_of_le one_pos hBz
    have bd : ∀ l l' : Fin (k + 1), 0 ≤ (offB v : ℤ) ^ (l : ℕ) * v l' ∧
        (offB v : ℤ) ^ (l : ℕ) * v l' < (offB v : ℤ) ^ (k + 2) := by
      intro l l'
      refine ⟨mul_nonneg (pow_nonneg hBz0.le _) (hpos l').le, ?_⟩
      have hl : (l : ℕ) ≤ k := by have := l.isLt; omega
      calc (offB v : ℤ) ^ (l : ℕ) * v l' ≤ (offB v : ℤ) ^ k * v l' :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBz hl) (hpos l').le
        _ < (offB v : ℤ) ^ k * (offB v : ℤ) := mul_lt_mul_of_pos_left (hvB l') (pow_pos hBz0 _)
        _ = (offB v : ℤ) ^ (k + 1) := (pow_succ _ _).symm
        _ ≤ (offB v : ℤ) ^ (k + 2) := pow_le_pow_right₀ hBz (by omega)
    have hP : ((offB v : ℝ) ^ (k + 2)) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (show offB v ≠ 0 by omega))
    have p : ∀ l : Fin (k + 1), phi v l * (offB v : ℝ) ^ (k + 2) = (offB v : ℝ) ^ (l : ℕ) :=
      fun l => by unfold phi; exact div_mul_cancel₀ _ hP
    have hm : (((a : ℤ) * v j - (b : ℤ) * v i) : ℝ) * (offB v : ℝ) ^ (k + 2)
        = (offB v : ℝ) ^ (j : ℕ) * (v i : ℝ) - (offB v : ℝ) ^ (i : ℕ) * (v j : ℝ) := by
      push_cast
      linear_combination ((offB v : ℝ) ^ (k + 2)) * h' - (v j : ℝ) * p i + (v i : ℝ) * p j
    have hmz : ((a : ℤ) * v j - (b : ℤ) * v i) * (offB v : ℤ) ^ (k + 2)
        = (offB v : ℤ) ^ (j : ℕ) * v i - (offB v : ℤ) ^ (i : ℕ) * v j := by exact_mod_cast hm
    have hm0 : (a : ℤ) * v j - (b : ℤ) * v i = 0 := by
      by_contra hm0
      have hPz : (0 : ℤ) ≤ (offB v : ℤ) ^ (k + 2) := pow_nonneg hBz0.le _
      have b1 := bd j i
      have b2 := bd i j
      rcases lt_or_gt_of_ne hm0 with hlt | hgt
      · have : ((a : ℤ) * v j - (b : ℤ) * v i) * (offB v : ℤ) ^ (k + 2)
            ≤ (-1) * (offB v : ℤ) ^ (k + 2) := mul_le_mul_of_nonneg_right (by omega) hPz
        linarith [b1.1, b2.2]
      · have : 1 * (offB v : ℤ) ^ (k + 2)
            ≤ ((a : ℤ) * v j - (b : ℤ) * v i) * (offB v : ℤ) ^ (k + 2) :=
          mul_le_mul_of_nonneg_right (by omega) hPz
        linarith [b1.2, b2.1]
    have heq : (offB v : ℤ) ^ (j : ℕ) * v i = (offB v : ℤ) ^ (i : ℕ) * v j := by
      rw [hm0, zero_mul] at hmz
      omega
    have key : ∀ x y : Fin (k + 1), (x : ℕ) < (y : ℕ) →
        (offB v : ℤ) ^ (y : ℕ) * v x ≠ (offB v : ℤ) ^ (x : ℕ) * v y := by
      intro x y hxy hxyeq
      obtain ⟨d, hd⟩ : ∃ d, (y : ℕ) = (x : ℕ) + (d + 1) := ⟨(y : ℕ) - (x : ℕ) - 1, by omega⟩
      rw [hd, pow_add, mul_assoc] at hxyeq
      have h1 := mul_left_cancel₀ (pow_ne_zero _ hBz0.ne') hxyeq
      have h2 : (offB v : ℤ) ∣ v y := by
        rw [← h1]; exact Dvd.dvd.mul_right (dvd_pow_self _ (Nat.succ_ne_zero d)) _
      have h3 := Int.le_of_dvd (hpos y) h2
      have h4 := hvB y
      omega
    have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with hlt | hgt
    · exact key i j hlt heq
    · exact key j i hgt heq.symm

/-- same cell: floors congruent mod `Q`, hence an integer vector `n` with `|s v_j - n_j| < 1/Q` -/
lemma close_of_cell (hQ : 0 < Q) {t t' : ℝ} (hc : cell Q v hQ t = cell Q v hQ t') :
    ∃ n : Fin (k + 1) → ℤ, ∀ j, |(n j : ℝ) - (t - t') * v j| < 1 / (Q : ℝ) ∧
      ⌊xc Q v t j⌋ - ⌊xc Q v t' j⌋ = Q * n j := by
  have hQz : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h : ∀ j, (Q : ℤ) ∣ ⌊xc Q v t j⌋ - ⌊xc Q v t' j⌋ := by
    intro j
    have h1 := congrArg Fin.val (congrFun hc j)
    simp only [cell] at h1
    have n1 := Int.emod_nonneg ⌊xc Q v t j⌋ hQz
    have n2 := Int.emod_nonneg ⌊xc Q v t' j⌋ hQz
    have h2 : ⌊xc Q v t' j⌋ % (Q : ℤ) = ⌊xc Q v t j⌋ % (Q : ℤ) := by omega
    exact Int.ModEq.dvd h2
  choose n hn using h
  refine ⟨n, fun j => ⟨?_, hn j⟩⟩
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have e : (Q : ℝ) * (n j : ℝ) = (⌊xc Q v t j⌋ : ℝ) - (⌊xc Q v t' j⌋ : ℝ) := by
    exact_mod_cast (hn j).symm
  have a1 : (⌊xc Q v t j⌋ : ℝ) ≤ (Q : ℝ) * t * (v j : ℝ) - phi v j := Int.floor_le _
  have a2 : (Q : ℝ) * t * (v j : ℝ) - phi v j < (⌊xc Q v t j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have b1 : (⌊xc Q v t' j⌋ : ℝ) ≤ (Q : ℝ) * t' * (v j : ℝ) - phi v j := Int.floor_le _
  have b2 : (Q : ℝ) * t' * (v j : ℝ) - phi v j < (⌊xc Q v t' j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have key : |((n j : ℝ) - (t - t') * v j) * (Q : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hQr] at key
  exact (lt_div_iff₀ hQr).2 key

/-- the non-parallel step (sec. 2, step 4 of REPORT.md) -/
lemma not_parallel (hQ : 2 ≤ Q) (hpos : ∀ i, 0 < v i) (hprim : Primitive v)
    {e f : Σ _ : Fin (k + 1), ℕ} (he : e ∈ events Q v) (hf : f ∈ events Q v) (hne : e ≠ f)
    (n : Fin (k + 1) → ℤ)
    (hn : ∀ j, |(n j : ℝ) - (etime Q v e - etime Q v f) * v j| < 1 / (Q : ℝ) ∧
      ⌊xc Q v (etime Q v e) j⌋ - ⌊xc Q v (etime Q v f) j⌋ = Q * n j) :
    ∃ i j, v i * n j - v j * n i ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hQ0 : 0 < Q := by omega
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ0
  have hvr : ∀ j, (0 : ℝ) < (v j : ℝ) := fun j => by exact_mod_cast hpos j
  -- parallel: `n = c • v`
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ i, n i = c * v i := by
    have hpar : ∀ i, v 0 * n i = n 0 * v i := fun i => by
      have := hcon 0 i
      linear_combination this
    have hg : 0 < Int.gcd (v 0) (n 0) := Int.gcd_pos_of_ne_zero_left _ (hpos 0).ne'
    obtain ⟨g, a, b, hg0, hab, hva, hnb⟩ := Int.exists_gcd_one' hg
    have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.2 hab
    have h2 : ∀ i, a * n i = b * v i := by
      intro i
      have h1 : (g : ℤ) * (a * n i) = (g : ℤ) * (b * v i) := by
        have := hpar i
        rw [hva, hnb] at this
        linear_combination this
      exact mul_left_cancel₀ (by exact_mod_cast hg0.ne') h1
    have hdiv : ∀ i, a ∣ v i := fun i =>
      hcop.dvd_of_dvd_mul_left ⟨n i, (h2 i).symm⟩
    have ha1 : a.natAbs = 1 := hprim a.natAbs (fun i => Int.natAbs_dvd.2 (hdiv i))
    have haa : a * a = 1 := by
      have ha' : a = 1 ∨ a = -1 := by omega
      rcases ha' with h | h <;> rw [h] <;> norm_num
    exact ⟨a * b, fun i => by linear_combination a * h2 i - n i * haa⟩
  have me := etime_mem Q v hQ0 hpos he
  have mf := etime_mem Q v hQ0 hpos hf
  have hs0 : etime Q v e - etime Q v f ≠ 0 := sub_ne_zero.2 (etime_inj Q v hQ0 hpos hne)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = etime Q v e - etime Q v f := ⟨_, rfl⟩
  rw [← hsdef] at hs0
  have hs1 : |s| < 1 := by
    rw [abs_lt, hsdef]
    constructor <;> linarith [me.1, me.2, mf.1, mf.2]
  have hsc : s - (c : ℝ) ≠ 0 := by
    intro h
    have hs' : s = (c : ℝ) := by linarith
    have h1 : |c| < 1 := by
      have : |(c : ℝ)| < 1 := by rw [← hs']; exact hs1
      exact_mod_cast this
    have h2 : c = 0 := Int.abs_lt_one_iff.1 h1
    apply hs0
    rw [hs', h2, Int.cast_zero]
  have hu : ∀ j, (Q : ℝ) * (|s - (c : ℝ)| * (v j : ℝ)) < 1 := by
    intro j
    have h1 := (hn j).1
    rw [← hsdef, hc j, Int.cast_mul] at h1
    have e1 : (c : ℝ) * (v j : ℝ) - s * (v j : ℝ) = -((s - (c : ℝ)) * (v j : ℝ)) := by ring
    rw [e1, abs_neg, abs_mul, abs_of_pos (hvr j), lt_div_iff₀ hQr] at h1
    linarith
  have hshift : ∀ j, xc Q v (etime Q v f) j = xc Q v (etime Q v e) j - (Q : ℝ) * s * (v j : ℝ) := by
    intro j
    unfold xc
    rw [hsdef]; ring
  rcases lt_or_gt_of_ne hsc with hneg | hgt
  · have hQu := hu f.1
    rw [abs_of_neg hneg] at hQu
    have hp : 0 < (Q : ℝ) * (-(s - (c : ℝ)) * (v f.1 : ℝ)) :=
      mul_pos hQr (mul_pos (neg_pos.2 hneg) (hvr f.1))
    have xf : xc Q v (etime Q v f) f.1 = (f.2 : ℝ) := xc_etime Q v hQ0 hpos f
    have xe : xc Q v (etime Q v e) f.1 = (f.2 : ℝ) + (Q : ℝ) * s * (v f.1 : ℝ) := by
      have := hshift f.1
      rw [xf] at this
      linarith
    have flf : ⌊xc Q v (etime Q v f) f.1⌋ = (f.2 : ℤ) := by
      rw [xf]; exact Int.floor_natCast _
    have fle : ⌊xc Q v (etime Q v e) f.1⌋ = (f.2 : ℤ) + (Q : ℤ) * (c * v f.1) - 1 := by
      rw [Int.floor_eq_iff, xe]
      push_cast
      constructor <;> linarith
    have := (hn f.1).2
    rw [fle, flf, hc f.1] at this
    linarith
  · have hQu := hu e.1
    rw [abs_of_pos hgt] at hQu
    have hp : 0 < (Q : ℝ) * ((s - (c : ℝ)) * (v e.1 : ℝ)) := mul_pos hQr (mul_pos hgt (hvr e.1))
    have xe : xc Q v (etime Q v e) e.1 = (e.2 : ℝ) := xc_etime Q v hQ0 hpos e
    have xf : xc Q v (etime Q v f) e.1 = (e.2 : ℝ) - (Q : ℝ) * s * (v e.1 : ℝ) := by
      rw [hshift e.1, xe]
    have fle : ⌊xc Q v (etime Q v e) e.1⌋ = (e.2 : ℤ) := by
      rw [xe]; exact Int.floor_natCast _
    have flf : ⌊xc Q v (etime Q v f) e.1⌋ = (e.2 : ℤ) - (Q : ℤ) * (c * v e.1) - 1 := by
      rw [Int.floor_eq_iff, xf]
      push_cast
      constructor <;> linarith
    have := (hn e.1).2
    rw [fle, flf, hc e.1] at this
    linarith

/-- **L1 height.** Same hypotheses as `heightBound_gen`; conclusion on the sum. -/
theorem l1HeightBound_gen (k Q : ℕ) (hk : 1 ≤ k) (hQ : 2 ≤ Q) (hL : Sext6.LRC k) (τ : ℝ)
    (hτ : τ + 1 / (2 * (Q : ℝ)) ≤ 1 / ((k : ℝ) + 1))
    (v : Fin (k + 1) → ℤ) (hpos : ∀ i, 0 < v i) (hprim : Primitive v)
    (hML : ML v ≤ τ) : ∑ i, v i ≤ (Q : ℤ) ^ k := by
  by_contra hlt
  push_neg at hlt
  have hQ0 : 0 < Q := by omega
  -- pigeonhole: Q * sum v > Q^(k+1) = card (Fin (k+1) → Fin Q)
  have hcard : (Finset.univ : Finset (Fin (k + 1) → Fin Q)).card < (events Q v).card := by
    have h1 := card_events Q v hpos
    have h2 : ((Finset.univ : Finset (Fin (k + 1) → Fin Q)).card : ℤ) = (Q : ℤ) ^ (k + 1) := by
      simp [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have h3 : (Q : ℤ) ^ (k + 1) < Q * ∑ i, v i := by
      rw [pow_succ, mul_comm]
      exact mul_lt_mul_of_pos_left hlt (by exact_mod_cast hQ0)
    omega
  obtain ⟨e, he, f, hf, hne, hc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun e => cell Q v hQ0 (etime Q v e)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  obtain ⟨n, hn⟩ := close_of_cell Q v hQ0 hc
  have hnp := not_parallel Q v hQ hpos hprim he hf hne n hn
  set t := etime Q v e - etime Q v f
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1)))
    (fun i => |(n i : ℝ) - t * v i|) ⟨0, Finset.mem_univ _⟩
  have hδ : |(n k0 : ℝ) - t * v k0| < 1 / (Q : ℝ) := (hn k0).1
  have hall : ∀ i, |(n i : ℝ) - t * v i| ≤ |(n k0 : ℝ) - t * v k0| :=
    fun i => hk0 i (Finset.mem_univ _)
  have hfin := two_dir_gen k hk hL v n (fun i => (hpos i).ne') t _ hall hnp
  have e2 : (1 : ℝ) / (2 * (Q : ℝ)) = (1 / (Q : ℝ)) / 2 := by
    rw [div_div, mul_comm (Q : ℝ) 2]
  linarith

end L1

end Sext6
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext6.l1HeightBound_gen
