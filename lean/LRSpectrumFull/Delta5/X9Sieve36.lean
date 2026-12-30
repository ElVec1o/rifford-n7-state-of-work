/-
# X9 from the thirty-six nine-runner certificates only

Same as `X9Sieve.X9_of_checks`, with two changes:
* the product of the speeds is bounded through the sum: `sum S <= 36^7`, hence `8^8 * prod S <= (36^7)^8` (AM-GM);
* the prime list is `S36L`: `(36^7)^8 < 8^8 * 2520 * prod S36L` (`Plan9.numeric9`).
No `sorry`, no `native_decide`, no axiom.
-/
import LRSpectrumFull.Delta5.X9Sieve
import LRSpectrumFull.Delta5.L1Height

namespace Delta5.X9C36

open LRSpectrumFull LRSpectrumFull.NineSound LRSpectrumFull.NineSound.Plan9 CoveringAtInfinity Delta5.Tilt
  Delta5.X9F Delta5.X9C

section Speeds
variable {S : Finset ℕ} (hS : PrimSet 7 S)
include hS

/-- the vector of speeds has the same sum as `S` -/
lemma vec_sum : ∑ i, vec S hS.1 i = ((∑ x ∈ S, x : ℕ) : ℤ) := by
  have h := Finset.sum_map Finset.univ (S.orderEmbOfFin hS.1).toEmbedding (fun x : ℕ => x)
  rw [Finset.map_orderEmbOfFin_univ] at h
  rw [h, Nat.cast_sum]
  rfl

lemma vec_prod : ∏ i, vec S hS.1 i = ((S.prod id : ℕ) : ℤ) := by
  have h := Finset.prod_map Finset.univ (S.orderEmbOfFin hS.1).toEmbedding (fun x : ℕ => x)
  rw [Finset.map_orderEmbOfFin_univ] at h
  rw [show S.prod id = ∏ x ∈ S, x from rfl, h, Nat.cast_prod]
  rfl

/-- AM-GM for the eight speeds, natural-number form. -/
lemma amgm8S : 8 ^ 8 * S.prod id ≤ (∑ x ∈ S, x) ^ 8 := by
  have h := NineSound.Plan9.amgm8 (vec S hS.1) (vec_pos hS)
  rw [vec_sum hS, vec_prod hS] at h
  exact_mod_cast h

/-- **L1 height at the tight level**: the speeds of a tight primitive 8-set sum to at most `36^7`. -/
lemma tight_sum_bound (h7 : Sext6.LRC 7) (ht : Tight S) : ∑ x ∈ S, x ≤ 36 ^ 7 := by
  by_contra hbig
  push Not at hbig
  have hML : 1 / 9 < ML (vec S hS.1) := by
    by_contra hle
    push Not at hle
    have := Sext6.l1HeightBound_gen 7 36 (by norm_num) (by norm_num) h7 (1 / 9) (by norm_num)
      (vec S hS.1) (vec_pos hS) (vec_primitive hS) hle
    rw [vec_sum hS] at this
    have : ∑ x ∈ S, x ≤ 36 ^ 7 := by exact_mod_cast this
    omega
  obtain ⟨t, h⟩ := time_of_lt_ML hS hML
  exact ht ⟨t, fun v hv => by rw [delta_seven]; exact h v hv⟩

end Speeds

theorem numeric36 : (36 ^ 7) ^ 8 < 8 ^ 8 * (2520 * S36L.prod) := by
  have h := numeric9
  rw [S36_prod, show (56 : ℕ) = 7 * 8 from rfl, pow_mul] at h
  exact h

/-- control: the old count (without the L1 height) does NOT close with S36 alone -/
theorem control_old_count_S36 : ¬ (36 ^ 7) ^ 8 < 2520 * S36L.prod := by decide +kernel

/-- **X9 from the thirty-six certificates** (and `LRC 7`). -/
theorem X9_of_checks36 (h7 : Sext6.LRC 7) (hd : ∀ p ∈ S36L, lemma7Check 8 p = true) : X9 := by
  intro S hS ht w0 hw0 h9
  set P : ℕ := S.prod id with hP
  have hPpos : 0 < P := Finset.prod_pos (fun x hx => hS.2.1 x hx)
  have hdvdP : ∀ d, (∃ x ∈ S, d ∣ x) → d ∣ P := fun d ⟨x, hx, h⟩ => h.trans (Finset.dvd_prod_of_mem id hx)
  have h2520 : 2520 ∣ P := by
    have h9' : 9 ∣ P := hdvdP 9 ⟨w0, hw0, h9⟩
    have h8 : 8 ∣ P := hdvdP 8 (tight_small_dvd ht 8 (by norm_num) (by norm_num))
    have h5 : 5 ∣ P := hdvdP 5 (tight_small_dvd ht 5 (by norm_num) (by norm_num))
    have h7' : 7 ∣ P := hdvdP 7 (tight_small_dvd ht 7 (by norm_num) (by norm_num))
    have a : 9 * 8 ∣ P := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h9' h8
    have b : 9 * 8 * 5 ∣ P := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a h5
    have c : 9 * 8 * 5 * 7 ∣ P := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) b h7'
    simpa using c
  have hQ : S36L.toFinset.prod id ∣ P := by
    refine Finset.prod_primes_dvd P (fun p hp => ?_) (fun p hp => ?_)
    · exact (S36_ok p (mem_S36.2 (List.mem_toFinset.1 hp))).1.prime
    · have hp' := List.mem_toFinset.1 hp
      have ok := S36_ok p (mem_S36.2 hp')
      exact hdvdP p (tight_prime_dvd h7 p ok.1 ok.2.1 (hd p hp') hS ht hw0 h9)
  have hcop : Nat.Coprime 2520 (S36L.toFinset.prod id) := by
    rw [List.prod_toFinset _ S36L_nodup, List.map_id, Nat.coprime_iff_gcd_eq_one]
    decide
  have hall : 2520 * S36L.toFinset.prod id ∣ P := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2520 hQ
  have hle : 8 ^ 8 * P ≤ (36 ^ 7) ^ 8 :=
    (amgm8S hS).trans (Nat.pow_le_pow_left (tight_sum_bound hS h7 ht) 8)
  have h1 := Nat.le_of_dvd hPpos hall
  have h2 := numeric36
  rw [List.prod_toFinset _ S36L_nodup, List.map_id] at h1
  exact absurd h2 (not_lt.2 ((Nat.mul_le_mul_left _ h1).trans hle))

theorem X9_of_data36 (h7 : Sext6.LRC 7) (hd : ∀ p ∈ S36L, PrimeData p) : X9 :=
  X9_of_checks36 h7 (fun p hp => check_of_primeData p (S36_ok p (mem_S36.2 hp)).1 (S36_ok p (mem_S36.2 hp)).2.1
    (S36_ok p (mem_S36.2 hp)).2.2 (hd p hp))

end Delta5.X9C36

#print axioms Delta5.X9C36.control_old_count_S36
#print axioms Delta5.X9C36.X9_of_data36
#print axioms Delta5.X9C36.numeric36
