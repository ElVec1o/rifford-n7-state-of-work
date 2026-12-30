import LRSpectrumFull.CoveringEffective

/-! `N_19 ≥ 2`, hence `N_d ≥ 2` for `4 ≤ d ≤ 19`. Speeds are `p / 89`. -/

set_option Elab.async false

namespace CoveringAtInfinity

/-- Numerators over 89 of the 19 speeds of the witness. -/
def q19 : List ℕ := [312, 481, 547, 589, 661, 697, 749, 805, 863, 1021, 1058, 1136, 1242, 1347,
  1435, 1555, 1674, 1826, 1906]

/-- `two_le_of_chk` with an arbitrary common denominator `D`. -/
lemma two_le_of_chk_den (d n D : ℕ) (hD : 0 < D) (hd : d + 2 = n) (ps : List ℕ)
    (hps : ∀ p ∈ ps, D ≤ p) (hlen : ps.length ≤ d)
    (h : chk n D (D :: ps) [] 2000 1 n = true) : 2 ≤ riffordN d := by
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hn : 0 < n := by omega
  let z : Fin d → ℝ := fun i => if h : i.val < ps.length then (ps[i.val] : ℝ) / D else 1
  have hz : ∀ i, 1 ≤ z i := by
    intro i
    simp only [z]
    split
    next hi =>
      rw [le_div_iff₀ hDr, one_mul]
      exact_mod_cast hps _ (List.getElem_mem hi)
    next => exact le_rfl
  refine two_le_of_point z hz ?_
  rw [delta_eq d n hd]
  rintro ⟨t, ⟨k, hk, hk1, hk2⟩, ht⟩
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Nat.cast_zero, zero_add] at hk1 hk2
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hl : (0:ℝ) < 1 / n := by positivity
  have hps' : ∀ p ∈ (D :: ps), 0 < p := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hD
    · exact lt_of_lt_of_le hD (hps p hp)
  rcases round_covered hn hD _ hps' [] h t hk1 hk2 with ⟨p, hp, hbad⟩ | ⟨q, hq, _⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · have h1 := le_nd_of_mem_K hl (show t ∈ K (1 / (n:ℝ)) from
        ⟨0, by push_cast; linarith, by push_cast; linarith⟩)
      rw [div_self hDr.ne', mul_one] at hbad
      linarith
    · obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.1 hp
      have h1 := le_nd_of_mem_K hl (ht ⟨i, lt_of_lt_of_le hi hlen⟩)
      have e : z ⟨i, lt_of_lt_of_le hi hlen⟩ = (p:ℝ) / D := by
        simp only [z]; rw [dif_pos hi, hip]
      rw [e] at h1
      linarith
  · simp at hq

lemma chkq19 : chk 21 89 (89 :: q19) [] 2000 1 21 = true := by decide +kernel

/-- Negative control: the witness with the first numerator changed from 312 to 313 is rejected. -/
lemma chkq19_control : chk 21 89 (89 :: 313 :: q19.tail) [] 2000 1 21 = false := by decide +kernel

theorem two_le_riffordN_19 : 2 ≤ riffordN 19 :=
  two_le_of_chk_den 19 21 89 (by decide) rfl q19 (by decide) (by decide) chkq19

/-! ### `13 ≤ d ≤ 18`: the witnesses of `NdLe18_13` to `NdLe18_18`, checked again here so that this
module needs only `CoveringEffective`. -/

def w13 : List ℕ := [581809, 665312, 749105, 792216, 850465, 907595, 960121, 1027490, 1085715, 1232541, 1393385, 1421540, 1464906]

lemma chkw13 : chk 15 100000 (100000 :: w13) [] 2000 1 15 = true := by decide +kernel

def w14 : List ℕ := [583166, 666375, 750699, 806500, 856157, 909953, 950795, 980204, 1045344, 1083647, 1098418, 1240932, 1398099, 1541479]

lemma chkw14 : chk 16 100000 (100000 :: w14) [] 2000 1 16 = true := by decide +kernel

def w15 : List ℕ := [503782, 592238, 673082, 773236, 814829, 861118, 917606, 960104, 1052815, 1121385, 1251578, 1319999, 1418741, 1457195, 1632562]

lemma chkw15 : chk 17 100000 (100000 :: w15) [] 2000 1 17 = true := by decide +kernel

def w16 : List ℕ := [504612, 594537, 674132, 774192, 815368, 863648, 918466, 964130, 1062827, 1121363, 1248875, 1325046, 1418860, 1462585, 1627901, 1750840]

lemma chkw16 : chk 18 100000 (100000 :: w16) [] 2000 1 18 = true := by decide +kernel

def w17 : List ℕ := [568528, 628896, 743462, 820330, 875614, 911932, 972313, 999394, 1074698, 1187807, 1277266, 1351770, 1412088, 1567336, 1545382, 1729054, 1857718]

lemma chkw17 : chk 19 100000 (100000 :: w17) [] 2000 1 19 = true := by decide +kernel

def w18 : List ℕ := [565367, 619228, 733092, 808725, 865670, 896303, 956328, 984062, 1059473, 1169238, 1256936, 1333773, 1388219, 1521709, 1544600, 1704627, 1824587, 1930428]

lemma chkw18 : chk 20 100000 (100000 :: w18) [] 2000 1 20 = true := by decide +kernel

/-- `N_d ≥ 2` for `4 ≤ d ≤ 19`. -/
theorem two_le_riffordN_le19 (d : ℕ) (h4 : 4 ≤ d) (h19 : d ≤ 19) : 2 ≤ riffordN d := by
  by_cases h12 : d ≤ 12
  · exact two_le_riffordN d h4 h12
  · have h13 : 13 ≤ d := by omega
    interval_cases d
    · exact two_le_of_chk 13 15 rfl w13 (by decide) (by decide) chkw13
    · exact two_le_of_chk 14 16 rfl w14 (by decide) (by decide) chkw14
    · exact two_le_of_chk 15 17 rfl w15 (by decide) (by decide) chkw15
    · exact two_le_of_chk 16 18 rfl w16 (by decide) (by decide) chkw16
    · exact two_le_of_chk 17 19 rfl w17 (by decide) (by decide) chkw17
    · exact two_le_of_chk 18 20 rfl w18 (by decide) (by decide) chkw18
    · exact two_le_riffordN_19

end CoveringAtInfinity

#print axioms CoveringAtInfinity.two_le_riffordN_19
#print axioms CoveringAtInfinity.chkq19_control
#print axioms CoveringAtInfinity.two_le_riffordN_le19
