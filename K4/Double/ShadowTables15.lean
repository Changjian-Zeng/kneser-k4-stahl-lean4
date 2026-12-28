-- Colex ranks certify lower bounds for iterated shadows via evalJumps_colex_sound.
import K4.Double.ColexCard

namespace K4.Double

def jumps_9_6_2 : List (ℕ × ℕ) :=
  [(50, 36), (35, 35), (30, 34), (29, 33), (14, 28), (9, 27), (8, 26), (3, 21), (2, 20), (1, 15)]

private def wits_9_6_2 : List (Finset (Fin 9)) :=
  [
    {0, 1, 2, 3, 7, 8},
    {0, 1, 2, 3, 6, 8},
    {0, 1, 2, 3, 5, 8},
    {0, 1, 2, 3, 4, 8},
    {0, 1, 2, 3, 6, 7},
    {0, 1, 2, 3, 5, 7},
    {0, 1, 2, 3, 4, 7},
    {0, 1, 2, 3, 5, 6},
    {0, 1, 2, 3, 4, 6},
    {0, 1, 2, 3, 4, 5}
  ]

def kk_9_6_2 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_9_6_2 n

private theorem valid_9_6_2 : validColexWitnesses 6 4 jumps_9_6_2 wits_9_6_2 = true := by
  decide +kernel

theorem kk_9_6_2_le (𝒜 : Finset (Finset (Fin 9)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 9))).Sized 6) :
    kk_9_6_2 𝒜.card ≤ (Finset.shadow^[4] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_9_6_2 wits_9_6_2 valid_9_6_2 𝒜 h𝒜

def jumps_9_7_3 : List (ℕ × ℕ) :=
  [(22, 84), (17, 83), (16, 82), (11, 77), (10, 76), (9, 71), (4, 56), (3, 55), (2, 50), (1, 35)]

private def wits_9_7_3 : List (Finset (Fin 9)) :=
  [
    {0, 1, 2, 3, 6, 7, 8},
    {0, 1, 2, 3, 5, 7, 8},
    {0, 1, 2, 3, 4, 7, 8},
    {0, 1, 2, 3, 5, 6, 8},
    {0, 1, 2, 3, 4, 6, 8},
    {0, 1, 2, 3, 4, 5, 8},
    {0, 1, 2, 3, 5, 6, 7},
    {0, 1, 2, 3, 4, 6, 7},
    {0, 1, 2, 3, 4, 5, 7},
    {0, 1, 2, 3, 4, 5, 6}
  ]

def kk_9_7_3 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_9_7_3 n

private theorem valid_9_7_3 : validColexWitnesses 7 4 jumps_9_7_3 wits_9_7_3 = true := by
  decide +kernel

theorem kk_9_7_3_le (𝒜 : Finset (Finset (Fin 9)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 9))).Sized 7) :
    kk_9_7_3 𝒜.card ≤ (Finset.shadow^[4] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_9_7_3 wits_9_7_3 valid_9_7_3 𝒜 h𝒜

def jumps_10_6_2 : List (ℕ × ℕ) :=
  [(141, 45), (106, 44), (91, 43), (86, 42), (85, 41), (50, 36), (35, 35), (30, 34), (29, 33), (14, 28), (9, 27), (8, 26), (3, 21), (2, 20), (1, 15)]

private def wits_10_6_2 : List (Finset (Fin 10)) :=
  [
    {0, 1, 2, 3, 8, 9},
    {0, 1, 2, 3, 7, 9},
    {0, 1, 2, 3, 6, 9},
    {0, 1, 2, 3, 5, 9},
    {0, 1, 2, 3, 4, 9},
    {0, 1, 2, 3, 7, 8},
    {0, 1, 2, 3, 6, 8},
    {0, 1, 2, 3, 5, 8},
    {0, 1, 2, 3, 4, 8},
    {0, 1, 2, 3, 6, 7},
    {0, 1, 2, 3, 5, 7},
    {0, 1, 2, 3, 4, 7},
    {0, 1, 2, 3, 5, 6},
    {0, 1, 2, 3, 4, 6},
    {0, 1, 2, 3, 4, 5}
  ]

def kk_10_6_2 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_10_6_2 n

private theorem valid_10_6_2 : validColexWitnesses 6 4 jumps_10_6_2 wits_10_6_2 = true := by
  decide +kernel

theorem kk_10_6_2_le (𝒜 : Finset (Finset (Fin 10)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 10))).Sized 6) :
    kk_10_6_2 𝒜.card ≤ (Finset.shadow^[4] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_10_6_2 wits_10_6_2 valid_10_6_2 𝒜 h𝒜

def jumps_10_7_2 : List (ℕ × ℕ) :=
  [(65, 45), (44, 44), (38, 43), (37, 42), (16, 36), (10, 35), (9, 34), (3, 28), (2, 27), (1, 21)]

private def wits_10_7_2 : List (Finset (Fin 10)) :=
  [
    {0, 1, 2, 3, 4, 8, 9},
    {0, 1, 2, 3, 4, 7, 9},
    {0, 1, 2, 3, 4, 6, 9},
    {0, 1, 2, 3, 4, 5, 9},
    {0, 1, 2, 3, 4, 7, 8},
    {0, 1, 2, 3, 4, 6, 8},
    {0, 1, 2, 3, 4, 5, 8},
    {0, 1, 2, 3, 4, 6, 7},
    {0, 1, 2, 3, 4, 5, 7},
    {0, 1, 2, 3, 4, 5, 6}
  ]

def kk_10_7_2 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_10_7_2 n

private theorem valid_10_7_2 : validColexWitnesses 7 5 jumps_10_7_2 wits_10_7_2 = true := by
  decide +kernel

theorem kk_10_7_2_le (𝒜 : Finset (Finset (Fin 10)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 10))).Sized 7) :
    kk_10_7_2 𝒜.card ≤ (Finset.shadow^[5] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_10_7_2 wits_10_7_2 valid_10_7_2 𝒜 h𝒜

def jumps_10_7_3 : List (ℕ × ℕ) :=
  [(86, 120), (71, 119), (66, 118), (65, 117), (50, 112), (45, 111), (44, 110), (39, 105), (38, 104), (37, 99), (22, 84), (17, 83), (16, 82), (11, 77), (10, 76), (9, 71), (4, 56), (3, 55), (2, 50), (1, 35)]

private def wits_10_7_3 : List (Finset (Fin 10)) :=
  [
    {0, 1, 2, 3, 7, 8, 9},
    {0, 1, 2, 3, 6, 8, 9},
    {0, 1, 2, 3, 5, 8, 9},
    {0, 1, 2, 3, 4, 8, 9},
    {0, 1, 2, 3, 6, 7, 9},
    {0, 1, 2, 3, 5, 7, 9},
    {0, 1, 2, 3, 4, 7, 9},
    {0, 1, 2, 3, 5, 6, 9},
    {0, 1, 2, 3, 4, 6, 9},
    {0, 1, 2, 3, 4, 5, 9},
    {0, 1, 2, 3, 6, 7, 8},
    {0, 1, 2, 3, 5, 7, 8},
    {0, 1, 2, 3, 4, 7, 8},
    {0, 1, 2, 3, 5, 6, 8},
    {0, 1, 2, 3, 4, 6, 8},
    {0, 1, 2, 3, 4, 5, 8},
    {0, 1, 2, 3, 5, 6, 7},
    {0, 1, 2, 3, 4, 6, 7},
    {0, 1, 2, 3, 4, 5, 7},
    {0, 1, 2, 3, 4, 5, 6}
  ]

def kk_10_7_3 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_10_7_3 n

private theorem valid_10_7_3 : validColexWitnesses 7 4 jumps_10_7_3 wits_10_7_3 = true := by
  decide +kernel

theorem kk_10_7_3_le (𝒜 : Finset (Finset (Fin 10)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 10))).Sized 7) :
    kk_10_7_3 𝒜.card ≤ (Finset.shadow^[4] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_10_7_3 wits_10_7_3 valid_10_7_3 𝒜 h𝒜

def jumps_10_8_3 : List (ℕ × ℕ) :=
  [(25, 120), (19, 119), (18, 118), (12, 112), (11, 111), (10, 105), (4, 84), (3, 83), (2, 77), (1, 56)]

private def wits_10_8_3 : List (Finset (Fin 10)) :=
  [
    {0, 1, 2, 3, 4, 7, 8, 9},
    {0, 1, 2, 3, 4, 6, 8, 9},
    {0, 1, 2, 3, 4, 5, 8, 9},
    {0, 1, 2, 3, 4, 6, 7, 9},
    {0, 1, 2, 3, 4, 5, 7, 9},
    {0, 1, 2, 3, 4, 5, 6, 9},
    {0, 1, 2, 3, 4, 6, 7, 8},
    {0, 1, 2, 3, 4, 5, 7, 8},
    {0, 1, 2, 3, 4, 5, 6, 8},
    {0, 1, 2, 3, 4, 5, 6, 7}
  ]

def kk_10_8_3 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_10_8_3 n

private theorem valid_10_8_3 : validColexWitnesses 8 5 jumps_10_8_3 wits_10_8_3 = true := by
  decide +kernel

theorem kk_10_8_3_le (𝒜 : Finset (Finset (Fin 10)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 10))).Sized 8) :
    kk_10_8_3 𝒜.card ≤ (Finset.shadow^[5] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_10_8_3 wits_10_8_3 valid_10_8_3 𝒜 h𝒜

def jumps_11_7_2 : List (ℕ × ℕ) :=
  [(205, 55), (149, 54), (128, 53), (122, 52), (121, 51), (65, 45), (44, 44), (38, 43), (37, 42), (16, 36), (10, 35), (9, 34), (3, 28), (2, 27), (1, 21)]

private def wits_11_7_2 : List (Finset (Fin 11)) :=
  [
    {0, 1, 2, 3, 4, 9, 10},
    {0, 1, 2, 3, 4, 8, 10},
    {0, 1, 2, 3, 4, 7, 10},
    {0, 1, 2, 3, 4, 6, 10},
    {0, 1, 2, 3, 4, 5, 10},
    {0, 1, 2, 3, 4, 8, 9},
    {0, 1, 2, 3, 4, 7, 9},
    {0, 1, 2, 3, 4, 6, 9},
    {0, 1, 2, 3, 4, 5, 9},
    {0, 1, 2, 3, 4, 7, 8},
    {0, 1, 2, 3, 4, 6, 8},
    {0, 1, 2, 3, 4, 5, 8},
    {0, 1, 2, 3, 4, 6, 7},
    {0, 1, 2, 3, 4, 5, 7},
    {0, 1, 2, 3, 4, 5, 6}
  ]

def kk_11_7_2 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_11_7_2 n

private theorem valid_11_7_2 : validColexWitnesses 7 5 jumps_11_7_2 wits_11_7_2 = true := by
  decide +kernel

theorem kk_11_7_2_le (𝒜 : Finset (Finset (Fin 11)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 11))).Sized 7) :
    kk_11_7_2 𝒜.card ≤ (Finset.shadow^[5] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_11_7_2 wits_11_7_2 valid_11_7_2 𝒜 h𝒜

def jumps_11_8_2 : List (ℕ × ℕ) :=
  [(82, 55), (54, 54), (47, 53), (46, 52), (18, 45), (11, 44), (10, 43), (3, 36), (2, 35), (1, 28)]

private def wits_11_8_2 : List (Finset (Fin 11)) :=
  [
    {0, 1, 2, 3, 4, 5, 9, 10},
    {0, 1, 2, 3, 4, 5, 8, 10},
    {0, 1, 2, 3, 4, 5, 7, 10},
    {0, 1, 2, 3, 4, 5, 6, 10},
    {0, 1, 2, 3, 4, 5, 8, 9},
    {0, 1, 2, 3, 4, 5, 7, 9},
    {0, 1, 2, 3, 4, 5, 6, 9},
    {0, 1, 2, 3, 4, 5, 7, 8},
    {0, 1, 2, 3, 4, 5, 6, 8},
    {0, 1, 2, 3, 4, 5, 6, 7}
  ]

def kk_11_8_2 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_11_8_2 n

private theorem valid_11_8_2 : validColexWitnesses 8 6 jumps_11_8_2 wits_11_8_2 = true := by
  decide +kernel

theorem kk_11_8_2_le (𝒜 : Finset (Finset (Fin 11)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 11))).Sized 8) :
    kk_11_8_2 𝒜.card ≤ (Finset.shadow^[6] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_11_8_2 wits_11_8_2 valid_11_8_2 𝒜 h𝒜

def jumps_11_8_3 : List (ℕ × ℕ) :=
  [(110, 165), (89, 164), (83, 163), (82, 162), (61, 156), (55, 155), (54, 154), (48, 148), (47, 147), (46, 141), (25, 120), (19, 119), (18, 118), (12, 112), (11, 111), (10, 105), (4, 84), (3, 83), (2, 77), (1, 56)]

private def wits_11_8_3 : List (Finset (Fin 11)) :=
  [
    {0, 1, 2, 3, 4, 8, 9, 10},
    {0, 1, 2, 3, 4, 7, 9, 10},
    {0, 1, 2, 3, 4, 6, 9, 10},
    {0, 1, 2, 3, 4, 5, 9, 10},
    {0, 1, 2, 3, 4, 7, 8, 10},
    {0, 1, 2, 3, 4, 6, 8, 10},
    {0, 1, 2, 3, 4, 5, 8, 10},
    {0, 1, 2, 3, 4, 6, 7, 10},
    {0, 1, 2, 3, 4, 5, 7, 10},
    {0, 1, 2, 3, 4, 5, 6, 10},
    {0, 1, 2, 3, 4, 7, 8, 9},
    {0, 1, 2, 3, 4, 6, 8, 9},
    {0, 1, 2, 3, 4, 5, 8, 9},
    {0, 1, 2, 3, 4, 6, 7, 9},
    {0, 1, 2, 3, 4, 5, 7, 9},
    {0, 1, 2, 3, 4, 5, 6, 9},
    {0, 1, 2, 3, 4, 6, 7, 8},
    {0, 1, 2, 3, 4, 5, 7, 8},
    {0, 1, 2, 3, 4, 5, 6, 8},
    {0, 1, 2, 3, 4, 5, 6, 7}
  ]

def kk_11_8_3 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_11_8_3 n

private theorem valid_11_8_3 : validColexWitnesses 8 5 jumps_11_8_3 wits_11_8_3 = true := by
  decide +kernel

theorem kk_11_8_3_le (𝒜 : Finset (Finset (Fin 11)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 11))).Sized 8) :
    kk_11_8_3 𝒜.card ≤ (Finset.shadow^[5] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_11_8_3 wits_11_8_3 valid_11_8_3 𝒜 h𝒜

def jumps_11_9_3 : List (ℕ × ℕ) :=
  [(28, 165), (21, 164), (20, 163), (13, 156), (12, 155), (11, 148), (4, 120), (3, 119), (2, 112), (1, 84)]

private def wits_11_9_3 : List (Finset (Fin 11)) :=
  [
    {0, 1, 2, 3, 4, 5, 8, 9, 10},
    {0, 1, 2, 3, 4, 5, 7, 9, 10},
    {0, 1, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 2, 3, 4, 5, 7, 8, 10},
    {0, 1, 2, 3, 4, 5, 6, 8, 10},
    {0, 1, 2, 3, 4, 5, 6, 7, 10},
    {0, 1, 2, 3, 4, 5, 7, 8, 9},
    {0, 1, 2, 3, 4, 5, 6, 8, 9},
    {0, 1, 2, 3, 4, 5, 6, 7, 9},
    {0, 1, 2, 3, 4, 5, 6, 7, 8}
  ]

def kk_11_9_3 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_11_9_3 n

private theorem valid_11_9_3 : validColexWitnesses 9 6 jumps_11_9_3 wits_11_9_3 = true := by
  decide +kernel

theorem kk_11_9_3_le (𝒜 : Finset (Finset (Fin 11)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 11))).Sized 9) :
    kk_11_9_3 𝒜.card ≤ (Finset.shadow^[6] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_11_9_3 wits_11_9_3 valid_11_9_3 𝒜 h𝒜

def jumps_12_8_2 : List (ℕ × ℕ) :=
  [(286, 66), (202, 65), (174, 64), (167, 63), (166, 62), (82, 55), (54, 54), (47, 53), (46, 52), (18, 45), (11, 44), (10, 43), (3, 36), (2, 35), (1, 28)]

private def wits_12_8_2 : List (Finset (Fin 12)) :=
  [
    {0, 1, 2, 3, 4, 5, 10, 11},
    {0, 1, 2, 3, 4, 5, 9, 11},
    {0, 1, 2, 3, 4, 5, 8, 11},
    {0, 1, 2, 3, 4, 5, 7, 11},
    {0, 1, 2, 3, 4, 5, 6, 11},
    {0, 1, 2, 3, 4, 5, 9, 10},
    {0, 1, 2, 3, 4, 5, 8, 10},
    {0, 1, 2, 3, 4, 5, 7, 10},
    {0, 1, 2, 3, 4, 5, 6, 10},
    {0, 1, 2, 3, 4, 5, 8, 9},
    {0, 1, 2, 3, 4, 5, 7, 9},
    {0, 1, 2, 3, 4, 5, 6, 9},
    {0, 1, 2, 3, 4, 5, 7, 8},
    {0, 1, 2, 3, 4, 5, 6, 8},
    {0, 1, 2, 3, 4, 5, 6, 7}
  ]

def kk_12_8_2 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_12_8_2 n

private theorem valid_12_8_2 : validColexWitnesses 8 6 jumps_12_8_2 wits_12_8_2 = true := by
  decide +kernel

theorem kk_12_8_2_le (𝒜 : Finset (Finset (Fin 12)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 12))).Sized 8) :
    kk_12_8_2 𝒜.card ≤ (Finset.shadow^[6] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_12_8_2 wits_12_8_2 valid_12_8_2 𝒜 h𝒜

def jumps_12_9_2 : List (ℕ × ℕ) :=
  [(101, 66), (65, 65), (57, 64), (56, 63), (20, 55), (12, 54), (11, 53), (3, 45), (2, 44), (1, 36)]

private def wits_12_9_2 : List (Finset (Fin 12)) :=
  [
    {0, 1, 2, 3, 4, 5, 6, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 9, 11},
    {0, 1, 2, 3, 4, 5, 6, 8, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 11},
    {0, 1, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 2, 3, 4, 5, 6, 8, 10},
    {0, 1, 2, 3, 4, 5, 6, 7, 10},
    {0, 1, 2, 3, 4, 5, 6, 8, 9},
    {0, 1, 2, 3, 4, 5, 6, 7, 9},
    {0, 1, 2, 3, 4, 5, 6, 7, 8}
  ]

def kk_12_9_2 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_12_9_2 n

private theorem valid_12_9_2 : validColexWitnesses 9 7 jumps_12_9_2 wits_12_9_2 = true := by
  decide +kernel

theorem kk_12_9_2_le (𝒜 : Finset (Finset (Fin 12)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 12))).Sized 9) :
    kk_12_9_2 𝒜.card ≤ (Finset.shadow^[7] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_12_9_2 wits_12_9_2 valid_12_9_2 𝒜 h𝒜

def jumps_12_9_3 : List (ℕ × ℕ) :=
  [(137, 220), (109, 219), (102, 218), (101, 217), (73, 210), (66, 209), (65, 208), (58, 201), (57, 200), (56, 193), (28, 165), (21, 164), (20, 163), (13, 156), (12, 155), (11, 148), (4, 120), (3, 119), (2, 112), (1, 84)]

private def wits_12_9_3 : List (Finset (Fin 12)) :=
  [
    {0, 1, 2, 3, 4, 5, 9, 10, 11},
    {0, 1, 2, 3, 4, 5, 8, 10, 11},
    {0, 1, 2, 3, 4, 5, 7, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 10, 11},
    {0, 1, 2, 3, 4, 5, 8, 9, 11},
    {0, 1, 2, 3, 4, 5, 7, 9, 11},
    {0, 1, 2, 3, 4, 5, 6, 9, 11},
    {0, 1, 2, 3, 4, 5, 7, 8, 11},
    {0, 1, 2, 3, 4, 5, 6, 8, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 11},
    {0, 1, 2, 3, 4, 5, 8, 9, 10},
    {0, 1, 2, 3, 4, 5, 7, 9, 10},
    {0, 1, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 2, 3, 4, 5, 7, 8, 10},
    {0, 1, 2, 3, 4, 5, 6, 8, 10},
    {0, 1, 2, 3, 4, 5, 6, 7, 10},
    {0, 1, 2, 3, 4, 5, 7, 8, 9},
    {0, 1, 2, 3, 4, 5, 6, 8, 9},
    {0, 1, 2, 3, 4, 5, 6, 7, 9},
    {0, 1, 2, 3, 4, 5, 6, 7, 8}
  ]

def kk_12_9_3 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_12_9_3 n

private theorem valid_12_9_3 : validColexWitnesses 9 6 jumps_12_9_3 wits_12_9_3 = true := by
  decide +kernel

theorem kk_12_9_3_le (𝒜 : Finset (Finset (Fin 12)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 12))).Sized 9) :
    kk_12_9_3 𝒜.card ≤ (Finset.shadow^[6] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_12_9_3 wits_12_9_3 valid_12_9_3 𝒜 h𝒜

def jumps_12_10_3 : List (ℕ × ℕ) :=
  [(31, 220), (23, 219), (22, 218), (14, 210), (13, 209), (12, 201), (4, 165), (3, 164), (2, 156), (1, 120)]

private def wits_12_10_3 : List (Finset (Fin 12)) :=
  [
    {0, 1, 2, 3, 4, 5, 6, 9, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 8, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 8, 9, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 9, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 11},
    {0, 1, 2, 3, 4, 5, 6, 8, 9, 10},
    {0, 1, 2, 3, 4, 5, 6, 7, 9, 10},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 10},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}
  ]

def kk_12_10_3 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_12_10_3 n

private theorem valid_12_10_3 : validColexWitnesses 10 7 jumps_12_10_3 wits_12_10_3 = true := by
  decide +kernel

theorem kk_12_10_3_le (𝒜 : Finset (Finset (Fin 12)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 12))).Sized 10) :
    kk_12_10_3 𝒜.card ≤ (Finset.shadow^[7] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_12_10_3 wits_12_10_3 valid_12_10_3 𝒜 h𝒜

def jumps_13_9_2 : List (ℕ × ℕ) :=
  [(386, 78), (266, 77), (230, 76), (222, 75), (221, 74), (101, 66), (65, 65), (57, 64), (56, 63), (20, 55), (12, 54), (11, 53), (3, 45), (2, 44), (1, 36)]

private def wits_13_9_2 : List (Finset (Fin 13)) :=
  [
    {0, 1, 2, 3, 4, 5, 6, 11, 12},
    {0, 1, 2, 3, 4, 5, 6, 10, 12},
    {0, 1, 2, 3, 4, 5, 6, 9, 12},
    {0, 1, 2, 3, 4, 5, 6, 8, 12},
    {0, 1, 2, 3, 4, 5, 6, 7, 12},
    {0, 1, 2, 3, 4, 5, 6, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 9, 11},
    {0, 1, 2, 3, 4, 5, 6, 8, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 11},
    {0, 1, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 2, 3, 4, 5, 6, 8, 10},
    {0, 1, 2, 3, 4, 5, 6, 7, 10},
    {0, 1, 2, 3, 4, 5, 6, 8, 9},
    {0, 1, 2, 3, 4, 5, 6, 7, 9},
    {0, 1, 2, 3, 4, 5, 6, 7, 8}
  ]

def kk_13_9_2 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_13_9_2 n

private theorem valid_13_9_2 : validColexWitnesses 9 7 jumps_13_9_2 wits_13_9_2 = true := by
  decide +kernel

theorem kk_13_9_2_le (𝒜 : Finset (Finset (Fin 13)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 13))).Sized 9) :
    kk_13_9_2 𝒜.card ≤ (Finset.shadow^[7] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_13_9_2 wits_13_9_2 valid_13_9_2 𝒜 h𝒜

def jumps_13_10_3 : List (ℕ × ℕ) :=
  [(167, 286), (131, 285), (123, 284), (122, 283), (86, 275), (78, 274), (77, 273), (69, 265), (68, 264), (67, 256), (31, 220), (23, 219), (22, 218), (14, 210), (13, 209), (12, 201), (4, 165), (3, 164), (2, 156), (1, 120)]

private def wits_13_10_3 : List (Finset (Fin 13)) :=
  [
    {0, 1, 2, 3, 4, 5, 6, 10, 11, 12},
    {0, 1, 2, 3, 4, 5, 6, 9, 11, 12},
    {0, 1, 2, 3, 4, 5, 6, 8, 11, 12},
    {0, 1, 2, 3, 4, 5, 6, 7, 11, 12},
    {0, 1, 2, 3, 4, 5, 6, 9, 10, 12},
    {0, 1, 2, 3, 4, 5, 6, 8, 10, 12},
    {0, 1, 2, 3, 4, 5, 6, 7, 10, 12},
    {0, 1, 2, 3, 4, 5, 6, 8, 9, 12},
    {0, 1, 2, 3, 4, 5, 6, 7, 9, 12},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 12},
    {0, 1, 2, 3, 4, 5, 6, 9, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 8, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 8, 9, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 9, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 11},
    {0, 1, 2, 3, 4, 5, 6, 8, 9, 10},
    {0, 1, 2, 3, 4, 5, 6, 7, 9, 10},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 10},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}
  ]

def kk_13_10_3 (n : ℕ) : ℕ := K4.Eleven.evalJumps jumps_13_10_3 n

private theorem valid_13_10_3 : validColexWitnesses 10 7 jumps_13_10_3 wits_13_10_3 = true := by
  decide +kernel

theorem kk_13_10_3_le (𝒜 : Finset (Finset (Fin 13)))
    (h𝒜 : (𝒜 : Set (Finset (Fin 13))).Sized 10) :
    kk_13_10_3 𝒜.card ≤ (Finset.shadow^[7] 𝒜).card :=
  evalJumps_colex_sound (by decide) jumps_13_10_3 wits_13_10_3 valid_13_10_3 𝒜 h𝒜

end K4.Double
