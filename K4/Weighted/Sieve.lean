import K4.Weighted.Restriction
import Mathlib.Tactic.Ring

namespace K4.Sieve

def star (n : ℕ) := (n-1).choose 3
def hm (n : ℕ) := star n - (n-5).choose 3 + 1
def general (n : ℕ) := star n - (n-4).choose 3 + (n-4)
def demand (n d : ℕ) := n.choose 4 + d * star n
def colors (n d : ℕ) := n - 7 + d
def delta (d : ℕ) := if d = 2 then 1 else 0

theorem general_le (n : ℕ) (hn : 9 ≤ n) : general n ≤ hm n := by
  have h1 : (n-4).choose 3 ≤ star n := Nat.choose_le_choose _ (by omega)
  have hp : (n-4).choose 3 = (n-5).choose 2 + (n-5).choose 3 := by
    rw [show n-4 = (n-5).succ by omega, Nat.choose_succ_succ]
  have hl : n-5 ≤ (n-5).choose 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left (n-5) (show 2 ≤ n-5-1 by omega)
    omega
  unfold hm general
  omega

def p3 (n : ℕ) := n * (n-1) * (n-2)
def p4 (n : ℕ) := n * (n-1) * (n-2) * (n-3)

theorem p3_eq (n : ℕ) : p3 n = 6 * n.choose 3 := by
  rw [show 6 = Nat.factorial 3 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial, p3]
  ring

theorem p4_eq (n : ℕ) : p4 n = 24 * n.choose 4 := by
  rw [show 24 = Nat.factorial 4 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial, p4]
  ring

/-- Clearing the factorials avoids any truncating subtraction in the tail proof. -/
theorem polynomial {n d : ℕ} (hc : demand n d ≤ colors n d * hm n + delta d) :
    p4 n + 4*d*p3 (n-1) + 4*colors n d*p3 (n-5) ≤
      4*colors n d*(p3 (n-1)+6) + 24*delta d := by
  have he : star n + 1 = hm n + (n-5).choose 3 := by
    have hl : (n-5).choose 3 ≤ star n := Nat.choose_le_choose _ (by omega)
    unfold hm
    omega
  rw [p4_eq,p3_eq,p3_eq]
  change 24 * n.choose 4 + 4*d*(6*star n) + 4*colors n d*(6*(n-5).choose 3) ≤
    4*colors n d*(6*star n + 6) + 24*delta d
  calc
    _ = 24 * demand n d + 24 * colors n d * (n-5).choose 3 := by unfold demand; ring
    _ ≤ 24 * (colors n d * hm n + delta d) + 24 * colors n d * (n-5).choose 3 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
    _ = 24 * colors n d * (hm n + (n-5).choose 3) + 24 * delta d := by ring
    _ = _ := by rw [← he]; ring

set_option maxHeartbeats 800000 in
theorem cutoff {n d : ℕ} (hn : 9 ≤ n) (hd : 2 ≤ d)
    (hc : demand n d ≤ colors n d * hm n + delta d) :
    (d = 2 ∧ n < 29) ∨ (d = 3 ∧ n < 25) ∨
    (d = 4 ∧ n < 21) ∨ (d = 5 ∧ n < 16) := by
  have h := polynomial hc
  by_contra hh
  have split : (d = 2 ∧ 29 ≤ n) ∨ (d = 3 ∧ 25 ≤ n) ∨
      (d = 4 ∧ 21 ≤ n) ∨ (d = 5 ∧ 16 ≤ n) ∨ (6 ≤ d ∧ 9 ≤ n) := by omega
  clear hh hc
  rcases split with ⟨rfl,hn'⟩ | ⟨rfl,hn'⟩ | ⟨rfl,hn'⟩ | ⟨rfl,hn'⟩ | ⟨hd',hn'⟩
  all_goals
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hn'
    try obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hd'
    unfold p4 p3 colors delta at h
    simp [Nat.add_comm _ x, Nat.add_sub_assoc, show ∀ y : ℕ, 6+y ≠ 2 by omega] at h
    ring_nf at h
    try omega
  by_cases hx : x ≤ 4
  · have hh : x^2 ≤ 16 := Nat.pow_le_pow_left hx 2
    omega
  · have hh : 5 * x^2 ≤ x^3 := by
      rw [show x^3 = x * x^2 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

end K4.Sieve
