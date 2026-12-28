import K4.Weighted.Sieve

namespace K4.Sieve

def first (n d h : ℕ) : Prop :=
  demand n d ≤ (colors n d - h) * general n + h * hm n + delta d

def second (n d h r : ℕ) : Prop :=
  demand (n-h+r) (d-r) ≤ (colors n d - h) * general (n-h+r) + h + delta d

def survivor (n d h r : ℕ) : Prop :=
  (d = 2 ∧ r = 0 ∧ 12 ≤ n-h+r ∧ n-h+r ≤ 15 ∧ h + delta d ≤ 29-(n-h+r)) ∨
  (d = 4 ∧ r = 4 ∧ 14 ≤ n ∧ n ≤ 16 ∧ h = n-6 ∧ n-h+r = 10)

instance (n d h : ℕ) : Decidable (first n d h) := by unfold first; infer_instance
instance (n d h r : ℕ) : Decidable (second n d h r) := by unfold second; infer_instance
instance (n d h r : ℕ) : Decidable (survivor n d h r) := by unfold survivor; infer_instance

set_option maxHeartbeats 8000000 in
private theorem bounded :
    ∀ n : Fin 29, 9 ≤ n.val →
    ∀ d : Fin 6, 2 ≤ d.val →
    ∀ h : Fin 27, h.val ≤ colors n.val d.val → first n.val d.val h.val →
    ∀ r : Fin 6, r.val ≤ d.val → r.val ≤ h.val → (d.val ≤ 3 → r.val = 0) →
    9 ≤ n.val-h.val+r.val → second n.val d.val h.val r.val →
    survivor n.val d.val h.val r.val := by decide +kernel

theorem first_coarse {n d h : ℕ} (hn : 9 ≤ n) (hh : h ≤ colors n d)
    (h1 : first n d h) : demand n d ≤ colors n d * hm n + delta d := by
  have hl := Nat.mul_le_mul_left (colors n d - h) (general_le n hn)
  unfold first at h1
  apply h1.trans
  apply Nat.add_le_add_right
  exact (Nat.add_le_add_right hl _).trans (by rw [← Nat.add_mul, Nat.sub_add_cancel hh])

/-- The last two inequalities, with r = D - e. No bound on n or d is assumed. -/
theorem final_table {n d h r : ℕ} (hn : 9 ≤ n) (hd : 2 ≤ d)
    (hh : h ≤ colors n d) (hr : r ≤ d) (hrh : r ≤ h) (hs : d ≤ 3 → r = 0)
    (hv : 9 ≤ n-h+r) (h1 : first n d h) (h2 : second n d h r) :
    survivor n d h r := by
  have hc := cutoff hn hd (first_coarse hn hh h1)
  have ht : h < 27 := by unfold colors at hh; omega
  exact bounded ⟨n,by omega⟩ hn ⟨d,by omega⟩ hd ⟨h,ht⟩ hh h1 ⟨r,by omega⟩ hr hrh hs hv h2

end K4.Sieve
