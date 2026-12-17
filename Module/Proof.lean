import Lean

theorem certificate_budget_bound
    (n c B s d v : Nat)
    (hcost : n ≤ c)
    (hbudget : c ≤ B)
    (hcert : s ≤ n * d ^ v) :
    s ≤ B * d ^ v := by
  have hnb : n ≤ B := by omega
  calc
    s ≤ n * d ^ v := hcert
    _ ≤ B * d ^ v := by
      exact Nat.mul_le_mul hnb (by simp)