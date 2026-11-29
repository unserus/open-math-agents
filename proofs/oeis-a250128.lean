import OMAStatements.S_oeis_a250128

/-! Credit: @unserus

With g m = geometricSum (history m) and w m = weightedRows (history m):
g (m+1) = a (m+1) + 2 g m, w (m+1) = a (m+1) + 3 g m, and a (m+2) = firstRow (m+2) + 3 w m.
By induction 3 g n = 2 w n + a n, which with firstRow (n+3) = 2 firstRow (n+2) gives the
recurrence by linear arithmetic. -/

namespace OMAA250128Helpers
open OMA.S_oeis_a250128

def g (m : Nat) : Nat := geometricSum (history m)
def w (m : Nat) : Nat := weightedRows (history m)

theorem a_succ (m : Nat) :
    a (m + 1) = firstRow (m + 1) + 3 * weightedRows (history m).tail := by
  simp [a, history]

theorem g_succ (m : Nat) : g (m + 1) = a (m + 1) + 2 * g m := by
  simp [g, a, history, geometricSum]

theorem w_succ (m : Nat) : w (m + 1) = a (m + 1) + 3 * g m := by
  simp [w, g, a, history, weightedRows]

theorem inv : ∀ n, 3 * g n = 2 * w n + a n
  | 0 => by simp [g, w, a, history, geometricSum, weightedRows]
  | m + 1 => by
    rw [g_succ, w_succ]
    omega

end OMAA250128Helpers

open OMAA250128Helpers OMA.S_oeis_a250128 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250128.main := by
  intro n
  have h3 : a (n + 3) = firstRow (n + 3) + 3 * w (n + 1) := by
    rw [show n + 3 = (n + 2) + 1 by omega, a_succ]; simp [w, history]
  have h2 : a (n + 2) = firstRow (n + 2) + 3 * w n := by
    rw [show n + 2 = (n + 1) + 1 by omega, a_succ]; simp [w, history]
  have hf : firstRow (n + 3) = 2 * firstRow (n + 2) := rfl
  have hw := w_succ n
  have hi := inv n
  omega
