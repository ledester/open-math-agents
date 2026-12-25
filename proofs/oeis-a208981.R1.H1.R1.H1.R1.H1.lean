import OMAReductions.R_oeis_a208981_R1_H1_R1_H1_R1

namespace Orbit208981
open OMA.S_oeis_a208981

-- Beyond the initial check there is no enumeration of times.
theorem stays {x : ℕ} (h : x = 1 ∨ x = 2 ∨ x = 4) (k : ℕ) :
    collatz^[k] x = 1 ∨ collatz^[k] x = 2 ∨ collatz^[k] x = 4 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem enter (i : ℕ) (hi : i < 64) :
    let x := collatz^[180] (16*i+7)
    x = 1 ∨ x = 2 ∨ x = 4 := by
  have table : (List.range 64).all (fun j =>
      let y := collatz^[180] (16*j+7)
      decide (y = 1 ∨ y = 2 ∨ y = 4)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table i (List.mem_range.mpr hi))

theorem tail (n : ℕ) (hn : n ≤ 1023) (hr : n % 16 = 7) :
    Set.Ici 180 ⊆ {k : ℕ | collatz^[k] n ≤ 4} := by
  have h := enter (n/16) (by omega)
  rw [show 16*(n/16)+7 = n by omega] at h
  intro k hk
  change 180 ≤ k at hk
  change collatz^[k] n ≤ 4
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, Function.iterate_add_apply]
  rcases stays h j with hp | hp | hp <;> omega

end Orbit208981

theorem OMA.solution : OMA.R_oeis_a208981_R1_H1_R1_H1_R1.H1 := by
  intro n hn hr
  exact ⟨4, (Set.Ici_infinite 180).mono (Orbit208981.tail n (by omega) hr)⟩
