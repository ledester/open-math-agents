import OMAReductions.R_oeis_a285004_R1_H2_R1

/-!
A common period certificate for Spiro's divisor iteration.
We certify the divisor counts once and use them to compare times 10 and 22.
The parent R1 by @kimihiro64 supplies the two-step identity and shift.
-/
namespace Period285004
open OMA.S_oeis_a285004 OMA.R_oeis_a285004_R1

private def counts : List (List ℕ) := [
  [0, 1, 2, 2, 3, 2, 4, 2, 4, 3, 4, 2, 6, 2, 4, 4],
  [5, 2, 6, 2, 6, 4, 4, 2, 8, 3, 4, 4, 6, 2, 8, 2],
  [6, 4, 4, 4, 9, 2, 4, 4, 8, 2, 8, 2, 6, 6, 4, 2],
  [10, 3, 6, 4, 6, 2, 8, 4, 8, 4, 4, 2, 12, 2, 4, 6],
  [7, 4, 8, 2, 6, 4, 8, 2, 12, 2, 4, 6, 6, 4, 8, 2],
  [10, 5, 4, 2, 12, 4, 4, 4, 8, 2, 12, 4, 6, 4, 4, 4],
  [12, 2, 6, 6, 9, 2, 8, 2, 8, 8, 4, 2, 12, 2, 8, 4],
  [10, 2, 8, 4, 6, 6, 4, 4, 16, 3, 4, 4, 6, 4, 12, 2],
  [8, 4, 8, 2, 12, 4, 4, 8, 8, 2, 8, 2, 12, 4, 4, 4],
  [15, 4, 4, 6, 6, 2, 12, 2, 8, 6, 8, 4, 12, 2, 4, 4],
  [12, 4, 10, 2, 6, 8, 4, 2, 16, 3, 8, 6, 6, 2, 8, 6],
  [10, 4, 4, 2, 18, 2, 8, 4, 8, 4, 8, 4, 6, 8, 8, 2],
  [14, 2, 4, 8, 9, 2, 12, 2, 12, 4, 4, 4, 12, 4, 4, 6],
  [10, 4, 16, 2, 6, 4, 4, 4, 16, 4, 4, 4, 12, 4, 8, 2],
  [12, 9, 4, 2, 12, 2, 8, 8, 8, 2, 12, 4, 6, 4, 8, 2],
  [20, 2, 6, 6, 6, 6, 8, 4, 8, 4, 8, 2, 18, 4, 4, 8],
  [9, 2, 8, 4, 12, 6, 4, 2, 16, 4, 8, 4, 6, 2, 16, 2],
  [10, 8, 4, 6, 12, 2, 4, 6, 16, 2, 8, 2, 6, 8, 8, 4],
  [18, 3, 8, 4, 6, 2, 12, 4, 8, 8, 4, 4, 18, 4, 4, 4],
  [10, 4, 12, 2, 12, 4, 8, 2, 16, 2, 4, 12, 6, 2, 8, 4],
  [14]]

private def lookup (n : ℕ) := (counts[n/16]!)[n%16]!

private def count (n : ℕ) := ((List.range (n+1)).filter (fun i => n % i == 0)).length

private theorem count_eq (n : ℕ) (hn : 0 < n) : count n = d n := by
  let xs := (List.range (n+1)).filter (fun i => n % i == 0)
  have eq : xs.toFinset = n.divisors := by
    ext i
    simp only [xs, List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
      Nat.mem_divisors, Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => ⟨h.2, hn.ne'⟩,
      fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h.1)), h.1⟩⟩
  unfold d
  rw [← eq, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem checked (n : ℕ) (hn : n ≤ 320) : lookup n = d n := by
  by_cases zero : n = 0
  · subst n
    change 0 = d 0
    simp [d]
  have blocks (b : ℕ) (hb : b < 20) :
      (List.range 16).all (fun j =>
        let x := 16*b+j+1
        decide (lookup x = count x)) = true := by
    interval_cases b <;> decide +kernel
  have h := List.all_eq_true.mp (blocks ((n-1)/16) (by omega)) ((n-1)%16)
    (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact (of_decide_eq_true h).trans (count_eq n (by omega))

-- Outside the cache the original definition is retained, so the
-- simulation lemma needs no hypothesis on intermediate values.
private def fast (n : ℕ) := if n ≤ 320 then lookup n else d n

private def jump (n : ℕ) := n + fast n - fast (n + fast n)

private theorem simulate (i n : ℕ) : s n (2*i) = jump^[i] n := by
  have agree : fast = d := by
    funext x
    unfold fast
    split
    · exact checked x (by assumption)
    · rfl
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+2 by omega, shift_two n (2*i), ih,
      Function.iterate_succ_apply, second]
    simp only [jump, agree]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem meet (n : ℕ) (hn : n ≤ 311) : s n 22 = s n 10 := by
  have blocks (b : ℕ) (hb : b < 13) :
      (List.range 24).all (fun j =>
        let x := 24*b+j
        decide (jump^[11] x = jump^[5] x)) = true := by
    interval_cases b <;> decide +kernel
  have h := List.all_eq_true.mp (blocks (n/24) (by omega)) (n%24)
    (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at h
  exact (simulate 11 n).trans ((of_decide_eq_true h).trans (simulate 5 n).symm)

theorem period (n : ℕ) (hn : n ≤ 311) (k : ℕ) (hk : 10 ≤ k) : s n (k+12) = s n k := by
  induction k, hk using Nat.le_induction with
  | base => exact meet n hn
  | succ k _ ih =>
    rw [show k.succ + 12 = (k+12)+1 by omega]
    conv_lhs => rw [s]
    conv_rhs => rw [s]
    rw [ih,
      show (k+12)%2 = k%2 by omega]

end Period285004

theorem OMA.solution : OMA.R_oeis_a285004_R1_H2_R1.H1 := by
  intro n hn _ _
  exact ⟨10,12,by decide,Period285004.period n (by omega)⟩

