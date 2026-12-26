import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1

/-!
Finite branch of @bigdegenenergy's reduction of MO 326123.
Unlike the preceding interval, this certificate needs no compositeness sieve.
All 50000 integers in this progression already fail the square test.
-/
namespace Square326123

private def valid (b j : ℕ) : Bool :=
  let p := 200003 + 8 * (100*b+j)
  decide ((2 ^ ((p-1)/2) + 1) % (p^2) ≠ 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check (b : ℕ) (hb : b < 500) :
    (List.range 100).all (valid b) = true := by
  interval_cases b <;> decide +kernel

theorem square (p : ℕ) (lo : 200000 ≤ p) (hi : p < 600000) (r : p % 8 = 3) :
    ¬ p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1 := by
  let k := (p - 200003) / 8
  have eq : 200003 + 8 * (100 * (k/100) + k%100) = p := by
    dsimp [k]
    omega
  have h := List.all_eq_true.mp (check (k/100) (by dsimp [k]; omega))
    (k%100) (List.mem_range.mpr (by omega))
  unfold valid at h
  rw [eq] at h
  exact fun hd => of_decide_eq_true h (Nat.mod_eq_zero_of_dvd hd)

end Square326123

theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p _ lo hi r hd
  exact Square326123.square p lo hi r (dvd_trans (pow_dvd_pow p (by decide : 2 ≤ 3)) hd)

