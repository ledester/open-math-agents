import OMAReductions.R_mo_468771_R1_H3_R1

/-!
A sharp threshold in the residue class -1 modulo 36.
Below 11^3, a powerful nonsquare must have least prime divisor below 11.
The two possible small primes leave one candidate apiece.
-/
namespace Threshold468771
open OMA.S_mo_468771

theorem lower {n : ℕ} (res : n % 36 = 35) (h : Powerful n) : 1331 ≤ n := by
  by_contra! hi
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hd := Nat.minFac_dvd n
  have sq := h.2 _ hp hd
  have small : n.minFac < 11 := by
    by_contra! large
    obtain ⟨t, eq⟩ := sq
    have dt : t ∣ n := ⟨n.minFac^2, by rw [mul_comm]; exact eq⟩
    have tp := Nat.pos_of_dvd_of_pos dt h.1
    have t2 : 2 ≤ t := by
      by_contra! ht
      rw [show t = 1 by omega, mul_one] at eq
      have residue : n % 4 = 3 := by omega
      have impossible : ∀ r ∈ Finset.range 4, r^2 % 4 ≠ 3 := by decide
      apply impossible (n.minFac % 4) (Finset.mem_range.mpr (by omega))
      rw [← Nat.pow_mod, ← eq, residue]
    have lt := Nat.minFac_le_of_dvd t2 dt
    have prod := Nat.mul_le_mul (Nat.pow_le_pow_left large 2) (large.trans lt)
    omega
  have lo := hp.two_le
  have cases : n.minFac = 5 ∨ n.minFac = 7 := by
    have table : ∀ p ∈ Finset.range 11, Nat.Prime p → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by decide
    rcases table _ (Finset.mem_range.mpr small) hp with e|e|e|e
    · rw [e] at hd; omega
    · rw [e] at hd; omega
    · exact Or.inl e
    · exact Or.inr e
  rcases cases with e|e
  · rw [e] at sq
    change 25 ∣ n at sq
    have hn : n = 575 := by omega
    subst n
    exact (by decide : ¬ 23^2 ∣ 575) (h.2 23 (by decide) (by decide))
  · rw [e] at sq
    change 49 ∣ n at sq
    have hn : n = 539 := by omega
    subst n
    exact (by decide : ¬ 11^2 ∣ 539) (h.2 11 (by decide) (by decide))

theorem sharp : IsLeast {n : ℕ | n % 36 = 35 ∧ Powerful n} 1331 := by
  refine ⟨⟨by decide, by decide, ?_⟩, fun n hn => lower hn.1 hn.2⟩
  intro p hp hd
  have h11 := hp.dvd_of_dvd_pow (show p ∣ 11^3 from hd)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp h11 with h|h
  · exact (hp.ne_one h).elim
  · rw [h]; decide

end Threshold468771

theorem OMA.solution : OMA.R_mo_468771_R1_H3_R1.H1 := by
  intro n hi res triple
  have := Threshold468771.lower res triple.1
  omega
