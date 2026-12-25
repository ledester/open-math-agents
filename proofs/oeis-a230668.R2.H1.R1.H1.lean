import OMAReductions.R_oeis_a230668_R2_H1_R1

namespace Shift230668
open OMA.S_oeis_a230668

-- The next odd multiple of three passing the Fermat test is 561.
-- Only 92 residues are needed, independently of squarefreeness.
theorem obstruction (k : ℕ) (hk : k < 92) : ¬ Good (6*k+9) := by
  have table : (List.range 92).all (fun j =>
      decide (2^(6*j+8) % (6*j+9) ≠ 1)) = true := by
    decide +kernel
  have bad : 2^(6*k+8) % (6*k+9) ≠ 1 :=
    of_decide_eq_true (List.all_eq_true.mp table k (List.mem_range.mpr hk))
  rintro (hp | ⟨_, h⟩)
  · have hd : 3 ∣ 6*k+9 := ⟨2*k+3, by ring⟩
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · rw [show 6*k+9-1 = 6*k+8 by omega] at h
    exact bad h

theorem noRun (m : ℕ) (hi : m ≤ 551) (ho : Odd m)
    (run : ∀ i < 5, Good (m + 2*i)) : False := by
  obtain ⟨x, hx⟩ := ho
  by_cases h : m ≤ 3
  · rcases (show m = 1 ∨ m = 3 by omega) with rfl | rfl
    · exact (show ¬ Good 1 by unfold Good; decide) (run 0 (by decide))
    · exact obstruction 0 (by decide) (run 3 (by decide))
  obtain ⟨i, hi', he⟩ : ∃ i : ℕ, i ≤ 2 ∧ m + 2*i = 6*((m-5)/6)+9 := by
    rcases (show (m-5)%6 = 0 ∨ (m-5)%6 = 2 ∨ (m-5)%6 = 4 by omega) with a|a|a
    · exact ⟨2, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨0, by decide, by omega⟩
  have good := run i (by omega)
  rw [he] at good
  exact obstruction _ (by omega) good

end Shift230668

theorem OMA.solution : OMA.R_oeis_a230668_R2_H1_R1.H1 := by
  intro m hi ho _ run
  exact (Shift230668.noRun m (by omega) ho run).elim
