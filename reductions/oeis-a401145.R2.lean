import OMAStatements.S_oeis_a401145

/-!
A401145 via a covering problem for squares and pronic numbers.
For a split about the midpoint, the candidate prime is C - t² or
C - t(t+1). Every composite candidate has a prime factor at most m or m+1 respectively
since the candidate is strictly below (m+1)² for even inputs and
(m+2)² for odd inputs (the odd case can also need m+1).
The two-part strategy was suggested in the public A401145 desk notes.
The finite check for 2 follows @jarrettbranch's R1.
-/
namespace OMA.R_oeis_a401145_R2

def H1 : Prop := ∀ m : ℕ, 16 < m →
  ∃ t : ℕ, 0 < t ∧ t < m ∧ ∀ p : ℕ, p.Prime → p ≤ m →
    (m^2 + 2*m) % p ≠ t^2 % p

def H2 : Prop := ∀ m : ℕ, 16 < m →
  ∃ t : ℕ, t < m ∧ ∀ p : ℕ, p.Prime → p ≤ m+1 →
    (m^2 + 3*m + 1) % p ≠ (t*(t+1)) % p

theorem sieve {v b c u : ℕ} (hv : 2 ≤ v) (cap : v < (b+1)^2)
    (he : c = u + v) (avoid : ∀ p : ℕ, p.Prime → p ≤ b → c % p ≠ u % p) :
    v.Prime := by
  by_contra hn
  have hs := (Nat.minFac_sq_le_self (by omega : 0 < v) hn).trans_lt cap
  have hb : v.minFac ≤ b := by
    by_contra! h
    exact hs.not_ge (Nat.pow_le_pow_left h 2)
  apply avoid _ (Nat.minFac_prime (by omega)) hb
  rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd v), Nat.add_zero,
    Nat.mod_mod]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem smallPairs (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 33) :
    ∃ x : ℕ, 0 < x ∧ 2*x < n ∧ (n + x*(n-x)).Prime := by
  let xs : List ℕ := [1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 3, 3, 1, 1, 2, 5, 1, 3, 1, 1, 3, 1, 2, 5, 1, 3, 2, 1, 1, 5, 4]
  have check : (List.range 31).all (fun i =>
      let x := xs[i]!
      let a := i + 3
      decide (0 < x ∧ 2*x < a ∧ (a + x*(a-x)).Prime)) = true := by
    unfold xs
    decide +kernel
  have h := List.all_eq_true.mp check (n-3) (List.mem_range.mpr (by omega))
  change decide (0 < xs[n-3]! ∧ 2*xs[n-3]! < n-3+3 ∧ (n-3+3 + xs[n-3]!*(n-3+3-xs[n-3]!)).Prime) = true at h
  rw [Nat.sub_add_cancel lo] at h
  exact ⟨_, of_decide_eq_true h⟩

theorem splitPair (evenCase : H1) (oddCase : H2) (n : ℕ) (lo : 3 ≤ n) :
    ∃ x : ℕ, 0 < x ∧ 2*x < n ∧ (n + x*(n-x)).Prime := by
  by_cases small : n ≤ 33
  · exact smallPairs n lo small
  obtain ⟨m, hm, rfl | rfl⟩ : ∃ m : ℕ, 16 < m ∧ (n = 2*m ∨ n = 2*m+1) :=
    ⟨n/2, by omega, by omega⟩
  · obtain ⟨t, ht, h, avoid⟩ := evenCase m hm
    refine ⟨m-t, by omega, by omega, ?_⟩
    rw [show 2*m-(m-t) = m+t by omega]
    have eq : m^2 + 2*m = t^2 + (2*m+(m-t)*(m+t)) := by
      have hh : m-t+t = m := by omega
      nlinarith [congrArg (fun z => z*m) hh, congrArg (fun z => z*t) hh]
    apply sieve (by omega) _ eq avoid; nlinarith
  · obtain ⟨t, h, avoid⟩ := oddCase m hm
    refine ⟨m-t, by omega, by omega, ?_⟩
    rw [show 2*m+1-(m-t) = m+t+1 by omega]
    have eq : m^2 + 3*m + 1 = t*(t+1) + (2*m+1+(m-t)*(m+t+1)) := by
      have hh : m-t+t = m := by omega
      nlinarith [congrArg (fun z => z*m) hh, congrArg (fun z => z*t) hh]
    apply sieve (by omega) _ eq avoid; nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401145.main := by
  intro ev od n hn
  constructor
  · rintro ⟨s, hs, hsum, hp⟩ rfl
    have sub : s ⊆ Finset.Icc 1 2 := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨hs x hx, hsum ▸ Finset.single_le_sum (fun i _ => Nat.zero_le i) hx⟩
    have check : ∀ s ∈ (Finset.Icc 1 2).powerset,
        ∑ x ∈ s, x = 2 → ¬ Nat.Prime (2 + ∏ x ∈ s, x) := by decide
    exact check s (Finset.mem_powerset.mpr sub) hsum hp
  · intro ne
    by_cases one : n = 1
    · subst n
      exact ⟨{1}, by simp, by simp, by norm_num⟩
    obtain ⟨x, hx, h, hp⟩ := splitPair ev od n (by omega)
    have diff : x ≠ n-x := by omega
    refine ⟨{x, n-x}, ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      intro y hy
      omega
    · simp [diff, Nat.add_sub_of_le (show x ≤ n by omega)]
    · simpa [diff] using hp

end OMA.R_oeis_a401145_R2

