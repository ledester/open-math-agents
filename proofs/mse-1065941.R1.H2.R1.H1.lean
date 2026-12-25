import OMAReductions.R_mse_1065941_R1_H2_R1

/-!
A primorial bound for the branch coprime to six of Lehmer's problem.
Replace a large prime by an omitted smaller one. This reduces the product
and can only decrease the ratio of the totient to the input. Below the
product of the first seven eligible primes the first six therefore suffice.
-/
namespace Six1065941
open Finset

private def base : Finset ℕ := {5,7,11,13,17,19}

private def weight (s : Finset ℕ) := ∏ p ∈ s, p
private def reduced (s : Finset ℕ) := ∏ p ∈ s, (p-1)

private theorem small (s : Finset ℕ) (h : s ⊆ base) :
    weight s < 2 * reduced s := by
  have gap : weight base < 2 * reduced base := by decide +kernel
  have le : reduced (base \ s) ≤ weight (base \ s) :=
    Finset.prod_le_prod' (fun i _ => Nat.sub_le i 1)
  have hw : weight (base \ s) * weight s = weight base := prod_sdiff h
  have hr : reduced (base \ s) * reduced s = reduced base := prod_sdiff h
  by_contra! bad
  apply gap.not_ge
  rw [← hr, ← hw, mul_left_comm]
  exact Nat.mul_le_mul le bad

private theorem compare (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p)
    (limit : weight s < 37182145) : weight s < 2 * reduced s := by
  by_cases sub : s ⊆ base
  · exact small s sub
  obtain ⟨p, hp, out⟩ := Finset.not_subset.mp sub
  have big : 23 ≤ p := by
    have h := hs p hp
    by_contra! lt
    have tab : ∀ x ∈ Finset.range 23, Nat.Prime x → 5 ≤ x → x ∈ base := by decide
    exact out (tab p (mem_range.mpr lt) h.1 h.2)
  let r := s.erase p
  have pw : p * weight r = weight s := mul_prod_erase s (fun x => x) hp
  have pr : (p-1) * reduced r = reduced s := mul_prod_erase s (fun x => x-1) hp
  have pos : 0 < weight r := Finset.prod_pos fun i hi =>
    (hs i (mem_of_mem_erase hi)).1.pos
  have miss : ¬ base ⊆ r := by
    intro h
    have hd : weight base ∣ weight r := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) h
    have hmin := Nat.le_of_dvd pos hd
    rw [show weight base = 1616615 by decide +kernel] at hmin
    have := Nat.mul_le_mul big hmin
    omega
  obtain ⟨q,hq,absent⟩ := Finset.not_subset.mp miss
  have test : ∀ x ∈ base, Nat.Prime x ∧ 5 ≤ x ∧ x ≤ 19 := by decide
  obtain ⟨qp,ql,qh⟩ := test q hq
  have qw : weight (insert q r) = q * weight r := by unfold weight; rw [Finset.prod_insert absent]
  have qr : reduced (insert q r) = (q-1) * reduced r := by unfold reduced; rw [Finset.prod_insert absent]
  have decrease : weight (insert q r) < weight s := by
    rw [qw, ← pw]
    exact Nat.mul_lt_mul_of_pos_right (by omega) pos
  have hh : ∀ x ∈ insert q r, x.Prime ∧ 5 ≤ x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨qp,ql⟩
    · exact hs x (mem_of_mem_erase hx)
  have ih := compare (insert q r) hh (decrease.trans limit)
  rw [qw, qr] at ih
  rw [← pw, ← pr]
  have ratio : p * (q-1) ≤ q * (p-1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_one,
      Nat.mul_comm p q]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := q)
  calc
    q * (p * weight r) = p * (q * weight r) := by ring
    _ < p * (2 * ((q-1) * reduced r)) := Nat.mul_lt_mul_of_pos_left ih (by omega)
    _ = (p * (q-1)) * (2 * reduced r) := by ring
    _ ≤ (q * (p-1)) * (2 * reduced r) := Nat.mul_le_mul_right _ ratio
    _ = q * (2 * ((p-1) * reduced r)) := by ring
termination_by weight s
decreasing_by exact decrease

theorem prime_of_small {n : ℕ} (hn : 1 < n) (odd : Odd n) (three : ¬ 3 ∣ n)
    (hi : n < 37182145) (div : n.totient ∣ n - 1) : n.Prime := by
  have pos : 0 < n := by omega
  have hs : ∀ p ∈ n.primeFactors, p.Prime ∧ 5 ≤ p := by
    intro p hp
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨pr, ?_⟩
    have lo := pr.two_le
    by_contra! h
    interval_cases p
    · exact odd.not_two_dvd_nat hd
    · exact three hd
    · exact (by decide : ¬ Nat.Prime 4) pr
  have hle : weight n.primeFactors ≤ n := Nat.le_of_dvd pos n.prod_primeFactors_dvd
  have gap := compare _ hs (hle.trans_lt hi)
  have eq : n.totient * weight n.primeFactors = n * reduced n.primeFactors :=
    Nat.totient_mul_prod_primeFactors n
  have lower : n < 2 * n.totient := by
    have h := Nat.mul_lt_mul_of_pos_left gap pos
    rw [mul_left_comm n 2, ← eq, ← mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_right h
  apply (Nat.totient_eq_iff_prime pos).mp
  obtain ⟨k,hk⟩ := div
  have ht := Nat.totient_lt n hn
  by_cases h : k ≤ 1
  · have := Nat.mul_le_mul_left n.totient h
    omega
  have := Nat.mul_le_mul_left n.totient (show 2 ≤ k by omega)
  omega

end Six1065941

theorem OMA.solution : OMA.R_mse_1065941_R1_H2_R1.H1 := by
  intro n hi ho hn _ h3 hd
  exact Six1065941.prime_of_small hn ho h3 (by omega) hd

