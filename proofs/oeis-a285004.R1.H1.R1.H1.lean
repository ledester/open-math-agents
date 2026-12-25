import OMAReductions.R_oeis_a285004_R1_H1_R1

/-!
The two-step map preserves [0,311]. Below 276 a uniform divisor
count suffices. Only the last 36 inputs require explicit counts.
We use second and shift_two from @kimihiro64's parent R1.
-/
namespace Box285004
open OMA.S_oeis_a285004 OMA.R_oeis_a285004_R1

theorem smallCount {n : ℕ} (hn : n ≤ 311) : d n ≤ 36 := by
  have sub : n.divisors ⊆ Finset.range 18 ∪ (Finset.range 18).image (n / ·) := by
    intro x hx
    obtain ⟨⟨k,hk⟩,nz⟩ := Nat.mem_divisors.mp hx
    by_cases small : x < 18
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr small)
    have h : k < 18 := by
      by_contra! large
      have := Nat.mul_le_mul (show 18 ≤ x by omega) large
      omega
    have kp : 0 < k := by
      by_contra! le
      rw [show k = 0 by omega, Nat.mul_zero] at hk
      contradiction
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr h, by rw [hk, Nat.mul_div_cancel _ kp]⟩)
  unfold d
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left Finset.card_image_le _).trans (by simp)))

private def count (n : ℕ) := ((List.range (n+1)).filter (fun i => n % i == 0)).length

private theorem count_eq (n : ℕ) (hn : 0 < n) : count n = d n := by
  let xs := (List.range (n+1)).filter (fun i => n % i == 0)
  have eq : xs.toFinset = n.divisors := by
    ext i
    simp only [xs, List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
      Nat.mem_divisors, Nat.dvd_iff_mod_eq_zero]
    constructor
    · exact fun h => ⟨h.2, hn.ne'⟩
    · intro h
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h.1)), h.1⟩
  unfold d
  rw [← eq, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem closed {n : ℕ} (hn : n ≤ 311) : s n 2 ≤ 311 := by
  rw [second]
  by_cases low : n ≤ 275
  · have := smallCount hn
    omega
  have check : (List.range 36).all (fun i =>
      let m := 276+i
      let t := m + count m
      decide (t ≤ 311 ∨ t - count t ≤ 311)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp check (n-276) (List.mem_range.mpr (by omega))
  rw [show 276+(n-276) = n by omega] at h
  have hh : n + count n ≤ 311 ∨ n + count n - count (n + count n) ≤ 311 :=
    of_decide_eq_true h
  rw [count_eq n (by omega), count_eq _ (by omega)] at hh
  omega

theorem shift (n i k : ℕ) : s n (k + 2*i) = s (s n (2*i)) k := by
  induction i generalizing n with
  | zero => simp [s]
  | succ i ih =>
    rw [show k+2*(i+1) = k+2*i+2 by omega, shift_two, ih,
      show 2*(i+1) = 2*i+2 by omega, shift_two n (2*i)]

theorem cycles (n : ℕ) (hn : n ≤ 311) : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k+p) = s n k := by
  have bound (i : ℕ) : s n (2*i) ≤ 311 := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [show 2*(i+1) = 2+2*i by omega, shift]
      exact closed ih
  have fail : ¬ Function.Injective (fun i => s n (2*i)) := by
    intro inj
    exact (Set.finite_Iic 311).not_infinite ((Set.infinite_range_of_injective inj).mono
      (by rintro _ ⟨i,rfl⟩; exact bound i))
  have period (i j : ℕ) (lt : i < j) (eq : s n (2*i) = s n (2*j)) : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k+p) = s n k := by
    refine ⟨2*i, 2*j-2*i, by omega, ?_⟩
    intro k hk
    calc
      s n (k + (2*j-2*i)) = s (s n (2*j)) (k-2*i) := by rw [← shift]; congr 1; omega
      _ = s n k := by rw [← eq, ← shift, Nat.sub_add_cancel hk]
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨i,j,he,ne⟩ := fail
  rcases ne.lt_or_gt with h|h
  · exact period i j h he
  · exact period j i h he.symm

end Box285004

theorem OMA.solution : OMA.R_oeis_a285004_R1_H1_R1.H1 := by
  intro n hn _ _
  exact Box285004.cycles n (by omega)

