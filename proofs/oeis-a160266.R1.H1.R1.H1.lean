import OMAReductions.R_oeis_a160266_R1_H1_R1

-- Credit: @ledester
open OMA.S_oeis_a160266

namespace OddOrbit160266

-- The same iterate works for all four residue classes.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem uniform : ∀ n : Fin 302, f^[52] (2 * n.val + 1) = 1 := by
  decide +kernel

-- The requested class needs only 51 steps.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem classOne : ∀ i : Fin 76, f^[51] (2 * (4 * i.val + 1) + 1) = 1 := by
  decide +kernel

end OddOrbit160266

theorem OMA.solution : OMA.R_oeis_a160266_R1_H1_R1.H1 := by
  intro n _ hn h
  have e := OddOrbit160266.classOne ⟨n/4,by omega⟩
  change f^[51] (2 * (4 * (n/4) + 1) + 1) = 1 at e
  rw [show 4 * (n/4) + 1 = n by omega] at e
  exact ⟨51,e⟩
