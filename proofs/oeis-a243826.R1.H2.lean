import OMAReductions.R_oeis_a243826_R1

-- Credit: @ledester
open OMA.S_oeis_a243826 Finset

namespace Crossword243826

private def start (f : ℕ → Bool) (j : ℕ) : Prop :=
  f j = true ∧ (j = 0 ∨ f (j-1) = false)

private theorem wh {n : ℕ} (g : Grid n) (i j : Fin n) :
    white g i j = g (i,j) := by simp [white,i.isLt,j.isLt]

private theorem inside {n : ℕ} {g : Grid n} {i j : ℕ} (h : white g i j = true) :
    i < n ∧ j < n := by
  unfold white at h
  split at h <;> simp_all only [Bool.false_eq_true]
  split at h <;> simp_all

private theorem ac {n : ℕ} (g : Grid n) (i j : Fin n) :
    across g (i,j) = true ↔ start (white g i) j := by
  simp [across,start,wh]

private theorem dn {n : ℕ} (g : Grid n) (i j : Fin n) :
    down g (i,j) = true ↔ start (fun r => white g r j) i := by
  simp [down,start,wh]

private theorem spacing {f : ℕ → Bool} {j l : ℕ}
    (a : start f j) (b : start f l)
    (h : f (j+1) = true ∧ f (j+2) = true)
    (g : f (l+1) = true ∧ f (l+2) = true) (e : j/4 = l/4) : j=l := by
  have aux {x y : ℕ} (u : start f x) (v : start f y)
      (w : f (x+1) = true ∧ f (x+2) = true) (p : x/4 = y/4) : y ≤ x := by
    by_contra! lt
    have z := v.2.resolve_left (by omega)
    rcases (show y-1=x ∨ y-1=x+1 ∨ y-1=x+2 by omega) with d|d|d <;>
      rw [d] at z <;> simp [u.1,w.1,w.2] at z
  exact le_antisymm (aux b a g e.symm) (aux a b h e)

-- The colors along either axis are 333, repeated 0123 blocks, then 000.
private def col (n j : ℕ) := if j < 3 then 3 else if n ≤ j+3 then 0 else (j+1)%4
private def perm (a : ℕ) := if a=0 then 1 else if a=1 then 3 else if a=2 then 0 else 2
private def inv (a : ℕ) := if a=0 then 2 else if a=1 then 0 else if a=2 then 3 else 1
private def board (n : ℕ) : Grid n := fun p => decide (perm (col n p.1) ≠ col n p.2)
private def line (n a j : ℕ) : Bool := decide (j < n ∧ col n j ≠ a)

private theorem cb (n j : ℕ) : col n j < 4 := by unfold col; split_ifs <;> omega
private theorem pb (a : ℕ) : perm a < 4 := by unfold perm; split_ifs <;> decide
private theorem ib (a : ℕ) : inv a < 4 := by unfold inv; split_ifs <;> decide

private theorem inverse {x y : ℕ} (hx : x < 4) (hy : y < 4) : perm x = y ↔ x = inv y := by
  interval_cases x <;> interval_cases y <;> decide

private theorem rowEq {n : ℕ} (i : Fin n) : white (board n) i = line n (perm (col n i)) := by
  funext j
  by_cases h : j < n <;> simp [white,board,line,i.isLt,h,ne_comm]

private theorem columnEq {n : ℕ} (j : Fin n) :
    (fun i => white (board n) i j) = line n (inv (col n j)) := by
  funext i
  by_cases h : i < n <;> simp [white,board,line,j.isLt,h,inverse (cb n i) (cb n j)]

private theorem reversal {n i : ℕ} (hn : 6 ≤ n) (hm : n%4=2) (hi : i<n) :
    col n (n-1-i) = 3-col n i := by
  unfold col
  split_ifs <;> omega

private theorem symmetry {n : ℕ} (hn : 6 ≤ n) (hm : n%4=2) (p : Fin n × Fin n) :
    board n p = white (board n) (n-1-p.1.val) (n-1-p.2.val) := by
  have aux (x y : ℕ) (hx : x<4) (hy : y<4) : perm x ≠ y ↔ perm (3-x) ≠ 3-y := by
    interval_cases x <;> interval_cases y <;> decide
  simp only [white, dif_pos (show n-1-p.1.val < n by omega),
    dif_pos (show n-1-p.2.val < n by omega),board,reversal hn hm p.1.isLt,reversal hn hm p.2.isLt]
  exact decide_eq_decide.mpr (aux _ _ (cb _ _) (cb _ _))

-- The first run starts at 0 or 3. Subsequent starts occupy position a of each block.
private theorem starts {n a j : ℕ} (hn : 6 ≤ n) (hm : n%4=2) (ha : a<4) :
    start (line n a) j ↔
    (j=0 ∧ a≠3) ∨ (j=3 ∧ a=3) ∨ (4≤j ∧ j+3≤n ∧ j%4=a) := by
  simp [start,line]
  unfold col
  split_ifs <;> omega

private theorem longRun {n a j : ℕ} (hn : 6 ≤ n) (hm : n%4=2) (ha : a<4)
    (h : start (line n a) j) : line n a (j+1) = true ∧ line n a (j+2) = true := by
  rw [starts hn hm ha] at h
  simp [line]
  unfold col
  split_ifs <;> omega

private theorem hit {n a t : ℕ} (hn : 6 ≤ n) (hm : n%4=2) (ha : a<4)
    (ht : t < (n+1)/4) : ∃ j : Fin n, start (line n a) j ∧ j.val/4=t := by
  by_cases z : t=0
  · by_cases q : a=3
    · exact ⟨⟨3,by omega⟩,(starts hn hm ha).mpr (.inr (.inl ⟨rfl,q⟩)),by simp [z]⟩
    · exact ⟨⟨0,by omega⟩,(starts hn hm ha).mpr (.inl ⟨rfl,q⟩),by simp [z]⟩
  · refine ⟨⟨4*t+a,by omega⟩,(starts hn hm ha).mpr (.inr (.inr ?_)),?_⟩ <;> dsimp <;> omega


private theorem acrossUpper {n : ℕ} {g : Grid n} (h : legal g) :
    (univ.filter (fun p => across g p = true)).card ≤ n*((n+1)/4) := by
  let T := (univ : Finset (Fin n)) ×ˢ range ((n+1)/4)
  have ct : T.card = n*((n+1)/4) := by simp [T]
  rw [← ct]
  apply card_le_card_of_injOn (fun p => (p.1,p.2.val/4))
  · rintro ⟨i,j⟩ u
    have hu := (mem_filter.mp u).2
    have w := (inside (h.2.1 _ hu).2).2
    change j.val+2 < n at w
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (show j.val/4 < (n+1)/4 by omega)⟩
  · rintro ⟨i,j⟩ u ⟨m,l⟩ v e
    change (i,j.val/4)=(m,l.val/4) at e
    obtain ⟨rfl,d⟩ := Prod.mk.inj e
    have hu := (mem_filter.mp u).2
    have hv := (mem_filter.mp v).2
    have dj := spacing ((ac g _ _).mp hu) ((ac g _ _).mp hv) (h.2.1 _ hu) (h.2.1 _ hv) d
    rw [Fin.ext dj]

private theorem acrossLower {n : ℕ} (hn : 6 ≤ n) (hm : n%4=2) :
    n*((n+1)/4) ≤ (univ.filter (fun p => across (board n) p = true)).card := by
  let T := (univ : Finset (Fin n)) ×ˢ range ((n+1)/4)
  have ct : T.card = n*((n+1)/4) := by simp [T]
  rw [← ct]
  apply card_le_card_of_surjOn (fun p => (p.1,p.2.val/4))
  rintro ⟨i,t⟩ u
  obtain ⟨j,hj,ht⟩ := hit hn hm (pb (col n i)) (mem_range.mp (mem_product.mp u).2)
  refine ⟨(i,j), mem_filter.mpr ⟨mem_univ _, (ac _ _ _).mpr ?_⟩,?_⟩
  · rw [rowEq]; exact hj
  · exact Prod.ext rfl ht

private theorem downUpper {n : ℕ} {g : Grid n} (h : legal g) :
    (univ.filter (fun p => down g p = true)).card ≤ n*((n+1)/4) := by
  let T := (univ : Finset (Fin n)) ×ˢ range ((n+1)/4)
  have ct : T.card = n*((n+1)/4) := by simp [T]
  rw [← ct]
  apply card_le_card_of_injOn (fun p => (p.2,p.1.val/4))
  · rintro ⟨j,i⟩ u
    have hu := (mem_filter.mp u).2
    have w := (inside (h.2.2.1 _ hu).2).1
    change j.val+2 < n at w
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (show j.val/4 < (n+1)/4 by omega)⟩
  · rintro ⟨j,i⟩ u ⟨l,m⟩ v e
    change (i,j.val/4)=(m,l.val/4) at e
    obtain ⟨rfl,d⟩ := Prod.mk.inj e
    have hu := (mem_filter.mp u).2
    have hv := (mem_filter.mp v).2
    have dj := spacing ((dn g _ _).mp hu) ((dn g _ _).mp hv) (h.2.2.1 _ hu) (h.2.2.1 _ hv) d
    rw [Fin.ext dj]

private theorem downLower {n : ℕ} (hn : 6 ≤ n) (hm : n%4=2) :
    n*((n+1)/4) ≤ (univ.filter (fun p => down (board n) p = true)).card := by
  let T := (univ : Finset (Fin n)) ×ˢ range ((n+1)/4)
  have ct : T.card = n*((n+1)/4) := by simp [T]
  rw [← ct]
  apply card_le_card_of_surjOn (fun p => (p.2,p.1.val/4))
  rintro ⟨i,t⟩ u
  obtain ⟨j,hj,ht⟩ := hit hn hm (ib (col n i)) (mem_range.mp (mem_product.mp u).2)
  refine ⟨(j,i), mem_filter.mpr ⟨mem_univ _, (dn _ _ _).mpr ?_⟩,?_⟩
  · rw [columnEq]; exact hj
  · exact Prod.ext rfl ht

private def free (n i j : ℕ) : Prop := col n j ≠ perm (col n i)

-- Any boundary shift between consecutive columns is by zero or one modulo four.
private theorem shift {n j : ℕ} (_hn : 6 ≤ n) (hm : n%4=2) :
    col n (j+1) = col n j ∨ col n (j+1) = (col n j+1)%4 := by
  unfold col
  split_ifs <;> omega

-- Core rows come in pairs. Their excluded colors differ by two.
private theorem paired {n i : ℕ} (hm : n%4=2) (lo : 3 ≤ i) (hi : i+3<n) :
    ∃ k < n, (i+1=k ∨ k+1=i) ∧
      (perm (col n k) = perm (col n i)+2 ∨ perm (col n i) = perm (col n k)+2) := by
  have ic : col n i = (i+1)%4 := by simp [col,show ¬ i<3 by omega,show ¬ n≤ i+3 by omega]
  rw [ic]
  by_cases h : i%2=1
  · refine ⟨i+1,by omega,.inl rfl,?_⟩
    have kc : col n (i+1) = (i+1+1)%4 := by
      simp [col,show ¬ i+1<3 by omega,show ¬ n≤ i+1+3 by omega]
    rw [kc]
    unfold perm
    split_ifs <;> omega
  · refine ⟨i-1,by omega,.inr (by omega),?_⟩
    have kc : col n (i-1) = (i-1+1)%4 := by
      simp [col,show ¬ i-1<3 by omega,show ¬ n≤ i-1+3 by omega]
    rw [kc]
    unfold perm
    split_ifs <;> omega

private theorem bridge {n i k j : ℕ} (hn : 6 ≤ n) (hm : n%4=2)
    (opp : perm (col n k) = perm (col n i)+2 ∨ perm (col n i) = perm (col n k)+2) :
    (free n i j ∧ free n i (j+1)) ∨ (free n k j ∧ free n k (j+1)) := by
  have a := shift (j:=j) hn hm
  have b := cb n j
  unfold free
  omega

-- Constancy of any edge-invariant predicate on the board implies connectivity.
set_option maxHeartbeats 2000000 in
private theorem propagate {n : ℕ} (hn : 6 ≤ n) (hm : n%4=2) (F : ℕ → ℕ → Prop)
    (H : ∀ i j, i<n → j+1<n → free n i j → free n i (j+1) → (F i j ↔ F i (j+1)))
    (V : ∀ i k j, i<n → k<n → j<n → (i+1=k ∨ k+1=i) →
      free n i j → free n k j → (F i j ↔ F k j))
    (root : F 3 0) : ∀ i j, i<n → j<n → free n i j → F i j := by
  let good := fun i => ∀ j, j<n → free n i j → F i j
  have core (i : ℕ) (lo : 3 ≤ i) (hi : i+3<n)
      (seed : ∃ j<n, free n i j ∧ F i j) : good i := by
    obtain ⟨k,hk,adj,opp⟩ := paired hm lo hi
    let both := fun j => (free n i j → F i j) ∧ (free n k j → F k j)
    have tie (j : ℕ) (hj : j<n) :
        (free n i j → (both j ↔ F i j)) ∧ (free n k j → (both j ↔ F k j)) := by
      have v := V i k j (by omega) hk hj adj
      unfold both
      tauto
    have eq (j : ℕ) (hj : j+1<n) : both j ↔ both (j+1) := by
      rcases bridge (j:=j) hn hm opp with ⟨a,b⟩|⟨a,b⟩
      · exact ((tie j (by omega)).1 a).trans ((H i j (by omega) hj a b).trans
          ((tie _ hj).1 b).symm)
      · exact ((tie j (by omega)).2 a).trans ((H k j hk hj a b).trans
          ((tie _ hj).2 b).symm)
    have base (j : ℕ) (hj : j<n) : both 0 ↔ both j := by
      induction j with
      | zero => rfl
      | succ j ih => exact (ih (by omega)).trans (eq j hj)
    obtain ⟨j,hj,fj,sj⟩ := seed
    have b0 := (base j hj).mpr (((tie j hj).1 fj).mpr sj)
    exact fun l hl => ((base l hl).mp b0).1
  have top : perm (col n 3) = 1 := by
    unfold col
    split_ifs <;> first | decide | omega
  have middle (i : ℕ) (lo : 3 ≤ i) (hi : i+3<n) : good i := by
    induction i,lo using Nat.le_induction with
    | base =>
      apply core 3 (by decide) hi
      exact ⟨0,by omega,by unfold free; rw [top]; simp [col],root⟩
    | succ i lo ih =>
      have prev := ih (by omega)
      apply core (i+1) (by omega) hi
      have c0 : col n 0 = 3 := by simp [col]
      have c3 : col n 3 = 0 := by simp [col,show ¬ n ≤ 3+3 by omega]
      have c4 : col n 4 = 1 := by simp [col,show ¬ n ≤ 4+3 by omega]
      have common : ∃ j<n, free n i j ∧ free n (i+1) j := by
        unfold free
        by_cases a : 3 ≠ perm (col n i) ∧ 3 ≠ perm (col n (i+1))
        · exact ⟨0,by omega,by rw [c0]; exact a⟩
        by_cases b : 0 ≠ perm (col n i) ∧ 0 ≠ perm (col n (i+1))
        · exact ⟨3,by omega,by rw [c3]; exact b⟩
        exact ⟨4,by omega,by rw [c4]; omega⟩
      obtain ⟨j,hj,a,b⟩ := common
      exact ⟨j,hj,b,(V i (i+1) j (by omega) (by omega) hj (.inl rfl) a b).mp (prev j hj a)⟩
  have copy (i k : ℕ) (hi : i<n) (hk : k<n) (adj : i+1=k ∨ k+1=i)
      (same : perm (col n i) = perm (col n k)) (g : good k) : good i := by
    intro j hj a
    have b : free n k j := by unfold free at a ⊢; rwa [← same]
    exact (V i k j hi hk hj adj a b).mpr (g j hj b)
  by_cases small : n = 6
  · have all (i j : ℕ) : free n i j := by
      subst n
      unfold free col
      split_ifs <;> first | decide | omega
    have at0 (i : ℕ) (hi : i<n) : F i 0 := by
      have step (l : ℕ) (hl : l+1<n) := V l (l+1) 0 (by omega) hl (by omega) (.inl rfl) (all _ _) (all _ _)
      have first : F 0 0 := (step 0 (by omega)).mpr ((step 1 (by omega)).mpr ((step 2 (by omega)).mpr root))
      induction i with
      | zero => exact first
      | succ i ih => exact (step i hi).mp (ih (by omega))
    intro i j hi hj _
    induction j with
    | zero => exact at0 i hi
    | succ j ih => exact (H i j hi hj (all _ _) (all _ _)).mp (ih (by omega) (all _ _))
  have bottom : perm (col n (n-4)) = 2 := by
    have h : col n (n-4) = 3 := by unfold col; split_ifs <;> omega
    rw [h]; decide
  have up (i : ℕ) (h : i<3) : perm (col n i) = 2 := by simp [col,h,perm]
  have low (i : ℕ) (h : n ≤ i+3) : perm (col n i) = 1 := by
    simp [col,h,show ¬ i<3 by omega,perm]
  have r2 : good 2 := by
    intro j hj a
    have take (l : ℕ) (hl : l<n) (b : free n 2 l) (c : col n l ≠ 1) : F 2 l := by
      have d : free n 3 l := by unfold free; rwa [top]
      exact (V 2 3 l (by omega) (by omega) hl (.inl rfl) b d).mpr
        (middle 3 (by omega) (by omega) l hl d)
    by_cases h : col n j=1
    · have h0 : 0 < j := by unfold col at h; split_ifs at h <;> omega
      have d : col n (j-1) = 0 := by
        unfold col at h ⊢
        split_ifs at * <;> omega
      have e : free n 2 (j-1) := by unfold free; rw [d,up 2 (by decide)]; decide
      have eq := H 2 (j-1) (by omega) (by omega) e
      rw [Nat.sub_add_cancel h0] at eq
      exact (eq a).mp (take _ (by omega) e (by omega))
    · exact take j hj a h
  have last : good (n-3) := by
    intro j hj a
    have take (l : ℕ) (hl : l<n) (b : free n (n-3) l) (c : col n l ≠ 2) : F (n-3) l := by
      have d : free n (n-4) l := by unfold free; rwa [bottom]
      exact (V (n-3) (n-4) l (by omega) (by omega) hl (.inr (by omega)) b d).mpr
        (middle _ (by omega) (by omega) l hl d)
    by_cases h : col n j=2
    · have lt : j+1<n := by unfold col at h; split_ifs at h <;> omega
      have d : col n (j+1) = 3 := by
        unfold col at h ⊢
        split_ifs at * <;> omega
      have e : free n (n-3) (j+1) := by unfold free; rw [d,low _ (by omega)]; decide
      exact (H _ j (by omega) lt a e).mpr (take _ lt e (by omega))
    · exact take j hj a h
  have r1 := copy 1 2 (by omega) (by omega) (.inl rfl) (by rw [up 1 (by decide),up 2 (by decide)]) r2
  have r0 := copy 0 1 (by omega) (by omega) (.inl rfl) (by rw [up 0 (by decide),up 1 (by decide)]) r1
  have pen := copy (n-2) (n-3) (by omega) (by omega) (.inr (by omega))
    (by rw [low (n-2) (by omega),low (n-3) (by omega)]) last
  have fin := copy (n-1) (n-2) (by omega) (by omega) (.inr (by omega))
    (by rw [low (n-1) (by omega),low (n-2) (by omega)]) pen
  intro i j hi hj f
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=n-3 ∨ i=n-2 ∨ i=n-1 ∨ (3≤ i ∧ i+3<n) by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact r0 j hj f
  · exact r1 j hj f
  · exact r2 j hj f
  · exact last j hj f
  · exact pen j hj f
  · exact fin j hj f
  · exact middle i h.1 h.2 j hj f

private theorem adjSym {n : ℕ} {p q : Fin n × Fin n}
    (h : adjacent (board n) p q) : adjacent (board n) q p := by
  refine ⟨h.2.1,h.1,?_⟩
  rcases h.2.2 with ⟨e,d⟩|⟨e,d⟩
  · exact .inl ⟨e.symm,d.symm⟩
  · exact .inr ⟨e.symm,d.symm⟩

private theorem connected {n : ℕ} (hn : 6 ≤ n) (hm : n%4=2)
    (p q : Fin n × Fin n) (hp : board n p = true) (hq : board n q = true) :
    Relation.ReflTransGen (adjacent (board n)) p q := by
  let R := Relation.ReflTransGen (adjacent (board n))
  let o : Fin n × Fin n := (⟨3,by omega⟩,⟨0,by omega⟩)
  let F := fun i j : ℕ => ∀ hi : i<n, ∀ hj : j<n, R o (⟨i,hi⟩,⟨j,hj⟩)
  have ok (i j : ℕ) (hi : i<n) (hj : j<n) :
      board n (⟨i,hi⟩,⟨j,hj⟩) = true ↔ free n i j := by simp [board,free,ne_comm]
  have move (i j k l : ℕ) (hi : i<n) (hj : j<n) (hk : k<n) (hl : l<n)
      (a : adjacent (board n) (⟨i,hi⟩,⟨j,hj⟩) (⟨k,hk⟩,⟨l,hl⟩)) : F i j ↔ F k l := by
    exact ⟨fun h _ _ => Relation.ReflTransGen.tail (h hi hj) a,
      fun h _ _ => Relation.ReflTransGen.tail (h hk hl) (adjSym a)⟩
  have H (i j : ℕ) (hi : i<n) (hj : j+1<n) (a : free n i j) (b : free n i (j+1)) : F i j ↔ F i (j+1) :=
    move i j i (j+1) hi (by omega) hi hj
      ⟨(ok _ _ _ _).mpr a,(ok _ _ _ _).mpr b,.inl ⟨rfl,.inl rfl⟩⟩
  have V (i k j : ℕ) (hi : i<n) (hk : k<n) (hj : j<n) (d : i+1=k ∨ k+1=i)
      (a : free n i j) (b : free n k j) : F i j ↔ F k j :=
    move i j k j hi hj hk hj ⟨(ok _ _ _ _).mpr a,(ok _ _ _ _).mpr b,.inr ⟨rfl,d⟩⟩
  have all := propagate hn hm F H V (fun _ _ => Relation.ReflTransGen.refl)
  have path (u : Fin n × Fin n) (h : board n u = true) : R o u :=
    all u.1 u.2 u.1.isLt u.2.isLt ((ok _ _ _ _).mp h) _ _
  have rev {a b : Fin n × Fin n} (r : Relation.ReflTransGen (adjacent (board n)) a b) : R b a := by
    induction r with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih => exact Relation.ReflTransGen.head (adjSym e) ih
  exact Relation.ReflTransGen.trans (rev (path p hp)) (path q hq)

private theorem valid {n : ℕ} (hn : 6 ≤ n) (hm : n%4=2) : legal (board n) := by
  refine ⟨symmetry hn hm,?_,?_,connected hn hm⟩
  · rintro ⟨i,j⟩ h
    have a := (ac _ i j).mp h
    rw [rowEq] at a
    simp only [rowEq]
    exact longRun hn hm (pb _) a
  · rintro ⟨i,j⟩ h
    have a := (dn _ i j).mp h
    rw [columnEq] at a
    have b := longRun hn hm (ib _) a
    rw [← columnEq j] at b
    exact b

theorem exactMaximum (n : ℕ) (hm : n%4=2) : maximum n = 2*n*((n+1)/4) := by
  classical
  apply le_antisymm
  · unfold maximum
    apply Finset.sup_le
    intro g hg
    have h := (mem_filter.mp hg).2
    unfold clues
    rw [mul_assoc,two_mul]
    exact Nat.add_le_add (acrossUpper h) (downUpper h)
  · by_cases hn : 6 ≤ n
    · have h : 2*n*((n+1)/4) ≤ clues (board n) := by
        unfold clues
        rw [mul_assoc,two_mul]
        exact Nat.add_le_add (acrossLower hn hm) (downLower hn hm)
      unfold maximum
      exact h.trans (Finset.le_sup (f := clues) (mem_filter.mpr ⟨mem_univ _,valid hn hm⟩))
    · have : (n+1)/4=0 := by omega
      simp [this]

end Crossword243826

theorem OMA.solution : OMA.R_oeis_a243826_R1.H2 := Crossword243826.exactMaximum
