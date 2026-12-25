import OMAReductions.R_oeis_a223732_R1_H2_R1

-- Credit: @ledester
-- The moment, reflection, prime transfer and pair lemmas are adapted from
-- reductions/oeis-a223732.R1.H2.R2.lean (A223732Three). For the ramified
-- primes we use nondivisibility by the square to preserve primitivity.
namespace OMA.R_oeis_a223732_R1_H2_R1_H3_R1
open OMA.S_oeis_a223732

def H1 : Prop := ∀ n : ℕ, 3000 < n → n % 4 = 2 → ¬ 5 ∣ n → ¬ IsTerm n

def H2 : Prop := ∀ n : ℕ, 3000 < n → n % 4 = 2 → 25 ∣ n → ¬ IsTerm n

def H3 : Prop := ∀ x t : ℕ, 0 < x → 0 < t → ¬ 5 ∣ x →
  let n := 5*x^2+25*t^2
  3000 < n → n % 4 = 2 → (¬ 3 ∣ n ∨ 9 ∣ n) → ¬ IsTerm n

def H4 : Prop := ∀ x t : ℕ, 0 < x → 0 < t → ¬ 5 ∣ x →
  let n := 10*x^2+25*t^2
  3000 < n → n % 4 = 2 → (¬ 3 ∣ n ∨ 9 ∣ n) → ¬ IsTerm n

section Proof

private theorem moment {n : ℕ} (ht : IsTerm n) {a b c : ℕ} (src : (a,b,c)∈reps n)
    (x y z : ℤ) (nz : x≠0 ∧ y≠0 ∧ z≠0) (pr : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (eq : x^2+y^2+z^2=(n:ℤ)) : x^4+y^4+z^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4 := by
  have un : (reps n).Subsingleton := Set.encard_le_one_iff_subsingleton.mp ht.2.le
  have ordered (i j k : ℕ) (pi : 0 < i) (ij : i≤j) (jk : j≤k) (N : i^2+j^2+k^2=n)
      (P : ∀ p : ℕ, p.Prime → p∣i → p∣j → p∣k → False) :
      i^4+j^4+k^4=a^4+b^4+c^4 := by
    have gcd : i.gcd (j.gcd k)=1 := by
      by_contra h
      obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd h
      rcases Nat.dvd_gcd_iff.mp pd with ⟨di,djk⟩
      exact P p pp di (Nat.dvd_gcd_iff.mp djk).1 (Nat.dvd_gcd_iff.mp djk).2
    have U := un (show (i,j,k)∈reps n from ⟨pi,ij,jk,N,gcd⟩) src
    have E := Prod.mk.inj U
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj E.2
    rw [E.1]
  have abs4 (v:ℤ) : (v.natAbs:ℤ)^4=v^4 := by
    rw [show 4=2*2 by decide,pow_mul,pow_mul]; simp
  have normNat : x.natAbs^2+y.natAbs^2+z.natAbs^2=n := by
    exact_mod_cast (show (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2=n by simpa using eq)
  have pos (v : ℤ) (h : v≠0) : 0<v.natAbs := Int.natAbs_pos.mpr h
  have P : ∀ p : ℕ, p.Prime → p∣x.natAbs → p∣y.natAbs → p∣z.natAbs → False :=
    fun p hp h i j => pr p hp (Int.natCast_dvd.mpr h) (Int.natCast_dvd.mpr i) (Int.natCast_dvd.mpr j)
  have sum : x.natAbs^4+y.natAbs^4+z.natAbs^4=a^4+b^4+c^4 := by
    have order : (x.natAbs≤y.natAbs ∧ y.natAbs≤z.natAbs) ∨ (x.natAbs≤z.natAbs ∧ z.natAbs≤y.natAbs) ∨ (y.natAbs≤x.natAbs ∧ x.natAbs≤z.natAbs) ∨ (y.natAbs≤z.natAbs ∧ z.natAbs≤x.natAbs) ∨ (z.natAbs≤x.natAbs ∧ x.natAbs≤y.natAbs) ∨ (z.natAbs≤y.natAbs ∧ y.natAbs≤x.natAbs) := by omega
    rcases order with h|h|h|h|h|h
    · have H := ordered x.natAbs y.natAbs z.natAbs (pos x nz.1) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp ha hb hc)
      omega
    · have H := ordered x.natAbs z.natAbs y.natAbs (pos x nz.1) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp ha hc hb)
      omega
    · have H := ordered y.natAbs x.natAbs z.natAbs (pos y nz.2.1) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp hb ha hc)
      omega
    · have H := ordered y.natAbs z.natAbs x.natAbs (pos y nz.2.1) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp hc ha hb)
      omega
    · have H := ordered z.natAbs x.natAbs y.natAbs (pos z nz.2.2) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp hb hc ha)
      omega
    · have H := ordered z.natAbs y.natAbs x.natAbs (pos z nz.2.2) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp hc hb ha)
      omega
  have I : (x.natAbs:ℤ)^4+(y.natAbs:ℤ)^4+(z.natAbs:ℤ)^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4 := by exact_mod_cast sum
  simpa only [abs4] using I

private theorem reflect {n : ℕ} {a b c : ℕ} (ht : IsTerm n) (src : (a,b,c)∈reps n)
    (cl : ¬ 9 ∣ n) (x y z : ℤ) (sum3 : 3∣x+y+z) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (N : x^2+y^2+z^2=(n:ℤ)) (Q : x^4+y^4+z^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4) :
    x+y+z=0 ∨ 2*x=y+z ∨ 2*y=x+z ∨ 2*z=x+y ∨ x=2*y+2*z ∨ y=2*x+2*z ∨ z=2*x+2*y := by
  obtain ⟨m,M⟩ := sum3
  let X := 2*m-x
  let Y := 2*m-y
  let Z := 2*m-z
  have zval : z=3*m-x-y := by omega
  have E : X^2+Y^2+Z^2=(n:ℤ) := by dsimp [X,Y,Z]; rw [← N,zval]; ring
  have prime : ∀ p : ℕ, p.Prime → (p:ℤ)∣X → (p:ℤ)∣Y → (p:ℤ)∣Z → False := by
    intro p hp dx dy dz
    have three : ¬ (p:ℤ)∣3 := by
      intro d3
      have p3 : p∣3 := by exact_mod_cast d3
      have pe : p=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp p3 |>.resolve_left hp.ne_one
      subst p
      obtain ⟨i,I⟩ := dx
      obtain ⟨j,J⟩ := dy
      obtain ⟨k,K⟩ := dz
      have div : (9:ℤ) ∣ (n:ℤ) := ⟨(i^2+j^2+k^2),by rw [← E,I,J,K]; ring⟩
      have dn : 9∣n := by exact_mod_cast div
      omega
    have iz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have transfer (v : ℤ) (hh : (p:ℤ) ∣ 3*v) : (p:ℤ)∣v := (iz.dvd_mul.mp hh).resolve_left three
    obtain ⟨i,I⟩ := dx
    obtain ⟨j,J⟩ := dy
    obtain ⟨k,K⟩ := dz
    have invert (A B C t u v : ℤ) (F : 3*t= -A+2*B+2*C)
        (fa : A=(p:ℤ)*u) (fb : B=(p:ℤ)*v) {w : ℤ} (fc : C=(p:ℤ)*w) : (p:ℤ)∣t := by
      apply transfer
      exact ⟨-u+2*v+2*w,by rw [F,fa,fb,fc]; ring⟩
    apply P p hp
    · exact invert X Y Z x i j (by dsimp [X,Y,Z]; omega) I J K
    · exact invert Y X Z y j i (by dsimp [X,Y,Z]; omega) J I K
    · exact invert Z X Y z k i (by dsimp [X,Y,Z]; omega) K I J
  by_cases zero : X=0 ∨ Y=0 ∨ Z=0
  · dsimp [X,Y,Z] at zero; omega
  have W := moment ht src X Y Z (by tauto) prime E
  have EQ : X^4+Y^4+Z^4=x^4+y^4+z^4 := W.trans Q.symm
  have identity : X^4+Y^4+Z^4-(x^4+y^4+z^4) = -24*m*(x-m)*(y-m)*(z-m) := by
    dsimp [X,Y,Z]; rw [zval]; ring
  rw [EQ,sub_self] at identity
  have zeroProd := identity.symm
  simp only [mul_eq_zero] at zeroProd
  omega

private theorem original_prime {a b c n : ℕ} (src : (a,b,c)∈reps n) : ∀ p : ℕ, p.Prime → (p:ℤ)∣(a:ℤ) → (p:ℤ)∣(b:ℤ) → (p:ℤ)∣(c:ℤ) → False := by
  intro p hp ha hb hc
  have A : p∣a := by exact_mod_cast ha
  have B : p∣b := by exact_mod_cast hb
  have C : p∣c := by exact_mod_cast hc
  have G := Nat.dvd_gcd A (Nat.dvd_gcd B C)
  have eq := src.2.2.2.2
  change Nat.gcd a (Nat.gcd b c)=1 at eq
  rw [eq] at G; exact hp.not_dvd_one G

private theorem five_obstruction {n a b c : ℕ} (src : (a,b,c)∈reps n) (ht : IsTerm n)
    (cl : ¬ 25 ∣ n) (x y z : ℤ) (nz : z≠0) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (N : x^2+y^2+z^2=(n:ℤ)) (Q : x^4+y^4+z^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4)
    (I : 5∣3*x+4*y) (J : 5∣-4*x+3*y) : 3*x+4*y=0 ∨ -4*x+3*y=0 ∨ 2*y=x ∨ y= -2*x ∨ y=3*x ∨ 3*y= -x := by
  obtain ⟨X,F⟩ := I
  obtain ⟨Y,G⟩ := J
  have Xinv : 5*x=3*X-4*Y := by omega
  have Yinv : 5*y=4*X+3*Y := by omega
  have R : X^2+Y^2+z^2=(n:ℤ) := by
    have E : (5*X)^2+(5*Y)^2=25*(x^2+y^2) := by rw [← F,← G]; ring
    nlinarith only [E,N]
  have prim : ∀ p : ℕ, p.Prime → (p:ℤ)∣X → (p:ℤ)∣Y → (p:ℤ)∣z → False := by
    intro p hp hX hY hZ
    have non : ¬(p:ℤ)∣5 := by
      intro hd
      have d : p∣5 := by exact_mod_cast hd
      have pe := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp d).resolve_left hp.ne_one
      subst p
      obtain ⟨i,E⟩ := hX
      obtain ⟨j,L⟩ := hY
      obtain ⟨k,M⟩ := hZ
      have div : (25:ℤ)∣(n:ℤ) := ⟨(i^2+j^2+k^2),by rw [← R,E,L,M]; ring⟩
      have : 25∣n := by exact_mod_cast div
      omega
    have pp := Nat.prime_iff_prime_int.mp hp
    obtain ⟨i,A⟩ := hX
    obtain ⟨j,B⟩ := hY
    apply P p hp _ _ hZ
    · apply (pp.dvd_mul.mp (show (p:ℤ)∣5*x from ⟨3*i-4*j,by rw [Xinv,A,B]; ring⟩)).resolve_left non
    · apply (pp.dvd_mul.mp (show (p:ℤ)∣5*y from ⟨4*i+3*j,by rw [Yinv,A,B]; ring⟩)).resolve_left non
  by_cases bad : X=0 ∨ Y=0
  · omega
  have E := (moment ht src X Y z (by tauto) prim R).trans Q.symm
  have ident : (3*x+4*y)^4+(-4*x+3*y)^4-625*(x^4+y^4)=
      (-48)*(2*y-x)*(y+2*x)*(y-3*x)*(3*y+x) := by ring
  have zero : (3*x+4*y)^4+(-4*x+3*y)^4-625*(x^4+y^4)=0 := by rw [F,G]; nlinarith only [E]
  rw [zero] at ident
  have h := ident.symm
  simp only [mul_eq_zero] at h
  omega

private theorem pair_bounds {n a b c : ℕ} (src : (a,b,c)∈reps n) (ht : IsTerm n)
    (cl : ¬ 25 ∣ n) (x y z : ℕ) (pos : 0<x ∧ 0<y ∧ 0<z)
    (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣(x:ℤ) → (p:ℤ)∣(y:ℤ) → (p:ℤ)∣(z:ℤ) → False)
    (N : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=(n:ℤ))
    (Q : (x:ℤ)^4+(y:ℤ)^4+(z:ℤ)^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4) :
    (¬(5∣x ∧ 5∣y)) ∧ ((x^2+y^2)%5=0 → 4*y=3*x ∨ 3*y=4*x ∨ 2*y=1*x ∨ 1*y=2*x ∨ 3*y=1*x ∨ 1*y=3*x) := by
  have plus (i : (5:ℤ)∣3*(x:ℤ)+4*y) (j : (5:ℤ)∣-4*(x:ℤ)+3*y) :=
    five_obstruction src ht cl x y z (by omega) P N Q i j
  have minus (i : (5:ℤ)∣3*(x:ℤ)+4*(-(y:ℤ))) (j : (5:ℤ)∣-4*(x:ℤ)+3*(-(y:ℤ))) :=
    five_obstruction src ht cl x (-(y:ℤ)) z (by omega)
      (fun p hp A B C => P p hp A (dvd_neg.mp B) C)
      (by linear_combination N) (by linear_combination Q) i j
  constructor
  · rintro ⟨hx,hy⟩
    have X : (5:ℤ)∣(x:ℤ) := by exact_mod_cast hx
    have Y : (5:ℤ)∣(y:ℤ) := by exact_mod_cast hy
    have h1 := plus (by omega) (by omega)
    have h2 := minus (by omega) (by omega)
    omega
  · intro cls
    have tab : ∀ i : Fin 5, ∀ j : Fin 5, (i.val^2+j.val^2)%5=0 →
        ((3*i.val+4*j.val)%5=0 ∧ (i.val+3*j.val)%5=0) ∨
        ((3*i.val+j.val)%5=0 ∧ (i.val+2*j.val)%5=0) := by decide
    have red (v : ℕ) : v ≡ v%5 [MOD 5] := by simp [Nat.ModEq]
    have h := ((red x).pow 2).add ((red y).pow 2)
    change (x^2+y^2)%5 = _ at h
    have pick := tab ⟨x%5,by omega⟩ ⟨y%5,by omega⟩ (h.symm.trans cls)
    dsimp at pick
    rcases pick with h|h
    · have o := plus (by omega) (by omega); omega
    · have o := minus (by omega) (by omega); omega


/-- If five divides the norm exactly once, isolate the two unit coordinates. -/
theorem ramified_five {n : ℕ} (ht : IsTerm n) (d : 5 ∣ n) (cl : ¬ 25 ∣ n) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < z ∧ ¬ 5 ∣ x ∧ 5 ∣ z ∧ (y=2*x ∨ y=3*x) ∧
      x^2+y^2+z^2=n ∧
      ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (x:ℤ) → (p:ℤ) ∣ (y:ℤ) → (p:ℤ) ∣ (z:ℤ) → False := by
  obtain ⟨⟨a,b,c⟩,uniq⟩ := Set.encard_eq_one.mp ht.2
  have src : (a,b,c)∈reps n := by rw [uniq]; exact Set.mem_singleton _
  have P := original_prime src
  have N : a^2+b^2+c^2=n := src.2.2.2.1
  have NZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=n := by exact_mod_cast N
  have pos : 0<a ∧ 0<b ∧ 0<c := by
    rcases src with ⟨pa,ab,bc,-,-⟩; change 0<a at pa; change a≤b at ab; change b≤c at bc; omega
  have ab := pair_bounds src ht cl a b c pos P NZ rfl
  have ac := pair_bounds src ht cl a c b (by omega) (fun p hp A C B => P p hp A B C)
    (by linarith only [NZ]) (by ring)
  have bc := pair_bounds src ht cl b c a (by omega) (fun p hp B C A => P p hp A B C)
    (by linarith only [NZ]) (by ring)

  have tab : ∀ x y z : Fin 5, (x.val^2+y.val^2+z.val^2)%5=0 →
      z.val=0 ∨ y.val=0 ∨ x.val=0 := by decide
  have r (v : ℕ) : v ≡ v%5 [MOD 5] := by simp [Nat.ModEq]
  have E := (((r a).pow 2).add ((r b).pow 2)).add ((r c).pow 2)
  change (a^2+b^2+c^2)%5=_ at E
  have tq := tab ⟨a%5,by omega⟩ ⟨b%5,by omega⟩ ⟨c%5,by omega⟩
  dsimp only at tq

  have pick := tq (by rw [← E,N]; omega)
  have classify (x y z : ℕ) (px : 0 < x) (ord : x ≤ y) (pz : 0 < z)
      (dz : z%5 = 0) (normEq : x^2+y^2+z^2=n)
      (pair : (x^2+y^2)%5=0 → 4*y=3*x ∨ 3*y=4*x ∨ 2*y=1*x ∨ 1*y=2*x ∨ 3*y=1*x ∨ 1*y=3*x) :
      ¬ 5 ∣ x ∧ (y=2*x ∨ y=3*x) := by
    have f : (x^2+y^2)%5=0 := by
      have dz2 : z^2%5 = 0 := by rw [Nat.pow_mod, dz]
      have v := Nat.add_mod (x^2+y^2) (z^2) 5
      rw [normEq,dz2] at v
      omega
    have bad : ¬ (5 ∣ x ∧ 5 ∣ y) := by
      rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero dz
      apply cl
      exact ⟨u^2+v^2+w^2,by rw [← normEq,hu,hv,hw]; ring⟩
    have rr := pair f
    have no : 3*y ≠ 4*x := by
      intro h
      obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero dz
      have e : 9*n = 25*x^2+225*w^2 := by
        rw [← normEq,hw]
        nlinarith only [congrArg (fun t : ℕ => t^2) h]
      omega
    omega
  have ord : a ≤ b ∧ b ≤ c := ⟨src.2.1,src.2.2.1⟩
  rcases pick with h|h|h
  · obtain ⟨u,v⟩ := classify a b c pos.1 ord.1 pos.2.2 h N ab.2
    exact ⟨a,b,c,pos.1,pos.2.2,u,by omega,v,N,P⟩
  · have e : a^2+c^2+b^2=n := by omega
    obtain ⟨u,v⟩ := classify a c b pos.1 (by omega) pos.2.1 h e ac.2
    exact ⟨a,c,b,pos.1,pos.2.1,u,by omega,v,e,fun p hp A C B => P p hp A B C⟩
  · have e : b^2+c^2+a^2=n := by omega
    obtain ⟨u,v⟩ := classify b c a pos.2.1 ord.2 pos.1 h e bc.2
    exact ⟨b,c,a,pos.2.1,pos.1,u,by omega,v,e,fun p hp B C A => P p hp A B C⟩

/-- A unique primitive positive representation with both 3 and 5 dividing
the norm exactly once has norm 30. No size or parity assumption is needed. -/
theorem only_thirty {n : ℕ} (ht : IsTerm n) (d : 5 ∣ n) (cl : ¬ 25 ∣ n)
    (d3 : 3 ∣ n) (cl3 : ¬ 9 ∣ n) : n = 30 := by
  obtain ⟨x,y,z,hx,hz,ux,dz,ratio,N,P⟩ := ramified_five ht d cl
  have units : ¬ 3 ∣ x ∧ ¬ 3 ∣ y ∧ ¬ 3 ∣ z := by
    have tab : ∀ a b c : Fin 3, (a.val^2+b.val^2+c.val^2)%3=0 →
        (a.val=0 ∧ b.val=0 ∧ c.val=0) ∨ (a.val≠0 ∧ b.val≠0 ∧ c.val≠0) := by decide
    have r (v : ℕ) : v ≡ v%3 [MOD 3] := by simp [Nat.ModEq]
    have E := (((r x).pow 2).add ((r y).pow 2)).add ((r z).pow 2)
    change (x^2+y^2+z^2)%3=_ at E
    have tq := tab ⟨x%3,by omega⟩ ⟨y%3,by omega⟩ ⟨z%3,by omega⟩
    dsimp only at tq
    rcases tq (by rw [← E,N]; omega) with h|h
    · exact (P 3 (by decide) (by omega) (by omega) (by omega)).elim
    · omega
  have hy : y=2*x := by omega
  obtain ⟨⟨a,b,c⟩,uniq⟩ := Set.encard_eq_one.mp ht.2
  have src : (a,b,c)∈reps n := by rw [uniq]; exact Set.mem_singleton _
  have normZ : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=n := by exact_mod_cast N
  have sign : ∃ w : ℤ, (w=z ∨ w= -(z:ℤ)) ∧ 3 ∣ (x:ℤ) + (-(y:ℤ)) + w := by
    by_cases h : x%3 = z%3
    · exact ⟨z,Or.inl rfl,((z/3:ℕ):ℤ)-((x/3:ℕ):ℤ),by omega⟩
    · have hz3 : x%3 + z%3 = 3 := by omega
      exact ⟨-(z:ℤ),Or.inr rfl,-((x/3:ℕ):ℤ)-((z/3:ℕ):ℤ)-1,by omega⟩
  obtain ⟨w,hw,sw⟩ := sign
  have E : (x:ℤ)^2+(-(y:ℤ))^2+w^2=n := by rcases hw with rfl|rfl <;> simpa using normZ
  have R : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (x:ℤ) → (p:ℤ) ∣ -(y:ℤ) → (p:ℤ) ∣ w → False := by
    intro p hp A B C
    apply P p hp A (dvd_neg.mp B)
    rcases hw with rfl|rfl
    · exact C
    · exact dvd_neg.mp C
  have Q := moment ht src x (-(y:ℤ)) w (by omega) R E
  have planes := reflect ht src cl3 x (-(y:ℤ)) w sw R E Q
  have wz : (5:ℤ) ∣ w := by omega
  have z5 : z=5*x ∨ 2*z=5*x := by omega
  rcases z5 with e|e
  · have one : x=1 := by
      by_contra h
      obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd h
      have A : (p:ℤ) ∣ (x:ℤ) := by exact_mod_cast dp
      apply P p hp A
      · rw [hy]; push_cast; exact dvd_mul_of_dvd_right A _
      · rw [e]; push_cast; exact dvd_mul_of_dvd_right A _
    rw [← N,e,hy,one]
    decide
  · have bad : 4*n=45*x^2 := by
      rw [← N,hy]
      nlinarith only [congrArg (fun t : ℕ => t^2) e]
    omega

/-- Full classification on the stratum with both valuations equal to one. -/
theorem exact_thirty {n : ℕ} (d : 5 ∣ n) (cl : ¬ 25 ∣ n)
    (d3 : 3 ∣ n) (cl3 : ¬ 9 ∣ n) : IsTerm n ↔ n = 30 := by
  refine ⟨fun ht => only_thirty ht d cl d3 cl3, ?_⟩
  rintro rfl
  refine ⟨by decide, Set.encard_eq_one.mpr ⟨(1,2,5), ?_⟩⟩
  have tab : ∀ a b c : Fin 6, 0 < a.val → a.val ≤ b.val → b.val ≤ c.val →
      a.val^2+b.val^2+c.val^2=30 → a.val=1 ∧ b.val=2 ∧ c.val=5 := by decide
  ext ⟨a,b,c⟩
  simp only [reps,Set.mem_ofPred_eq,Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha,ab,bc,e,_⟩
    have hc : c < 6 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    obtain ⟨A,B,C⟩ := tab ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,hc⟩ ha ab bc e
    change a=1 at A
    change b=2 at B
    change c=5 at C
    rw [A,B,C]
  · intro h
    cases h
    decide


theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a223732_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn hm ht
  by_cases d : 5 ∣ n
  · by_cases cl : 25 ∣ n
    · exact h2 n hn hm cl ht
    have rest : ¬ 3 ∣ n ∨ 9 ∣ n := by
      by_contra! bad
      have := only_thirty ht d cl bad.1 bad.2
      omega
    obtain ⟨x,y,z,hx,hz,ux,⟨t,et⟩,ratio,N,_⟩ := ramified_five ht d cl
    rcases ratio with e|e
    · have eq : 5*x^2+25*t^2=n := by rw [← N,e,et]; ring
      have h := h3 x t hx (by omega) ux
      dsimp only at h
      rw [eq] at h
      exact h hn hm rest ht
    · have eq : 10*x^2+25*t^2=n := by rw [← N,e,et]; ring
      have h := h4 x t hx (by omega) ux
      dsimp only at h
      rw [eq] at h
      exact h hn hm rest ht
  · exact h1 n hn hm d ht

end Proof
end OMA.R_oeis_a223732_R1_H2_R1_H3_R1
