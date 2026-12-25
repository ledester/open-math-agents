import OMAReductions.R_oeis_a223732_R1_H2_R1_H1_R1

-- Credit: @ledester
-- The auxiliary lemmas through upper come from A223732Three in
-- reductions/oeis-a223732.R1.H2.R2.lean, with the stronger reflection
-- criterion from PR #362438. The progression argument below is new here.
namespace OMA.R_oeis_a223732_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a223732

def H1 : Prop := ∀ n : ℕ, 4500 < n → n % 8 = 3 → n % 3 = 1 → ¬ IsTerm n

def H2 : Prop := ∀ n : ℕ, 4500 < n → n % 8 = 3 → 9 ∣ n → ¬ IsTerm n

/-- The primitive binary form left by a signed arithmetic progression. -/
def H3 : Prop := ∀ n : ℕ, 4500 < n → n % 8 = 3 → ¬ 9 ∣ n →
  (∃ m u : ℤ, m % 6 = 1 ∧ (n:ℤ) = 3*(m^2+24*u^2) ∧
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ m → (p:ℤ) ∣ u → False)) →
  (∀ p : ℕ, p.Prime → p ∣ n → IsSquare (-24 : ZMod p)) → ¬ IsTerm n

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

private theorem line_norm (x y z t u v w : ℤ) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (X : x=t*u) (Y : y=t*v) (Z : z=t*w) :
    x^2+y^2+z^2 = u^2+v^2+w^2 := by
  have unit : t.natAbs=1 := by
    by_contra h
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd h
    have dt := Int.natCast_dvd.mpr pd
    rw [X,Y,Z] at P
    exact P p pp (dt.mul_right _) (dt.mul_right _) (dt.mul_right _)
  have tunit := Int.natAbs_eq t
  rw [unit] at tunit
  rcases tunit with h|h <;> norm_num at h <;> subst t <;> rw [X,Y,Z] <;> simp

private theorem bounded_line (x y z t u v w : ℤ) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (X : x=t*u) (Y : y=t*v) (Z : z=t*w) (bound : u^2+v^2+w^2≤65) :
    x^2+y^2+z^2 ≤ 65 :=
  (line_norm x y z t u v w P X Y Z).le.trans bound

private theorem planes_bound (x y z : ℤ) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (plus : x+y+z=0 ∨ 2*x=y+z ∨ 2*y=x+z ∨ 2*z=x+y ∨ x=2*y+2*z ∨ y=2*x+2*z ∨ z=2*x+2*y) (minus : x+y+(-z)=0 ∨ 2*x=y+(-z) ∨ 2*y=x+(-z) ∨ 2*(-z)=x+y ∨ x=2*y+2*(-z) ∨ y=2*x+2*(-z) ∨ (-z)=2*x+2*y) : x^2+y^2+z^2 ≤ 65 := by
  rcases plus with A|A|A|A|A|A|A <;> rcases minus with B|B|B|B|B|B|B
  · exact bounded_line x y z ((-1)*x) (-1) 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) (-2) (-1) 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x) 1 2 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) (-4) 1 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 4 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) (-2) (-1) (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) (-2) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x) 1 5 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+1*z) (-4) (-5) (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) (-2) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 4 (-6) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x) 1 2 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) 2 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) (-5) (-1) 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) 2 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y+(-1)*z) 5 4 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) (-4) 1 6 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x) 1 5 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) (-5) (-1) (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+1*z) 2 4 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+1*z) (-4) (-2) (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) (-4) 1 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+(-1)*z) (-4) (-5) 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) 2 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+(-1)*z) 2 4 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) (-2) (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y+(-1)*z) (-2) 2 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y+(-1)*z) (-2) 5 (-6) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 4 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) (-2) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y+1*z) 5 4 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+(-1)*z) (-4) (-2) 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y+1*z) (-2) 2 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x) 1 2 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x+1*z) (-5) 2 6 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 4 6 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) (-4) 1 (-6) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y+1*z) (-2) 5 6 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x+(-1)*z) (-5) 2 (-6) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)

private theorem choose_signs {n a b c : ℕ} (src : (a,b,c)∈reps n) (cl : n%3=2) :
    ∃ x y z : ℤ, 3∣x+y ∧ 3∣z ∧ (∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False) ∧
      x^2+y^2+z^2=(n:ℤ) ∧ x^4+y^4+z^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4 := by
  have N := src.2.2.2.1
  change a^2+b^2+c^2=n at N
  have NZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=n := by exact_mod_cast N
  have P := original_prime src
  have table : ∀ i : ℕ, i<3 → ∀ j : ℕ, j<3 → ∀ k : ℕ, k<3 → (i^2+j^2+k^2)%3=2 → (k=0 ∧ (i+j)%3=0) ∨ (k=0 ∧ i=j) ∨ (j=0 ∧ (i+k)%3=0) ∨ (j=0 ∧ i=k) ∨ (i=0 ∧ (j+k)%3=0) ∨ (i=0 ∧ j=k) := by
    intro i hi j hj k hk h
    interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at *
  have red (x : ℕ) : x ≡ x%3 [MOD 3] := by simp [Nat.ModEq]
  have R := (((red a).pow 2).add ((red b).pow 2)).add ((red c).pow 2)
  change (a^2+b^2+c^2)%3 = _ at R
  have cl' := table (a%3) (by omega) (b%3) (by omega) (c%3) (by omega) (R.symm.trans (by rw [N]; exact cl))
  rcases cl' with h|h|h|h|h|h
  · refine ⟨(a:ℤ),(b:ℤ),(c:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp A B C
    · linarith only [NZ]
    · ring
  · refine ⟨(a:ℤ),-(b:ℤ),(c:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp A (dvd_neg.mp B) C
    · linarith only [NZ]
    · ring
  · refine ⟨(a:ℤ),(c:ℤ),(b:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp A C B
    · linarith only [NZ]
    · ring
  · refine ⟨(a:ℤ),-(c:ℤ),(b:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp A C (dvd_neg.mp B)
    · linarith only [NZ]
    · ring
  · refine ⟨(b:ℤ),(c:ℤ),(a:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp C A B
    · linarith only [NZ]
    · ring
  · refine ⟨(b:ℤ),-(c:ℤ),(a:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp C A (dvd_neg.mp B)
    · linarith only [NZ]
    · ring

/-- Above 65, a number congruent to 2 modulo 3 never has just one primitive
unordered representation by three positive squares. -/
theorem upper (n : ℕ) (cl : n%3=2) (ht : IsTerm n) : n≤65 := by
  obtain ⟨⟨a,b,c⟩,uniq⟩ := Set.encard_eq_one.mp ht.2
  have src : (a,b,c)∈reps n := by rw [uniq]; exact Set.mem_singleton _
  obtain ⟨x,y,z,s,d,P,N,Q⟩ := choose_signs src cl
  have F := reflect ht src (by omega) x y z (by exact dvd_add s d) P N Q
  have G := reflect ht src (by omega) x y (-z) (by exact dvd_add s (dvd_neg.mpr d))
    (fun p hp A B C => P p hp A B (dvd_neg.mp C))
    (by simpa using N) (by linear_combination Q)
  have bd := planes_bound x y z P F G
  omega


private theorem signedUnit (a : ℕ) (h : ¬ 3 ∣ a) (o : a%2=1) :
    ∃ x : ℤ, (x=a ∨ x= -(a:ℤ)) ∧ x%6=1 := by
  by_cases e : a%6=1
  · exact ⟨a,.inl rfl,by omega⟩
  · have ha : a%6=5 := by
      have h6 : a%6<6 := Nat.mod_lt _ (by decide)
      interval_cases d : a%6 <;> omega
    exact ⟨-(a:ℤ),.inr rfl,by omega⟩

private theorem signDvd {x : ℤ} {a : ℕ} (h : x=a ∨ x= -(a:ℤ))
    {p : ℕ} (d : (p:ℤ) ∣ x) : (p:ℤ) ∣ (a:ℤ) := by
  rcases h with rfl|rfl
  · exact d
  · exact dvd_neg.mp d

/-- After reordering and signing, the coordinates are m-6u, m, m+6u. -/
theorem progression {n : ℕ} (ht : IsTerm n) (hn : n%8=3)
    (d3 : 3 ∣ n) (cl3 : ¬ 9 ∣ n) :
    ∃ m u : ℤ, m%6=1 ∧ (n:ℤ) = 3*(m^2+24*u^2) ∧
      (∀ p : ℕ, p.Prime → (p:ℤ) ∣ m → (p:ℤ) ∣ u → False) := by
  obtain ⟨⟨x,y,z⟩,uniq⟩ := Set.encard_eq_one.mp ht.2
  have src : (x,y,z)∈reps n := by rw [uniq]; exact Set.mem_singleton _
  have P := original_prime src
  have N : x^2+y^2+z^2=n := src.2.2.2.1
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

  have odd : x%2=1 ∧ y%2=1 ∧ z%2=1 := by
    have sq (a : ℕ) : a^2%4=a%2 := by
      rw [Nat.pow_mod]
      have bound : a%4<4 := Nat.mod_lt _ (by decide)
      interval_cases h : a%4 <;> norm_num <;> omega
    have h4 : (x^2+y^2+z^2)%4=3 := by rw [N]; omega
    have := sq x
    have := sq y
    have := sq z
    omega
  obtain ⟨a,ha,oa⟩ := signedUnit x units.1 odd.1
  obtain ⟨b,hb,ob⟩ := signedUnit y units.2.1 odd.2.1
  obtain ⟨c,hc,oc⟩ := signedUnit z units.2.2 odd.2.2
  have R : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ a → (p:ℤ) ∣ b → (p:ℤ) ∣ c → False :=
    fun p hp A B C => P p hp (signDvd ha A) (signDvd hb B) (signDvd hc C)
  have E : a^2+b^2+c^2=(n:ℤ) := by
    have e : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=n := by exact_mod_cast N
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> simpa using e
  have F := reflect ht src cl3 a b c (by omega) R E (moment ht src a b c (by omega) R E)
  have plane : 2*a=b+c ∨ 2*b=a+c ∨ 2*c=a+b := by omega
  have form (m l r : ℤ) (om : m%6=1) (ol : l%6=1) (e : 2*m=l+r)
      (sum : m^2+l^2+r^2=(n:ℤ))
      (pr : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ m → (p:ℤ) ∣ l → (p:ℤ) ∣ r → False) :
      ∃ u : ℤ, (n:ℤ) = 3*(m^2+24*u^2) ∧
        (∀ p : ℕ, p.Prime → (p:ℤ) ∣ m → (p:ℤ) ∣ u → False) := by
    let u := l/6-m/6
    have el : l=m+6*u := by unfold u; omega
    have er : r=m-6*u := by omega
    refine ⟨u,by rw [← sum,el,er]; ring,?_⟩
    intro p hp dm du
    have d := dvd_mul_of_dvd_right du (6:ℤ)
    exact pr p hp dm (el.symm ▸ dvd_add dm d) (er.symm ▸ dvd_sub dm d)
  rcases plane with h|h|h
  · obtain ⟨u,e,g⟩ := form a b c oa ob h E R
    exact ⟨a,u,oa,e,g⟩
  · obtain ⟨u,e,g⟩ := form b a c ob oa h (by linarith only [E]) (fun p hp B A C => R p hp A B C)
    exact ⟨b,u,ob,e,g⟩
  · obtain ⟨u,e,g⟩ := form c a b oc oa h (by linarith only [E]) (fun p hp C A B => R p hp A B C)
    exact ⟨c,u,oc,e,g⟩

/-- Every prime divisor must admit a square root of -24. -/
theorem residue {n : ℕ} (ht : IsTerm n) (hn : n%8=3)
    (d3 : 3 ∣ n) (cl3 : ¬ 9 ∣ n) (p : ℕ) (hp : p.Prime) (dp : p ∣ n) :
    IsSquare (-24 : ZMod p) := by
  obtain ⟨m,u,_,e,pr⟩ := progression ht hn d3 cl3
  by_cases q : p=3
  · subst p
    exact ⟨0,by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have nz : (3 : ZMod p) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    exact q (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp d).resolve_left hp.ne_one)
  have g := congrArg (fun t : ℤ => (t : ZMod p)) e
  push_cast at g
  rw [(ZMod.natCast_eq_zero_iff n p).mpr dp] at g
  have f := (mul_eq_zero.mp g.symm).resolve_left nz
  have nu : (u : ZMod p) ≠ 0 := by
    intro h
    rw [h] at f
    have hm : (m:ZMod p)=0 := by simpa using f
    exact pr p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  refine ⟨(m:ZMod p)/u,?_⟩
  field_simp
  linear_combination -f

/-- The prime 13 obstructs every member of this arithmetic progression. -/
theorem excluded_progression (k : ℕ) : ¬ IsTerm (195+936*k) := by
  intro ht
  obtain ⟨r,hr⟩ := residue ht (by omega) (by omega) (by omega) 13 (by decide) (by omega)
  have no : ∀ t : ZMod 13, (-24 : ZMod 13) ≠ t*t := by decide
  exact no r hr

theorem main : H1 → H2 → H3 → OMA.R_oeis_a223732_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn hm ht
  by_cases d : 3 ∣ n
  · by_cases c : 9 ∣ n
    · exact h2 n hn hm c ht
    exact h3 n hn hm c (progression ht hm d c) (residue ht hm d c) ht
  by_cases e : n%3=1
  · exact h1 n hn hm e ht
  have := upper n (by omega) ht
  omega

end Proof
end OMA.R_oeis_a223732_R1_H2_R1_H1_R1_H2_R1
