import Std

namespace Althofer

/-- Remove every factor of 2. The value at zero is unused. -/
def strip (n : Nat) : Nat :=
  if h : n > 0 ∧ n % 2 = 0 then strip (n / 2) else n
termination_by n
decreasing_by omega

theorem strip_odd {n : Nat} (ho : n % 2 = 1) : strip n = n := by
  rw [strip, dif_neg (by omega)]

theorem strip_two (n : Nat) : strip (2*n) = strip n := by
  by_cases h : n = 0
  · simp [h]
  rw [strip, dif_pos (by omega), show 2*n/2 = n by omega]

theorem strip_pow (k n : Nat) : strip (2^k*n) = strip n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc, strip_two, ih]

theorem strip_spec (n : Nat) (h : 0 < n) : strip n % 2 = 1 ∧ strip n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have hd := ih (n / 2) (by omega) (by omega)
      rw [strip, dif_pos ⟨h, he⟩]
      omega
    · rw [strip_odd (by omega : n % 2 = 1)]
      omega

def E (n : Nat) := if n % 4 = 1 then (3*n-1)/2 else (3*n+1)/2
def L (n : Nat) := if n % 4 = 1 then strip (3*n+1) else strip (3*n-1)
def Live (n : Nat) := 1 < n ∧ n % 2 = 1

theorem e_live {n} (h : Live n) : Live (E n) ∧ n < E n := by
  unfold Live E at *
  split <;> omega

theorem l_spec {n} (h : Live n) : L n % 2 = 1 ∧ 4 * L n ≤ 3*n+1 ∧ L n < n := by
  unfold Live at h
  unfold L
  split
  · have hs := strip_spec ((3*n+1)/4) (by omega)
    rw [show 3*n+1 = 2^2*((3*n+1)/4) by omega, strip_pow]
    omega
  · have hs := strip_spec ((3*n-1)/4) (by omega)
    rw [show 3*n-1 = 2^2*((3*n-1)/4) by omega, strip_pow]
    omega

/-- The two ordered functions are exactly the two legal choices. -/
theorem moves {n} (h : Live n) :
    (E n = strip (3*n-1) ∧ L n = strip (3*n+1)) ∨
    (E n = strip (3*n+1) ∧ L n = strip (3*n-1)) := by
  have ho := (e_live h).1.2
  have hn := h.2
  by_cases hc : n % 4 = 1
  · left
    refine ⟨?_, by simp [L,hc]⟩
    have he : 3*n-1 = 2 * E n := by simp only [E, if_pos hc]; omega
    rw [he, strip_two, strip_odd ho]
  · right
    refine ⟨?_, by simp [L,hc]⟩
    have he : 3*n+1 = 2 * E n := by simp only [E, if_neg hc]; omega
    rw [he, strip_two, strip_odd ho]

/-- Finite strategy trees. True means a win, false means a loss.
    The two subtrees at a loss may have different heights. -/
inductive Cert : Nat → Bool → Prop
  | terminal : Cert 1 false
  | high {n} : Live n → Cert (E n) false → Cert n true
  | low {n} : Live n → Cert (L n) false → Cert n true
  | both {n} : Live n → Cert (E n) true → Cert (L n) true → Cert n false

abbrev N (n : Nat) := Cert n true
abbrev P (n : Nat) := Cert n false
def D (n : Nat) := Live n ∧ ¬ N n ∧ ¬ P n

theorem exclusive {n b} (h : Cert n b) : ¬ Cert n (!b) := by
  induction h with
  | terminal =>
    intro hw
    cases hw with
    | high h _ | low h _ => exact Nat.lt_irrefl 1 h.1
  | high h _ ih =>
    intro hp
    cases hp with
    | terminal => exact Nat.lt_irrefl 1 h.1
    | both _ he _ => exact ih he
  | low h _ ih =>
    intro hp
    cases hp with
    | terminal => exact Nat.lt_irrefl 1 h.1
    | both _ _ hl => exact ih hl
  | both _ _ _ ihe ihl =>
    intro hw
    cases hw with
    | high _ he => exact ihe he
    | low _ hl => exact ihl hl

theorem clash {n} (hw : N n) (hp : P n) : False := exclusive hw hp

structure Link (n a b : Nat) : Prop where
  live : Live n
  hi : E n = a
  lo : L n = b

namespace Link
variable {n a b : Nat} (e : Link n a b)
include e

theorem win (h : N n) : P a ∨ P b := by
  rw [← e.hi, ← e.lo]
  cases h with
  | high _ h => exact .inl h
  | low _ h => exact .inr h

theorem loss (h : P n) : N a ∧ N b := by
  rw [← e.hi, ← e.lo]
  have hl := e.live
  cases h with
  | terminal => exact False.elim (Nat.lt_irrefl 1 hl.1)
  | both _ ha hb => exact ⟨ha, hb⟩

theorem winA (h : P a) : N n := Cert.high e.live (e.hi.symm ▸ h)
theorem winB (h : P b) : N n := Cert.low e.live (e.lo.symm ▸ h)
theorem lossAB (ha : N a) (hb : N b) : P n :=
  Cert.both e.live (e.hi.symm ▸ ha) (e.lo.symm ▸ hb)

theorem forceA (h : N n) (hb : N b) : P a := (e.win h).resolve_right (clash hb)
theorem forceB (h : N n) (ha : N a) : P b := (e.win h).resolve_left (clash ha)
end Link

theorem linkRaw {n a b : Nat} (k : Nat) (h : Live n) (ha : E n = a)
    (hb : (if n % 4 = 1 then 3*n+1 else 3*n-1) = 2^k*b) :
    Link n a (strip b) := by
  refine ⟨h, ha, ?_⟩
  unfold L
  split <;> split at hb <;> first | contradiction | rw [hb, strip_pow]

theorem linkOdd {n a b : Nat} (k : Nat) (h : Live n) (ha : E n = a)
    (hb : (if n % 4 = 1 then 3*n+1 else 3*n-1) = 2^k*b) (ho : b%2=1) :
    Link n a b := by
  have he := linkRaw k h ha hb
  rwa [strip_odd ho] at he

def Run : Nat → Nat → Prop
  | 0, _ => True
  | k+1, n => N (L n) ∧ Run k (E n)

theorem Link.take {n a b k} (e : Link n a b) (h : Run (k+1) n) : N b ∧ Run k a := by
  rw [← e.hi, ← e.lo]
  exact h

theorem Run.shorten {i j n} (h : Run j n) (hij : i ≤ j) : Run i n := by
  induction i generalizing j n with
  | zero => trivial
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Run] at h ⊢
      exact ⟨h.1, ih h.2 (by omega)⟩

def Block (m r k : Nat) := ∀ n, Live n → n % m = r → ¬ Run k n

theorem Block.split {m r k a b : Nat}
    (h : Block (2*m) r a) (g : Block (2*m) (m+r) b)
    (ha : a ≤ k) (hb : b ≤ k) (hm : m > 0) : Block m r k := by
  intro n hn he hr
  have h1 : n % (2*m) = r ∨ n % (2*m) = m+r := by
    have hh := Nat.mod_lt n (by omega : 0 < 2*m)
    have hs : (n % (2*m)) % m = r := by
      rw [Nat.mod_mod_of_dvd n (by exact ⟨2, Nat.mul_comm 2 m⟩), he]
    have hl := Nat.mod_lt n hm
    have hd := Nat.mod_add_div (n % (2*m)) m
    by_cases hlt : n%(2*m) < m
    · left
      rwa [Nat.mod_eq_of_lt hlt] at hs
    · right
      have hq : n%(2*m)/m = 1 := by
        apply Nat.le_antisymm
        · have htwo := (Nat.div_lt_iff_lt_mul hm).2 (by omega : n%(2*m) < 2*m)
          omega
        · exact (Nat.le_div_iff_mul_le hm).2 (by omega)
      rw [hq, Nat.mul_one] at hd
      omega
  rcases h1 with hu|hu
  · exact h n hn hu (hr.shorten ha)
  · exact g n hn hu (hr.shorten hb)

theorem Block.shift {m r s k : Nat} (h : Block m s k)
    (hf : ∀ t, E ((2*m)*t+r) = m*(3*t + E r / m)+s) :
    Block (2*m) r (k+1) := by
  intro n hn he hr
  rw [Run] at hr
  apply h (E n) (e_live hn).1 _ hr.2
  have hu : 2*m*(n/(2*m))+r = n := by rw [← he, Nat.div_add_mod]
  have hv := hf (n/(2*m))
  rw [hu] at hv
  rw [hv, Nat.add_comm, Nat.add_mul_mod_self_left]
  have hzero := hf 0
  simp only [Nat.mul_zero, Nat.zero_add] at hzero
  have hm := Nat.div_add_mod (E r) m
  have hr' : s = E r % m := by omega
  rw [hr', Nat.mod_mod]

/-- When the orientation depends on a higher bit, keep the pair unordered. -/
def Pair (n a b : Nat) := Link n a b ∨ Link n b a

theorem pairRaw {n a b : Nat} (h : Live n)
    (ha : 3*n-1 = 2*a) (hb : 3*n+1 = 2*b) : Pair n (strip a) (strip b) := by
  have hm := moves h
  rw [ha, hb, strip_two, strip_two] at hm
  exact hm.imp (fun p => ⟨h,p.1,p.2⟩) (fun p => ⟨h,p.1,p.2⟩)

namespace Pair
variable {n a b : Nat} (e : Pair n a b)
include e
theorem win (h : N n) : P a ∨ P b := e.elim (·.win h) (fun j => (j.win h).symm)
theorem loss (h : P n) : N a ∧ N b := e.elim (·.loss h) (fun j => (j.loss h).symm)
theorem winA (h : P a) : N n := e.elim (·.winA h) (·.winB h)
theorem winB (h : P b) : N n := e.elim (·.winB h) (·.winA h)
theorem lossAB (ha : N a) (hb : N b) : P n :=
  e.elim (·.lossAB ha hb) (·.lossAB hb ha)
theorem forceA (h : N n) (hb : N b) : P a := (e.win h).resolve_right (clash hb)
theorem forceB (h : N n) (ha : N a) : P b := (e.win h).resolve_left (clash ha)
end Pair

set_option maxHeartbeats 1200000
set_option linter.unusedVariables false


/- Finite proof trees distinguish the actual game from exact, synchronized rounds. -/
namespace Sync
private theorem numLink (n a b k : Nat)
    (h : 1 < n ∧ n%2=1 ∧ E n = a ∧
      (if n%4=1 then 3*n+1 else 3*n-1) = 2^k*b ∧ b%2=1) : Link n a b :=
  linkOdd k ⟨h.1,h.2.1⟩ h.2.2.1 h.2.2.2.1 h.2.2.2.2

private theorem witnesses : P 203 ∧ N 17 := by
  have p1 := Cert.terminal
  have p43 := (numLink 43 65 1 7 (by decide)).winB p1
  have p11 := (numLink 11 17 1 5 (by decide)).winB p1
  have p29 := (numLink 29 43 11 3 (by decide)).lossAB p43 p11
  have p619 := (numLink 619 929 29 6 (by decide)).winB p29
  have p155 := (numLink 155 233 29 4 (by decide)).winB p29
  have p413 := (numLink 413 619 155 3 (by decide)).lossAB p619 p155
  have p551 := (numLink 551 827 413 2 (by decide)).winB p413
  have p275 := (numLink 275 413 103 3 (by decide)).winA p413
  have p367 := (numLink 367 551 275 2 (by decide)).lossAB p551 p275
  have p245 := (numLink 245 367 23 5 (by decide)).winA p367
  have p77 := (numLink 77 115 29 3 (by decide)).winB p29
  have p103 := (numLink 103 155 77 2 (by decide)).lossAB p155 p77
  have p137 := (numLink 137 205 103 2 (by decide)).winB p103
  have p5 := (numLink 5 7 1 4 (by decide)).winB p1
  have p7 := (numLink 7 11 5 2 (by decide)).lossAB p11 p5
  have p37 := (numLink 37 55 7 4 (by decide)).winB p7
  have p19 := (numLink 19 29 7 3 (by decide)).winA p29
  have p25 := (numLink 25 37 19 2 (by decide)).lossAB p37 p19
  have p17 := (numLink 17 25 13 2 (by decide)).winA p25
  have p91 := (numLink 91 137 17 4 (by decide)).lossAB p137 p17
  have p61 := (numLink 61 91 23 3 (by decide)).winA p91
  have p163 := (numLink 163 245 61 3 (by decide)).lossAB p245 p61
  have p1739 := (numLink 1739 2609 163 5 (by decide)).winB p163
  have p9899 := (numLink 9899 14849 29 10 (by decide)).winB p29
  have p4949 := (numLink 4949 7423 29 9 (by decide)).winB p29
  have p6599 := (numLink 6599 9899 4949 2 (by decide)).lossAB p9899 p4949
  have p4399 := (numLink 4399 6599 3299 2 (by decide)).winA p6599
  have p2933 := (numLink 2933 4399 275 5 (by decide)).lossAB p4399 p275
  have p1955 := (numLink 1955 2933 733 3 (by decide)).winA p2933
  have p2197 := (numLink 2197 3295 103 6 (by decide)).winB p103
  have p1099 := (numLink 1099 1649 103 5 (by decide)).winB p103
  have p1465 := (numLink 1465 2197 1099 2 (by decide)).lossAB p2197 p1099
  have p977 := (numLink 977 1465 733 2 (by decide)).winA p1465
  have p1303 := (numLink 1303 1955 977 2 (by decide)).lossAB p1955 p977
  have p869 := (numLink 869 1303 163 4 (by decide)).winA p1303
  have p1159 := (numLink 1159 1739 869 2 (by decide)).lossAB p1739 p869
  have p773 := (numLink 773 1159 145 4 (by decide)).winA p1159
  have p217 := (numLink 217 325 163 2 (by decide)).winB p163
  have p109 := (numLink 109 163 41 3 (by decide)).winA p163
  have p145 := (numLink 145 217 109 2 (by decide)).lossAB p217 p109
  have p193 := (numLink 193 289 145 2 (by decide)).winB p145
  have p515 := (numLink 515 773 193 3 (by decide)).lossAB p773 p193
  have p343 := (numLink 343 515 257 2 (by decide)).winA p515
  have p229 := (numLink 229 343 43 4 (by decide)).lossAB p343 p43
  have p305 := (numLink 305 457 229 2 (by decide)).winB p229
  have p203 := (numLink 203 305 19 5 (by decide)).lossAB p305 p19
  exact ⟨p203, p17⟩

def next (Q : Nat → Prop) (n : Nat) := Live n ∧ (Q (E n) ∨ Q (L n))
def exactP : Nat → Nat → Prop
  | 0, n => n=1
  | k+1, n => Live n ∧ next (exactP k) (E n) ∧ next (exactP k) (L n)

theorem sound {n k} (h : exactP k n) : P n := by
  induction k generalizing n with
  | zero =>
    rw [exactP] at h
    exact h.symm ▸ Cert.terminal
  | succ k ih =>
    have wins : ∀ m, next (exactP k) m → N m := by
      rintro m ⟨hm,hp|hp⟩
      · exact Cert.high hm (ih hp)
      · exact Cert.low hm (ih hp)
    rw [exactP] at h
    exact Cert.both h.1 (wins _ h.2.1) (wins _ h.2.2)

private theorem eleven {k} (h : next (exactP k) 11) : k=0 := by
  have e := numLink 11 17 1 5 (by decide)
  unfold next at h
  rw [e.hi,e.lo] at h
  rcases h.2 with he|he
  · exact False.elim (clash witnesses.2 (sound he))
  · cases k with
    | zero => rfl
    | succ k =>
      rw [exactP] at he
      exact False.elim (Nat.lt_irrefl 1 he.1.1)

private theorem nineteen {k} (h : next (exactP k) 19) : k=1 := by
  have e := numLink 19 29 7 3 (by decide)
  unfold next at h
  rw [e.hi,e.lo] at h
  have g := h.2
  cases k with
  | zero => simp [exactP] at g
  | succ k =>
    rcases g with h29|h7
    · rw [exactP,(numLink 29 43 11 3 (by decide)).lo] at h29
      rw [eleven h29.2.2]
    · rw [exactP,(numLink 7 11 5 2 (by decide)).hi] at h7
      rw [eleven h7.2.1]

private theorem no343 : ¬ next (exactP 0) 343 := by
  have e := numLink 343 515 257 2 (by decide)
  simp [next,e.hi,e.lo,exactP]

theorem mismatch : P 203 ∧ (∀ k, ¬ exactP k 203) := by
  refine ⟨witnesses.1, ?_⟩
  intro k h
  cases k with
  | zero => simp [exactP] at h
  | succ k =>
    have e := numLink 203 305 19 5 (by decide)
    rw [exactP,e.hi,e.lo] at h
    have hw := h.2.1
    have q := numLink 305 457 229 2 (by decide)
    unfold next at hw
    rw [nineteen h.2.2,q.hi,q.lo] at hw
    rcases hw.2 with h457|h229
    · rw [exactP,(numLink 457 685 343 2 (by decide)).lo] at h457
      exact no343 h457.2.2
    · rw [exactP,(numLink 229 343 43 4 (by decide)).hi] at h229
      exact no343 h229.2.1

#print axioms mismatch
end Sync

namespace Sync
/-- The literal two unions in the brief miss 203 on both sides. -/
theorem omitted_203 : P 203 ∧
    (∀ k, ¬ exactP k 203) ∧ (∀ k, ¬ next (exactP k) 203) := by
  refine ⟨mismatch.1, mismatch.2, ?_⟩
  rintro k ⟨hm,hp|hp⟩
  · exact clash (Cert.high hm (sound hp)) mismatch.1
  · exact clash (Cert.low hm (sound hp)) mismatch.1

#print axioms omitted_203
end Sync


/-- Equivalent positions in the original game. -/
structure Same (x y : Nat) : Prop where
  win : N x ↔ N y
  loss : P x ↔ P y
  draw : D x ↔ D y

theorem Pair.flip {x a b} (p : Pair x a b) : Pair x b a := Or.symm p
theorem Link.pair {x a b} (p : Link x a b) : Pair x a b := Or.inl p
theorem Pair.live {x a b} (p : Pair x a b) : Live x := p.elim (·.live) (·.live)

/-- Both replies reach y. The other two grandchildren cover both moves from y. -/
theorem diamond {x a b y u v i j k l}
    (X : Pair x a b) (A : Pair a y u) (B : Pair b y v)
    (Y : Pair y i j) (U : Pair u i k) (V : Pair v j l) : Same x y := by
  have hw : N x ↔ N y := by
    constructor
    · intro h
      rcases X.win h with ha | hb
      · exact (A.loss ha).1
      · exact (B.loss hb).1
    · intro h
      rcases Y.win h with hi | hj
      · exact X.winA (A.lossAB h (U.winA hi))
      · exact X.winB (B.lossAB h (V.winA hj))
  have hp : P x ↔ P y := by
    constructor
    · intro h
      obtain ⟨ha,hb⟩ := X.loss h
      rcases A.win ha with hy|hu
      · exact hy
      rcases B.win hb with hy|hv
      · exact hy
      exact Y.lossAB (U.loss hu).1 (V.loss hv).1
    · exact fun h => X.lossAB (A.winA h) (B.winA h)
  exact ⟨hw,hp,fun h => ⟨Y.live,mt hw.mpr h.2.1,mt hp.mpr h.2.2⟩,
               fun h => ⟨X.live,mt hw.mp h.2.1,mt hp.mp h.2.2⟩⟩

theorem same_32_33 (t : Nat) : Same (32*t+33) (36*t+37) := by
  have e0 : Link (32*t+33) (48*t+49) (24*t+25) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e1 : Link (48*t+49) (72*t+73) (36*t+37) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e2 : Link (24*t+25) (36*t+37) (18*t+19) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e3 : Link (36*t+37) (54*t+55) (strip (27*t+28)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e4 : Link (72*t+73) (108*t+109) (54*t+55) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Pair (18*t+19) (strip (27*t+28)) (strip (27*t+29)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  exact diamond e0.pair e1.pair.flip e2.pair e3.pair e4.pair.flip e5

theorem same_32_31 (t : Nat) : Same (32*t+31) (36*t+35) := by
  have e0 : Link (32*t+31) (48*t+47) (24*t+23) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e1 : Link (48*t+47) (72*t+71) (36*t+35) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e2 : Link (24*t+23) (36*t+35) (18*t+17) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e3 : Link (36*t+35) (54*t+53) (strip (27*t+26)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e4 : Link (72*t+71) (108*t+107) (54*t+53) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Pair (18*t+17) (strip (27*t+25)) (strip (27*t+26)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  exact diamond e0.pair e1.pair.flip e2.pair e3.pair e4.pair.flip e5.flip

theorem same_32_9 (t : Nat) : Same (32*t+9) (18*t+5) := by
  have e0 : Link (32*t+9) (48*t+13) (24*t+7) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e1 : Link (48*t+13) (72*t+19) (18*t+5) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e2 : Link (24*t+7) (36*t+11) (18*t+5) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e3 : Pair (18*t+5) (strip (27*t+7)) (strip (27*t+8)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e4 : Link (72*t+19) (108*t+29) (strip (27*t+7)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e5 : Link (36*t+11) (54*t+17) (strip (27*t+8)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  exact diamond e0.pair e1.pair.flip e2.pair.flip e3 e4.pair.flip e5.pair.flip

theorem same_32_23 (t : Nat) : Same (32*t+23) (18*t+13) := by
  have e0 : Link (32*t+23) (48*t+35) (24*t+17) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e1 : Link (48*t+35) (72*t+53) (18*t+13) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e2 : Link (24*t+17) (36*t+25) (18*t+13) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e3 : Pair (18*t+13) (strip (27*t+19)) (strip (27*t+20)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e4 : Link (72*t+53) (108*t+79) (strip (27*t+20)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e5 : Link (36*t+25) (54*t+37) (strip (27*t+19)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  exact diamond e0.pair e1.pair.flip e2.pair.flip e3.flip e4.pair.flip e5.pair.flip

theorem same_128_51 (t : Nat) : Same (128*t+51) (72*t+29) := by
  have e0 : Link (128*t+51) (192*t+77) (48*t+19) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e1 : Link (192*t+77) (288*t+115) (72*t+29) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e2 : Link (48*t+19) (72*t+29) (18*t+7) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e3 : Link (72*t+29) (108*t+43) (strip (27*t+11)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e4 : Link (288*t+115) (432*t+173) (108*t+43) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Pair (18*t+7) (strip (27*t+10)) (strip (27*t+11)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  exact diamond e0.pair e1.pair.flip e2.pair e3.pair e4.pair.flip e5.flip

theorem same_128_77 (t : Nat) : Same (128*t+77) (72*t+43) := by
  have e0 : Link (128*t+77) (192*t+115) (48*t+29) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e1 : Link (192*t+115) (288*t+173) (72*t+43) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e2 : Link (48*t+29) (72*t+43) (18*t+11) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e3 : Link (72*t+43) (108*t+65) (strip (27*t+16)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e4 : Link (288*t+173) (432*t+259) (108*t+65) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Pair (18*t+11) (strip (27*t+16)) (strip (27*t+17)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  exact diamond e0.pair e1.pair.flip e2.pair e3.pair e4.pair.flip e5
private theorem ban_4_1 : Block 32 1 3 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 32*t+33 := ⟨n/32-1, by omega⟩
  have e0 : Link (32*t+33) (48*t+49) ((24*t+25)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (48*t+49) (72*t+73) ((36*t+37)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (72*t+73) (108*t+109) ((54*t+55)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (36*t+37) (54*t+55) (strip (27*t+28)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e4 : Link (24*t+25) (36*t+37) ((18*t+19)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Pair (18*t+19) (strip (27*t+28)) (strip (27*t+29)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have v2 := e3.forceB n1 n2
  have v4 := e4.forceB n0 n1
  have v5 := (e5.loss v4).1
  exact clash v5 v2

private theorem ban_4_31 : Block 32 31 3 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 32*t+31 := ⟨n/32, by omega⟩
  have e0 : Link (32*t+31) (48*t+47) ((24*t+23)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (48*t+47) (72*t+71) ((36*t+35)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (72*t+71) (108*t+107) ((54*t+53)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (36*t+35) (54*t+53) (strip (27*t+26)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e4 : Link (24*t+23) (36*t+35) ((18*t+17)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Pair (18*t+17) (strip (27*t+25)) (strip (27*t+26)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have v2 := e3.forceB n1 n2
  have v4 := e4.forceB n0 n1
  have v5 := (e5.loss v4).2
  exact clash v5 v2

private theorem ban_4_9 : Block 32 9 3 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 32*t+9 := ⟨n/32, by omega⟩
  have e0 : Link (32*t+9) (48*t+13) ((24*t+7)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (48*t+13) (72*t+19) ((18*t+5)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (72*t+19) (108*t+29) (strip (27*t+7)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Pair (18*t+5) (strip (27*t+7)) (strip (27*t+8)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e4 : Link (24*t+7) (36*t+11) ((18*t+5)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Link (36*t+11) (54*t+17) (strip (27*t+8)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v2 := e3.forceB n1 n2
  have v4 := e4.forceA n0 n1
  have v5 := (e5.loss v4).2
  exact clash v5 v2

private theorem ban_4_23 : Block 32 23 3 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 32*t+23 := ⟨n/32, by omega⟩
  have e0 : Link (32*t+23) (48*t+35) ((24*t+17)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (48*t+35) (72*t+53) ((18*t+13)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (72*t+53) (108*t+79) (strip (27*t+20)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Pair (18*t+13) (strip (27*t+19)) (strip (27*t+20)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e4 : Link (24*t+17) (36*t+25) ((18*t+13)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Link (36*t+25) (54*t+37) (strip (27*t+19)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v2 := e3.forceA n1 n2
  have v4 := e4.forceA n0 n1
  have v5 := (e5.loss v4).2
  exact clash v5 v2

private theorem ban_6_77 : Block 128 77 3 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 128*t+77 := ⟨n/128, by omega⟩
  have e0 : Link (128*t+77) (192*t+115) ((48*t+29)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (192*t+115) (288*t+173) ((72*t+43)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (288*t+173) (432*t+259) ((108*t+65)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (72*t+43) (108*t+65) (strip (27*t+16)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e4 : Link (48*t+29) (72*t+43) ((18*t+11)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Pair (18*t+11) (strip (27*t+16)) (strip (27*t+17)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have v2 := e3.forceB n1 n2
  have v4 := e4.forceB n0 n1
  have v5 := (e5.loss v4).1
  exact clash v5 v2

private theorem ban_6_51 : Block 128 51 3 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 128*t+51 := ⟨n/128, by omega⟩
  have e0 : Link (128*t+51) (192*t+77) ((48*t+19)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (192*t+77) (288*t+115) ((72*t+29)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (288*t+115) (432*t+173) ((108*t+43)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (72*t+29) (108*t+43) (strip (27*t+11)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e4 : Link (48*t+19) (72*t+29) ((18*t+7)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Pair (18*t+7) (strip (27*t+10)) (strip (27*t+11)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have v2 := e3.forceB n1 n2
  have v4 := e4.forceB n0 n1
  have v5 := (e5.loss v4).2
  exact clash v5 v2

private theorem ban_9_913 : Block 1024 913 5 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 1024*t+913 := ⟨n/1024, by omega⟩
  have e0 : Link (1024*t+913) (1536*t+1369) ((768*t+685)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (1536*t+1369) (2304*t+2053) ((1152*t+1027)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (2304*t+2053) (3456*t+3079) ((432*t+385)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (3456*t+3079) (5184*t+4619) ((2592*t+2309)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (5184*t+4619) (7776*t+6929) ((486*t+433)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (768*t+685) (1152*t+1027) ((288*t+257)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e6 : Link (288*t+257) (432*t+385) ((216*t+193)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e7 : Link (1152*t+1027) (1728*t+1541) ((432*t+385)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e8 : Link (1728*t+1541) (2592*t+2311) ((324*t+289)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Link (216*t+193) (324*t+289) ((162*t+145)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Pair (162*t+145) (strip (243*t+217)) (strip (243*t+218)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e11 : Link (324*t+289) (486*t+433) (strip (243*t+217)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v2 := e5.forceB n0 n1
  have v3 := (e6.loss v2).2
  have v5 := e7.forceA n1 n2
  have v6 := (e8.loss v5).2
  have v7 := e9.forceB v3 v6
  have v8 := (e10.loss v7).1
  have v10 := e11.forceB v6 n4
  exact clash v8 v10

private theorem ban_9_111 : Block 1024 111 5 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 1024*t+111 := ⟨n/1024, by omega⟩
  have e0 : Link (1024*t+111) (1536*t+167) ((768*t+83)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (1536*t+167) (2304*t+251) ((1152*t+125)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (2304*t+251) (3456*t+377) ((432*t+47)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (3456*t+377) (5184*t+565) ((2592*t+283)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (5184*t+565) (7776*t+847) ((486*t+53)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (768*t+83) (1152*t+125) ((288*t+31)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e6 : Link (288*t+31) (432*t+47) ((216*t+23)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e7 : Link (1152*t+125) (1728*t+187) ((432*t+47)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e8 : Link (1728*t+187) (2592*t+281) ((324*t+35)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Link (216*t+23) (324*t+35) ((162*t+17)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Pair (162*t+17) (strip (243*t+25)) (strip (243*t+26)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e11 : Link (324*t+35) (486*t+53) (strip (243*t+26)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v2 := e5.forceB n0 n1
  have v3 := (e6.loss v2).2
  have v5 := e7.forceA n1 n2
  have v6 := (e8.loss v5).2
  have v7 := e9.forceB v3 v6
  have v8 := (e10.loss v7).2
  have v10 := e11.forceB v6 n4
  exact clash v8 v10

private theorem ban_10_345 : Block 2048 345 7 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048*t+345 := ⟨n/2048, by omega⟩
  have e0 : Link (2048*t+345) (3072*t+517) ((1536*t+259)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (3072*t+517) (4608*t+775) ((576*t+97)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (4608*t+775) (6912*t+1163) ((3456*t+581)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (6912*t+1163) (10368*t+1745) ((648*t+109)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (10368*t+1745) (15552*t+2617) ((7776*t+1309)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (15552*t+2617) (23328*t+3925) ((11664*t+1963)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n5, r6⟩ := e5.take r5
  have e6 : Link (23328*t+3925) (34992*t+5887) (strip (2187*t+368)) :=
    linkRaw 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  obtain ⟨n6, r7⟩ := e6.take r6
  have e7 : Link (1536*t+259) (2304*t+389) ((576*t+97)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e8 : Link (2304*t+389) (3456*t+583) ((432*t+73)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Link (432*t+73) (648*t+109) ((324*t+55)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Link (324*t+55) (486*t+83) (strip (243*t+41)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e11 : Link (648*t+109) (972*t+163) (strip (243*t+41)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e12 : Link (972*t+163) (1458*t+245) (strip (729*t+122)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e13 : Pair (1458*t+245) (strip (2187*t+367)) (strip (2187*t+368)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e14 : Link (3456*t+581) (5184*t+871) ((648*t+109)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e15 : Link (5184*t+871) (7776*t+1307) ((3888*t+653)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e16 : Link (3888*t+653) (5832*t+979) ((1458*t+245)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e17 : Link (5832*t+979) (8748*t+1469) (strip (2187*t+367)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v3 := e7.forceA n0 n1
  have v4 := (e8.loss v3).2
  have v5 := e9.forceB v4 n3
  have v6 := (e10.loss v5).2
  have v7 := e11.forceA n3 v6
  have v8 := (e12.loss v7).1
  have v10 := e13.forceA v8 n6
  have v12 := e14.forceA n2 n3
  have v13 := (e15.loss v12).2
  have v14 := e16.forceA v13 v8
  have v15 := (e17.loss v14).2
  exact clash v15 v10

private theorem ban_10_1703 : Block 2048 1703 7 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048*t+1703 := ⟨n/2048, by omega⟩
  have e0 : Link (2048*t+1703) (3072*t+2555) ((1536*t+1277)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (3072*t+2555) (4608*t+3833) ((576*t+479)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (4608*t+3833) (6912*t+5749) ((3456*t+2875)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (6912*t+5749) (10368*t+8623) ((648*t+539)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (10368*t+8623) (15552*t+12935) ((7776*t+6467)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (15552*t+12935) (23328*t+19403) ((11664*t+9701)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n5, r6⟩ := e5.take r5
  have e6 : Link (23328*t+19403) (34992*t+29105) (strip (2187*t+1819)) :=
    linkRaw 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  obtain ⟨n6, r7⟩ := e6.take r6
  have e7 : Link (1536*t+1277) (2304*t+1915) ((576*t+479)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e8 : Link (2304*t+1915) (3456*t+2873) ((432*t+359)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Link (432*t+359) (648*t+539) ((324*t+269)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Link (324*t+269) (486*t+403) (strip (243*t+202)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e11 : Link (648*t+539) (972*t+809) (strip (243*t+202)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e12 : Link (972*t+809) (1458*t+1213) (strip (729*t+607)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e13 : Pair (1458*t+1213) (strip (2187*t+1819)) (strip (2187*t+1820)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e14 : Link (3456*t+2875) (5184*t+4313) ((648*t+539)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e15 : Link (5184*t+4313) (7776*t+6469) ((3888*t+3235)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e16 : Link (3888*t+3235) (5832*t+4853) ((1458*t+1213)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e17 : Link (5832*t+4853) (8748*t+7279) (strip (2187*t+1820)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v3 := e7.forceA n0 n1
  have v4 := (e8.loss v3).2
  have v5 := e9.forceB v4 n3
  have v6 := (e10.loss v5).2
  have v7 := e11.forceA n3 v6
  have v8 := (e12.loss v7).1
  have v10 := e13.forceB v8 n6
  have v12 := e14.forceA n2 n3
  have v13 := (e15.loss v12).2
  have v14 := e16.forceA v13 v8
  have v15 := (e17.loss v14).2
  exact clash v15 v10

private theorem ban_10_473 : Block 2048 473 6 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048*t+473 := ⟨n/2048, by omega⟩
  have e0 : Link (2048*t+473) (3072*t+709) ((1536*t+355)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (3072*t+709) (4608*t+1063) ((576*t+133)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (4608*t+1063) (6912*t+1595) ((3456*t+797)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (6912*t+1595) (10368*t+2393) ((1296*t+299)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (10368*t+2393) (15552*t+3589) ((7776*t+1795)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (15552*t+3589) (23328*t+5383) ((2916*t+673)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n5, r6⟩ := e5.take r5
  have e6 : Link (3456*t+797) (5184*t+1195) ((1296*t+299)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e7 : Link (5184*t+1195) (7776*t+1793) (strip (243*t+56)) :=
    linkRaw 6 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e8 : Link (1296*t+299) (1944*t+449) (strip (243*t+56)) :=
    linkRaw 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e9 : Link (1944*t+449) (2916*t+673) ((1458*t+337)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Link (7776*t+1795) (11664*t+2693) ((2916*t+673)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e11 : Link (11664*t+2693) (17496*t+4039) (strip (2187*t+505)) :=
    linkRaw 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e12 : Pair (1458*t+337) (strip (2187*t+505)) (strip (2187*t+506)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e13 : Link (5832*t+1349) (8748*t+2023) (strip (2187*t+506)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e14 : Link (3888*t+899) (5832*t+1349) ((1458*t+337)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e15 : Link (1536*t+355) (2304*t+533) ((576*t+133)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e16 : Link (2304*t+533) (3456*t+799) ((108*t+25)) :=
    linkOdd 6 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e17 : Link (2592*t+599) (3888*t+899) ((1944*t+449)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e18 : Link (3456*t+799) (5184*t+1199) ((2592*t+599)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e19 : Link (5184*t+1199) (7776*t+1799) ((3888*t+899)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have v2 := e6.forceA n2 n3
  have v3 := (e7.loss v2).2
  have v4 := e8.forceA n3 v3
  have v5 := (e9.loss v4).2
  have v8 := e10.forceA n4 n5
  have v9 := (e11.loss v8).2
  have v10 := e12.forceB v5 v9
  have v11 := e13.winB v10
  have v12 := e14.lossAB v11 v5
  have v15 := e15.forceA n0 n1
  have v16 := (e16.loss v15).1
  have v17 := e17.winB v4
  have v18 := e18.forceA v16 v17
  have v19 := (e19.loss v18).2
  exact clash v19 v12

private theorem ban_10_1575 : Block 2048 1575 6 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048*t+1575 := ⟨n/2048, by omega⟩
  have e0 : Link (2048*t+1575) (3072*t+2363) ((1536*t+1181)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (3072*t+2363) (4608*t+3545) ((576*t+443)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (4608*t+3545) (6912*t+5317) ((3456*t+2659)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (6912*t+5317) (10368*t+7975) ((1296*t+997)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (10368*t+7975) (15552*t+11963) ((7776*t+5981)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (15552*t+11963) (23328*t+17945) ((2916*t+2243)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n5, r6⟩ := e5.take r5
  have e6 : Link (3456*t+2659) (5184*t+3989) ((1296*t+997)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e7 : Link (5184*t+3989) (7776*t+5983) (strip (243*t+187)) :=
    linkRaw 6 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e8 : Link (1296*t+997) (1944*t+1495) (strip (243*t+187)) :=
    linkRaw 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e9 : Link (1944*t+1495) (2916*t+2243) ((1458*t+1121)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Link (7776*t+5981) (11664*t+8971) ((2916*t+2243)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e11 : Link (11664*t+8971) (17496*t+13457) (strip (2187*t+1682)) :=
    linkRaw 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e12 : Pair (1458*t+1121) (strip (2187*t+1681)) (strip (2187*t+1682)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e13 : Link (5832*t+4483) (8748*t+6725) (strip (2187*t+1681)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e14 : Link (3888*t+2989) (5832*t+4483) ((1458*t+1121)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e15 : Link (1536*t+1181) (2304*t+1771) ((576*t+443)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e16 : Link (2304*t+1771) (3456*t+2657) ((108*t+83)) :=
    linkOdd 6 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e17 : Link (2592*t+1993) (3888*t+2989) ((1944*t+1495)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e18 : Link (3456*t+2657) (5184*t+3985) ((2592*t+1993)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e19 : Link (5184*t+3985) (7776*t+5977) ((3888*t+2989)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have v2 := e6.forceA n2 n3
  have v3 := (e7.loss v2).2
  have v4 := e8.forceA n3 v3
  have v5 := (e9.loss v4).2
  have v8 := e10.forceA n4 n5
  have v9 := (e11.loss v8).2
  have v10 := e12.forceA v5 v9
  have v11 := e13.winB v10
  have v12 := e14.lossAB v11 v5
  have v15 := e15.forceA n0 n1
  have v16 := (e16.loss v15).1
  have v17 := e17.winB v4
  have v18 := e18.forceA v16 v17
  have v19 := (e19.loss v18).2
  exact clash v19 v12

private theorem ban_10_985 : Block 2048 985 6 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048*t+985 := ⟨n/2048, by omega⟩
  have e0 : Link (2048*t+985) (3072*t+1477) ((1536*t+739)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (3072*t+1477) (4608*t+2215) ((576*t+277)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (4608*t+2215) (6912*t+3323) ((3456*t+1661)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (6912*t+3323) (10368*t+4985) ((1296*t+623)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (10368*t+4985) (15552*t+7477) ((7776*t+3739)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (15552*t+7477) (23328*t+11215) ((1458*t+701)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n5, r6⟩ := e5.take r5
  have e6 : Link (3456*t+1661) (5184*t+2491) ((1296*t+623)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e7 : Link (5184*t+2491) (7776*t+3737) ((972*t+467)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e8 : Link (1536*t+739) (2304*t+1109) ((576*t+277)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Link (2304*t+1109) (3456*t+1663) (strip (27*t+13)) :=
    linkRaw 8 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e10 : Link (576*t+277) (864*t+415) (strip (27*t+13)) :=
    linkRaw 6 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e11 : Link (864*t+415) (1296*t+623) ((648*t+311)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e12 : Link (648*t+311) (972*t+467) ((486*t+233)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e13 : Pair (486*t+233) (strip (729*t+349)) (strip (729*t+350)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e14 : Link (972*t+467) (1458*t+701) (strip (729*t+350)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v3 := e6.forceA n2 n3
  have v4 := (e7.loss v3).2
  have v7 := e8.forceA n0 n1
  have v8 := (e9.loss v7).2
  have v9 := e10.forceA n1 v8
  have v10 := (e11.loss v9).2
  have v11 := e12.forceB v10 v4
  have v12 := (e13.loss v11).2
  have v13 := e14.forceA v4 v12
  exact clash n5 v13

private theorem ban_10_1063 : Block 2048 1063 6 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048*t+1063 := ⟨n/2048, by omega⟩
  have e0 : Link (2048*t+1063) (3072*t+1595) ((1536*t+797)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (3072*t+1595) (4608*t+2393) ((576*t+299)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (4608*t+2393) (6912*t+3589) ((3456*t+1795)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (6912*t+3589) (10368*t+5383) ((1296*t+673)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (10368*t+5383) (15552*t+8075) ((7776*t+4037)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (15552*t+8075) (23328*t+12113) ((1458*t+757)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n5, r6⟩ := e5.take r5
  have e6 : Link (3456*t+1795) (5184*t+2693) ((1296*t+673)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e7 : Link (5184*t+2693) (7776*t+4039) ((972*t+505)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e8 : Link (1536*t+797) (2304*t+1195) ((576*t+299)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Link (2304*t+1195) (3456*t+1793) (strip (27*t+14)) :=
    linkRaw 8 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e10 : Link (576*t+299) (864*t+449) (strip (27*t+14)) :=
    linkRaw 6 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e11 : Link (864*t+449) (1296*t+673) ((648*t+337)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e12 : Link (648*t+337) (972*t+505) ((486*t+253)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e13 : Pair (486*t+253) (strip (729*t+379)) (strip (729*t+380)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e14 : Link (972*t+505) (1458*t+757) (strip (729*t+379)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v3 := e6.forceA n2 n3
  have v4 := (e7.loss v3).2
  have v7 := e8.forceA n0 n1
  have v8 := (e9.loss v7).2
  have v9 := e10.forceA n1 v8
  have v10 := (e11.loss v9).2
  have v11 := e12.forceB v10 v4
  have v12 := (e13.loss v11).1
  have v13 := e14.forceA v4 v12
  exact clash n5 v13

private theorem ban_11_2653 : Block 4096 2653 8 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 4096*t+2653 := ⟨n/4096, by omega⟩
  have e0 : Link (4096*t+2653) (6144*t+3979) ((1536*t+995)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (6144*t+3979) (9216*t+5969) ((576*t+373)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (9216*t+5969) (13824*t+8953) ((6912*t+4477)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (13824*t+8953) (20736*t+13429) ((10368*t+6715)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (20736*t+13429) (31104*t+20143) ((1944*t+1259)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (31104*t+20143) (46656*t+30215) ((23328*t+15107)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n5, r6⟩ := e5.take r5
  have e6 : Link (46656*t+30215) (69984*t+45323) ((34992*t+22661)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n6, r7⟩ := e6.take r6
  have e7 : Link (69984*t+45323) (104976*t+67985) (strip (6561*t+4249)) :=
    linkRaw 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  obtain ⟨n7, r8⟩ := e7.take r7
  have e8 : Link (1536*t+995) (2304*t+1493) ((576*t+373)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Link (2304*t+1493) (3456*t+2239) ((54*t+35)) :=
    linkOdd 7 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Link (576*t+373) (864*t+559) ((54*t+35)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e11 : Link (864*t+559) (1296*t+839) ((648*t+419)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e12 : Link (1296*t+839) (1944*t+1259) ((972*t+629)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e13 : Link (972*t+629) (1458*t+943) (strip (729*t+472)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e14 : Link (1944*t+1259) (2916*t+1889) (strip (729*t+472)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e15 : Link (2916*t+1889) (4374*t+2833) (strip (2187*t+1417)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e16 : Pair (4374*t+2833) (strip (6561*t+4249)) (strip (6561*t+4250)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e17 : Link (10368*t+6715) (15552*t+10073) ((1944*t+1259)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e18 : Link (15552*t+10073) (23328*t+15109) ((11664*t+7555)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e19 : Link (11664*t+7555) (17496*t+11333) ((4374*t+2833)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e20 : Link (17496*t+11333) (26244*t+16999) (strip (6561*t+4250)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v3 := e8.forceA n0 n1
  have v4 := (e9.loss v3).2
  have v5 := e10.forceA n1 v4
  have v6 := (e11.loss v5).1
  have v7 := e12.forceB v6 n4
  have v8 := (e13.loss v7).2
  have v9 := e14.forceA n4 v8
  have v10 := (e15.loss v9).1
  have v12 := e16.forceB v10 n7
  have v14 := e17.forceA n3 n4
  have v15 := (e18.loss v14).2
  have v16 := e19.forceA v15 v10
  have v17 := (e20.loss v16).2
  exact clash v17 v12

private theorem ban_11_1443 : Block 4096 1443 8 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 4096*t+1443 := ⟨n/4096, by omega⟩
  have e0 : Link (4096*t+1443) (6144*t+2165) ((1536*t+541)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (6144*t+2165) (9216*t+3247) ((576*t+203)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (9216*t+3247) (13824*t+4871) ((6912*t+2435)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (13824*t+4871) (20736*t+7307) ((10368*t+3653)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (20736*t+7307) (31104*t+10961) ((1944*t+685)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (31104*t+10961) (46656*t+16441) ((23328*t+8221)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n5, r6⟩ := e5.take r5
  have e6 : Link (46656*t+16441) (69984*t+24661) ((34992*t+12331)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n6, r7⟩ := e6.take r6
  have e7 : Link (69984*t+24661) (104976*t+36991) (strip (6561*t+2312)) :=
    linkRaw 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  obtain ⟨n7, r8⟩ := e7.take r7
  have e8 : Link (1536*t+541) (2304*t+811) ((576*t+203)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Link (2304*t+811) (3456*t+1217) ((54*t+19)) :=
    linkOdd 7 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Link (576*t+203) (864*t+305) ((54*t+19)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e11 : Link (864*t+305) (1296*t+457) ((648*t+229)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e12 : Link (1296*t+457) (1944*t+685) ((972*t+343)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e13 : Link (972*t+343) (1458*t+515) (strip (729*t+257)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e14 : Link (1944*t+685) (2916*t+1027) (strip (729*t+257)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e15 : Link (2916*t+1027) (4374*t+1541) (strip (2187*t+770)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e16 : Pair (4374*t+1541) (strip (6561*t+2311)) (strip (6561*t+2312)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e17 : Link (10368*t+3653) (15552*t+5479) ((1944*t+685)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e18 : Link (15552*t+5479) (23328*t+8219) ((11664*t+4109)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e19 : Link (11664*t+4109) (17496*t+6163) ((4374*t+1541)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e20 : Link (17496*t+6163) (26244*t+9245) (strip (6561*t+2311)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v3 := e8.forceA n0 n1
  have v4 := (e9.loss v3).2
  have v5 := e10.forceA n1 v4
  have v6 := (e11.loss v5).1
  have v7 := e12.forceB v6 n4
  have v8 := (e13.loss v7).2
  have v9 := e14.forceA n4 v8
  have v10 := (e15.loss v9).1
  have v12 := e16.forceA v10 n7
  have v14 := e17.forceA n3 n4
  have v15 := (e18.loss v14).2
  have v16 := e19.forceA v15 v10
  have v17 := (e20.loss v16).2
  exact clash v17 v12

private theorem ban_12_5625 : Block 8192 5625 5 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 8192*t+5625 := ⟨n/8192, by omega⟩
  have e0 : Link (8192*t+5625) (12288*t+8437) ((6144*t+4219)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (12288*t+8437) (18432*t+12655) ((1152*t+791)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (18432*t+12655) (27648*t+18983) ((13824*t+9491)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (27648*t+18983) (41472*t+28475) ((20736*t+14237)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (41472*t+28475) (62208*t+42713) ((7776*t+5339)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (6144*t+4219) (9216*t+6329) ((1152*t+791)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e6 : Link (9216*t+6329) (13824*t+9493) ((6912*t+4747)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e7 : Link (20736*t+14237) (31104*t+21355) ((7776*t+5339)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e8 : Link (31104*t+21355) (46656*t+32033) ((1458*t+1001)) :=
    linkOdd 6 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Link (13824*t+9491) (20736*t+14237) ((5184*t+3559)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Link (5184*t+3559) (7776*t+5339) ((3888*t+2669)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e11 : Link (3888*t+2669) (5832*t+4003) ((1458*t+1001)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e12 : Link (5832*t+4003) (8748*t+6005) (strip (2187*t+1501)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e13 : Pair (1458*t+1001) (strip (2187*t+1501)) (strip (2187*t+1502)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e14 : Link (11664*t+8011) (17496*t+12017) (strip (2187*t+1502)) :=
    linkRaw 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e15 : Link (2916*t+2003) (4374*t+3005) (strip (2187*t+1502)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e16 : Link (7776*t+5341) (11664*t+8011) ((2916*t+2003)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e17 : Link (10368*t+7121) (15552*t+10681) ((7776*t+5341)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e18 : Link (6912*t+4747) (10368*t+7121) ((648*t+445)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e19 : Link (1728*t+1187) (2592*t+1781) ((648*t+445)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e20 : Link (864*t+593) (1296*t+889) ((648*t+445)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e21 : Link (1152*t+791) (1728*t+1187) ((864*t+593)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have v2 := e5.forceA n0 n1
  have v3 := (e6.loss v2).2
  have v6 := e7.forceA n3 n4
  have v7 := (e8.loss v6).2
  have v9 := e9.forceB n2 n3
  have v10 := (e10.loss v9).2
  have v11 := e11.forceA v10 v7
  have v12 := (e12.loss v11).2
  have v13 := e13.forceB v7 v12
  have v14 := e14.winB v13
  have v15 := e15.winB v13
  have v16 := e16.lossAB v14 v15
  have v17 := e17.winB v16
  have v18 := e18.forceB v3 v17
  have v19 := e19.winB v18
  have v20 := e20.winB v18
  have v21 := e21.forceA n1 v20
  exact clash v19 v21

private theorem ban_12_2567 : Block 8192 2567 5 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 8192*t+2567 := ⟨n/8192, by omega⟩
  have e0 : Link (8192*t+2567) (12288*t+3851) ((6144*t+1925)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (12288*t+3851) (18432*t+5777) ((1152*t+361)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (18432*t+5777) (27648*t+8665) ((13824*t+4333)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (27648*t+8665) (41472*t+12997) ((20736*t+6499)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (41472*t+12997) (62208*t+19495) ((7776*t+2437)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (6144*t+1925) (9216*t+2887) ((1152*t+361)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e6 : Link (9216*t+2887) (13824*t+4331) ((6912*t+2165)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e7 : Link (20736*t+6499) (31104*t+9749) ((7776*t+2437)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e8 : Link (31104*t+9749) (46656*t+14623) ((1458*t+457)) :=
    linkOdd 6 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Link (13824*t+4333) (20736*t+6499) ((5184*t+1625)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Link (5184*t+1625) (7776*t+2437) ((3888*t+1219)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e11 : Link (3888*t+1219) (5832*t+1829) ((1458*t+457)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e12 : Link (5832*t+1829) (8748*t+2743) (strip (2187*t+686)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e13 : Pair (1458*t+457) (strip (2187*t+685)) (strip (2187*t+686)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e14 : Link (11664*t+3653) (17496*t+5479) (strip (2187*t+685)) :=
    linkRaw 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e15 : Link (2916*t+913) (4374*t+1369) (strip (2187*t+685)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e16 : Link (7776*t+2435) (11664*t+3653) ((2916*t+913)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e17 : Link (10368*t+3247) (15552*t+4871) ((7776*t+2435)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e18 : Link (6912*t+2165) (10368*t+3247) ((648*t+203)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e19 : Link (1728*t+541) (2592*t+811) ((648*t+203)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e20 : Link (864*t+271) (1296*t+407) ((648*t+203)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e21 : Link (1152*t+361) (1728*t+541) ((864*t+271)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have v2 := e5.forceA n0 n1
  have v3 := (e6.loss v2).2
  have v6 := e7.forceA n3 n4
  have v7 := (e8.loss v6).2
  have v9 := e9.forceB n2 n3
  have v10 := (e10.loss v9).2
  have v11 := e11.forceA v10 v7
  have v12 := (e12.loss v11).2
  have v13 := e13.forceA v7 v12
  have v14 := e14.winB v13
  have v15 := e15.winB v13
  have v16 := e16.lossAB v14 v15
  have v17 := e17.winB v16
  have v18 := e18.forceB v3 v17
  have v19 := e19.winB v18
  have v20 := e20.winB v18
  have v21 := e21.forceA n1 v20
  exact clash v19 v21

private theorem ban_13_1873 : Block 16384 1873 9 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384*t+1873 := ⟨n/16384, by omega⟩
  have e0 : Link (16384*t+1873) (24576*t+2809) ((12288*t+1405)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (24576*t+2809) (36864*t+4213) ((18432*t+2107)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (36864*t+4213) (55296*t+6319) ((3456*t+395)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (55296*t+6319) (82944*t+9479) ((41472*t+4739)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (82944*t+9479) (124416*t+14219) ((62208*t+7109)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (124416*t+14219) (186624*t+21329) ((11664*t+1333)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n5, r6⟩ := e5.take r5
  have e6 : Link (186624*t+21329) (279936*t+31993) ((139968*t+15997)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n6, r7⟩ := e6.take r6
  have e7 : Link (279936*t+31993) (419904*t+47989) ((209952*t+23995)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n7, r8⟩ := e7.take r7
  have e8 : Link (419904*t+47989) (629856*t+71983) ((39366*t+4499)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n8, r9⟩ := e8.take r8
  have e9 : Link (17496*t+1999) (26244*t+2999) ((13122*t+1499)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Link (26244*t+2999) (39366*t+4499) (strip (19683*t+2249)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e11 : Link (62208*t+7109) (93312*t+10663) ((11664*t+1333)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e12 : Link (93312*t+10663) (139968*t+15995) ((69984*t+7997)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e13 : Link (69984*t+7997) (104976*t+11995) ((26244*t+2999)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e14 : Link (104976*t+11995) (157464*t+17993) (strip (19683*t+2249)) :=
    linkRaw 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e15 : Link (5832*t+667) (8748*t+1001) (strip (2187*t+250)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e16 : Pair (1458*t+167) (strip (2187*t+250)) (strip (2187*t+251)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e17 : Link (3888*t+445) (5832*t+667) ((1458*t+167)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e18 : Link (10368*t+1187) (15552*t+1781) ((3888*t+445)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e19 : Link (12288*t+1405) (18432*t+2107) ((4608*t+527)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e20 : Link (4608*t+527) (6912*t+791) ((3456*t+395)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e21 : Link (7776*t+889) (11664*t+1333) ((5832*t+667)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e22 : Link (5184*t+593) (7776*t+889) ((3888*t+445)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e23 : Link (6912*t+791) (10368*t+1187) ((5184*t+593)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e24 : Link (11664*t+1333) (17496*t+1999) (strip (2187*t+250)) :=
    linkRaw 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  rcases e24.win n5 with branch | branch
  · have v1 := (e9.loss branch).1
    have v3 := e10.forceB v1 n8
    have v6 := e11.forceA n4 n5
    have v7 := (e12.loss v6).2
    have v8 := e13.forceA v7 v1
    have v9 := (e14.loss v8).2
    exact clash v9 v3
  · have v1 := e15.winB branch
    have v2 := e16.winA branch
    have v3 := e17.lossAB v1 v2
    have v4 := e18.winB v3
    have v7 := e19.forceB n0 n1
    have v8 := (e20.loss v7).1
    have v10 := e21.lossAB n5 v1
    have v11 := e22.winA v10
    have v12 := e23.forceA v8 v11
    exact clash v4 v12

private theorem ban_13_14511 : Block 16384 14511 9 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384*t+14511 := ⟨n/16384, by omega⟩
  have e0 : Link (16384*t+14511) (24576*t+21767) ((12288*t+10883)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (24576*t+21767) (36864*t+32651) ((18432*t+16325)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (36864*t+32651) (55296*t+48977) ((3456*t+3061)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (55296*t+48977) (82944*t+73465) ((41472*t+36733)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (82944*t+73465) (124416*t+110197) ((62208*t+55099)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n4, r5⟩ := e4.take r4
  have e5 : Link (124416*t+110197) (186624*t+165295) ((11664*t+10331)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n5, r6⟩ := e5.take r5
  have e6 : Link (186624*t+165295) (279936*t+247943) ((139968*t+123971)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n6, r7⟩ := e6.take r6
  have e7 : Link (279936*t+247943) (419904*t+371915) ((209952*t+185957)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n7, r8⟩ := e7.take r7
  have e8 : Link (419904*t+371915) (629856*t+557873) ((39366*t+34867)) :=
    linkOdd 5 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n8, r9⟩ := e8.take r8
  have e9 : Link (17496*t+15497) (26244*t+23245) ((13122*t+11623)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e10 : Link (26244*t+23245) (39366*t+34867) (strip (19683*t+17434)) :=
    linkRaw 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e11 : Link (62208*t+55099) (93312*t+82649) ((11664*t+10331)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e12 : Link (93312*t+82649) (139968*t+123973) ((69984*t+61987)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e13 : Link (69984*t+61987) (104976*t+92981) ((26244*t+23245)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e14 : Link (104976*t+92981) (157464*t+139471) (strip (19683*t+17434)) :=
    linkRaw 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e15 : Link (5832*t+5165) (8748*t+7747) (strip (2187*t+1937)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e16 : Pair (1458*t+1291) (strip (2187*t+1936)) (strip (2187*t+1937)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e17 : Link (3888*t+3443) (5832*t+5165) ((1458*t+1291)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e18 : Link (10368*t+9181) (15552*t+13771) ((3888*t+3443)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e19 : Link (12288*t+10883) (18432*t+16325) ((4608*t+4081)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e20 : Link (4608*t+4081) (6912*t+6121) ((3456*t+3061)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e21 : Link (7776*t+6887) (11664*t+10331) ((5832*t+5165)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e22 : Link (5184*t+4591) (7776*t+6887) ((3888*t+3443)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e23 : Link (6912*t+6121) (10368*t+9181) ((5184*t+4591)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e24 : Link (11664*t+10331) (17496*t+15497) (strip (2187*t+1937)) :=
    linkRaw 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  rcases e24.win n5 with branch | branch
  · have v1 := (e9.loss branch).1
    have v3 := e10.forceB v1 n8
    have v6 := e11.forceA n4 n5
    have v7 := (e12.loss v6).2
    have v8 := e13.forceA v7 v1
    have v9 := (e14.loss v8).2
    exact clash v9 v3
  · have v1 := e15.winB branch
    have v2 := e16.winB branch
    have v3 := e17.lossAB v1 v2
    have v4 := e18.winB v3
    have v7 := e19.forceB n0 n1
    have v8 := (e20.loss v7).1
    have v10 := e21.lossAB n5 v1
    have v11 := e22.winA v10
    have v12 := e23.forceA v8 v11
    exact clash v4 v12

private theorem ban_13_6541 : Block 16384 6541 4 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384*t+6541 := ⟨n/16384, by omega⟩
  have e0 : Link (16384*t+6541) (24576*t+9811) ((6144*t+2453)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (24576*t+9811) (36864*t+14717) ((9216*t+3679)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (36864*t+14717) (55296*t+22075) ((13824*t+5519)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (55296*t+22075) (82944*t+33113) ((10368*t+4139)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (13824*t+5519) (20736*t+8279) ((10368*t+4139)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Link (20736*t+8279) (31104*t+12419) ((15552*t+6209)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e6 : Link (10368*t+4139) (15552*t+6209) (strip (243*t+97)) :=
    linkRaw 7 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e7 : Link (6144*t+2453) (9216*t+3679) ((288*t+115)) :=
    linkOdd 6 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e8 : Link (288*t+115) (432*t+173) ((108*t+43)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Pair (162*t+65) (strip (243*t+97)) (strip (243*t+98)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e10 : Link (432*t+173) (648*t+259) ((162*t+65)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e11 : Link (648*t+259) (972*t+389) (strip (243*t+97)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v2 := e4.forceA n2 n3
  have v3 := (e5.loss v2).2
  have v4 := e6.forceB n3 v3
  have v7 := e7.forceB n0 n1
  have v8 := (e8.loss v7).1
  have v9 := e9.winA v4
  have v10 := e10.forceA v8 v9
  have v11 := (e11.loss v10).2
  exact clash v11 v4

private theorem ban_13_9843 : Block 16384 9843 4 := by
  intro n hn he h
  unfold Live at hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384*t+9843 := ⟨n/16384, by omega⟩
  have e0 : Link (16384*t+9843) (24576*t+14765) ((6144*t+3691)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n0, r1⟩ := e0.take h
  have e1 : Link (24576*t+14765) (36864*t+22147) ((9216*t+5537)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n1, r2⟩ := e1.take r1
  have e2 : Link (36864*t+22147) (55296*t+33221) ((13824*t+8305)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n2, r3⟩ := e2.take r2
  have e3 : Link (55296*t+33221) (82944*t+49831) ((10368*t+6229)) :=
    linkOdd 4 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  obtain ⟨n3, r4⟩ := e3.take r3
  have e4 : Link (13824*t+8305) (20736*t+12457) ((10368*t+6229)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e5 : Link (20736*t+12457) (31104*t+18685) ((15552*t+9343)) :=
    linkOdd 2 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e6 : Link (10368*t+6229) (15552*t+9343) (strip (243*t+146)) :=
    linkRaw 7 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have e7 : Link (6144*t+3691) (9216*t+5537) ((288*t+173)) :=
    linkOdd 6 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e8 : Link (288*t+173) (432*t+259) ((108*t+65)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e9 : Pair (162*t+97) (strip (243*t+145)) (strip (243*t+146)) :=
    pairRaw (by unfold Live; omega) (by omega) (by omega)
  have e10 : Link (432*t+259) (648*t+389) ((162*t+97)) :=
    linkOdd 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega) (by omega)
  have e11 : Link (648*t+389) (972*t+583) (strip (243*t+146)) :=
    linkRaw 3 (by unfold Live; omega) (by unfold E; split <;> omega)
      (by split <;> omega)
  have v2 := e4.forceA n2 n3
  have v3 := (e5.loss v2).2
  have v4 := e6.forceB n3 v3
  have v7 := e7.forceB n0 n1
  have v8 := (e8.loss v7).1
  have v9 := e9.winB v4
  have v10 := e10.forceA v8 v9
  have v11 := (e11.loss v10).2
  exact clash v11 v4

private theorem ban_5_37 : Block 64 37 4 := by
  exact Block.shift ban_4_23 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_25 : Block 128 25 5 := by
  exact Block.shift ban_5_37 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_17 : Block 256 17 6 := by
  exact Block.shift ban_6_25 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_5_27 : Block 64 27 4 := by
  exact Block.shift ban_4_9 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_103 : Block 128 103 5 := by
  exact Block.shift ban_5_27 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_69 : Block 256 69 6 := by
  exact Block.shift ban_6_103 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_217 : Block 512 217 7 := by
  exact Block.shift ban_7_69 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_187 : Block 256 187 6 := by
  exact Block.shift ban_6_25 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_295 : Block 512 295 7 := by
  exact Block.shift ban_7_187 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_197 : Block 1024 197 8 := by
  exact Block.shift ban_8_295 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1497 : Block 2048 1497 9 := by
  exact Block.shift ban_9_197 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_473 : Block 1024 473 9 := by
  exact Block.split ban_10_473 ban_10_1497 (by decide) (by decide) (by decide)

private theorem ban_5_21 : Block 64 21 4 := by
  exact Block.shift ban_4_31 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_57 : Block 128 57 5 := by
  exact Block.shift ban_5_21 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_123 : Block 256 123 6 := by
  exact Block.shift ban_6_57 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_423 : Block 512 423 7 := by
  exact Block.shift ban_7_123 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_965 : Block 1024 965 8 := by
  exact Block.shift ban_8_423 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_2009 : Block 2048 2009 9 := by
  exact Block.shift ban_9_965 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_985 : Block 1024 985 9 := by
  exact Block.split ban_10_985 ban_10_2009 (by decide) (by decide) (by decide)

private theorem ban_8_473 : Block 512 473 9 := by
  exact Block.split ban_9_473 ban_9_985 (by decide) (by decide) (by decide)

private theorem ban_7_217 : Block 256 217 9 := by
  exact Block.split ban_8_217 ban_8_473 (by decide) (by decide) (by decide)

private theorem ban_8_145 : Block 512 145 10 := by
  exact Block.shift ban_7_217 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_5_43 : Block 64 43 4 := by
  exact Block.shift ban_4_1 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_71 : Block 128 71 5 := by
  exact Block.shift ban_5_43 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_133 : Block 256 133 6 := by
  exact Block.shift ban_6_71 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_89 : Block 512 89 7 := by
  exact Block.shift ban_7_133 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_401 : Block 1024 401 8 := by
  exact Block.shift ban_8_89 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_401 : Block 512 401 8 := by
  exact Block.split ban_9_401 ban_9_913 (by decide) (by decide) (by decide)

private theorem ban_7_145 : Block 256 145 10 := by
  exact Block.split ban_8_145 ban_8_401 (by decide) (by decide) (by decide)

private theorem ban_6_17 : Block 128 17 10 := by
  exact Block.split ban_7_17 ban_7_145 (by decide) (by decide) (by decide)

private theorem ban_5_15 : Block 64 15 4 := by
  exact Block.shift ban_4_23 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_53 : Block 128 53 5 := by
  exact Block.shift ban_5_15 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_121 : Block 256 121 6 := by
  exact Block.shift ban_6_53 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_81 : Block 512 81 7 := by
  exact Block.shift ban_7_121 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_623 : Block 1024 623 8 := by
  exact Block.shift ban_8_423 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_111 : Block 512 111 8 := by
  exact Block.split ban_9_111 ban_9_623 (by decide) (by decide) (by decide)

private theorem ban_9_757 : Block 1024 757 9 := by
  exact Block.shift ban_8_111 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_505 : Block 2048 505 10 := by
  exact Block.shift ban_9_757 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_59 : Block 1024 59 8 := by
  exact Block.shift ban_8_89 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_39 : Block 2048 39 9 := by
  exact Block.shift ban_9_59 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_39 : Block 1024 39 9 := by
  exact Block.split ban_10_39 ban_10_1063 (by decide) (by decide) (by decide)

private theorem ban_10_1391 : Block 2048 1391 10 := by
  exact Block.shift ban_9_39 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_2293 : Block 4096 2293 11 := by
  exact Block.shift ban_10_1391 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_1529 : Block 8192 1529 12 := by
  exact Block.shift ban_11_2293 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_1529 : Block 4096 1529 12 := by
  exact Block.split ban_12_1529 ban_12_5625 (by decide) (by decide) (by decide)

private theorem ban_9_879 : Block 1024 879 8 := by
  exact Block.shift ban_8_295 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1269 : Block 2048 1269 9 := by
  exact Block.shift ban_9_879 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_3577 : Block 4096 3577 10 := by
  exact Block.shift ban_10_1269 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1529 : Block 2048 1529 12 := by
  exact Block.split ban_11_1529 ban_11_3577 (by decide) (by decide) (by decide)

private theorem ban_9_505 : Block 1024 505 12 := by
  exact Block.split ban_10_505 ban_10_1529 (by decide) (by decide) (by decide)

private theorem ban_7_239 : Block 256 239 6 := by
  exact Block.shift ban_6_103 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_501 : Block 512 501 7 := by
  exact Block.shift ban_7_239 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_1017 : Block 1024 1017 8 := by
  exact Block.shift ban_8_501 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_505 : Block 512 505 12 := by
  exact Block.split ban_9_505 ban_9_1017 (by decide) (by decide) (by decide)

private theorem ban_9_337 : Block 1024 337 13 := by
  exact Block.shift ban_8_505 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_47 : Block 256 47 6 := by
  exact Block.shift ban_6_71 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_373 : Block 512 373 7 := by
  exact Block.shift ban_7_47 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_249 : Block 1024 249 8 := by
  exact Block.shift ban_8_373 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_849 : Block 2048 849 9 := by
  exact Block.shift ban_9_249 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_209 : Block 256 209 6 := by
  exact Block.shift ban_6_57 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_139 : Block 512 139 7 := by
  exact Block.shift ban_7_209 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_775 : Block 1024 775 8 := by
  exact Block.shift ban_8_139 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1199 : Block 2048 1199 9 := by
  exact Block.shift ban_9_775 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_2165 : Block 4096 2165 10 := by
  exact Block.shift ban_10_1199 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_6905 : Block 8192 6905 11 := by
  exact Block.shift ban_11_2165 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_13_10065 : Block 16384 10065 12 := by
  exact Block.shift ban_12_6905 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_1873 : Block 8192 1873 12 := by
  exact Block.split ban_13_1873 ban_13_10065 (by decide) (by decide) (by decide)

private theorem ban_8_11 : Block 512 11 7 := by
  exact Block.shift ban_7_17 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_7 : Block 1024 7 8 := by
  exact Block.shift ban_8_11 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_145 : Block 1024 145 8 := by
  exact Block.shift ban_8_217 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_779 : Block 2048 779 9 := by
  exact Block.shift ban_9_145 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_519 : Block 4096 519 10 := by
  exact Block.shift ban_10_779 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_657 : Block 2048 657 10 := by
  exact Block.shift ban_9_985 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_1803 : Block 4096 1803 11 := by
  exact Block.shift ban_10_657 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_6663 : Block 8192 6663 12 := by
  exact Block.shift ban_11_1803 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_2567 : Block 4096 2567 12 := by
  exact Block.split ban_12_2567 ban_12_6663 (by decide) (by decide) (by decide)

private theorem ban_10_519 : Block 2048 519 12 := by
  exact Block.split ban_11_519 ban_11_2567 (by decide) (by decide) (by decide)

private theorem ban_9_267 : Block 1024 267 9 := by
  exact Block.shift ban_8_401 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1543 : Block 2048 1543 10 := by
  exact Block.shift ban_9_267 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_519 : Block 1024 519 12 := by
  exact Block.split ban_10_519 ban_10_1543 (by decide) (by decide) (by decide)

private theorem ban_8_7 : Block 512 7 12 := by
  exact Block.split ban_9_7 ban_9_519 (by decide) (by decide) (by decide)

private theorem ban_9_687 : Block 1024 687 13 := by
  exact Block.shift ban_8_7 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1141 : Block 2048 1141 14 := by
  exact Block.shift ban_9_687 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_761 : Block 4096 761 15 := by
  exact Block.shift ban_10_1141 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_5969 : Block 8192 5969 16 := by
  exact Block.shift ban_11_761 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_1873 : Block 4096 1873 16 := by
  exact Block.split ban_12_1873 ban_12_5969 (by decide) (by decide) (by decide)

private theorem ban_5_49 : Block 64 49 4 := by
  exact Block.shift ban_4_9 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_75 : Block 128 75 5 := by
  exact Block.shift ban_5_49 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_135 : Block 256 135 6 := by
  exact Block.shift ban_6_75 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_431 : Block 512 431 7 := by
  exact Block.shift ban_7_135 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_629 : Block 1024 629 8 := by
  exact Block.shift ban_8_431 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1785 : Block 2048 1785 9 := by
  exact Block.shift ban_9_629 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_3921 : Block 4096 3921 10 := by
  exact Block.shift ban_10_1785 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1873 : Block 2048 1873 16 := by
  exact Block.split ban_11_1873 ban_11_3921 (by decide) (by decide) (by decide)

private theorem ban_9_849 : Block 1024 849 16 := by
  exact Block.split ban_10_849 ban_10_1873 (by decide) (by decide) (by decide)

private theorem ban_8_337 : Block 512 337 16 := by
  exact Block.split ban_9_337 ban_9_849 (by decide) (by decide) (by decide)

private theorem ban_7_81 : Block 256 81 16 := by
  exact Block.split ban_8_81 ban_8_337 (by decide) (by decide) (by decide)

private theorem ban_6_81 : Block 128 81 16 := by
  exact Block.split ban_7_81 ban_7_209 (by decide) (by decide) (by decide)

private theorem ban_5_17 : Block 64 17 16 := by
  exact Block.split ban_6_17 ban_6_81 (by decide) (by decide) (by decide)

private theorem ban_4_17 : Block 32 17 16 := by
  exact Block.split ban_5_17 ban_5_49 (by decide) (by decide) (by decide)

private theorem ban_3_1 : Block 16 1 16 := by
  exact Block.split ban_4_1 ban_4_17 (by decide) (by decide) (by decide)

private theorem ban_9_5 : Block 1024 5 13 := by
  exact Block.shift ban_8_7 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1369 : Block 2048 1369 14 := by
  exact Block.shift ban_9_5 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_345 : Block 1024 345 14 := by
  exact Block.split ban_10_345 ban_10_1369 (by decide) (by decide) (by decide)

private theorem ban_8_261 : Block 512 261 7 := by
  exact Block.shift ban_7_135 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_857 : Block 1024 857 8 := by
  exact Block.shift ban_8_261 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_345 : Block 512 345 14 := by
  exact Block.split ban_9_345 ban_9_857 (by decide) (by decide) (by decide)

private theorem ban_7_89 : Block 256 89 14 := by
  exact Block.split ban_8_89 ban_8_345 (by decide) (by decide) (by decide)

private theorem ban_6_89 : Block 128 89 14 := by
  exact Block.split ban_7_89 ban_7_217 (by decide) (by decide) (by decide)

private theorem ban_5_25 : Block 64 25 14 := by
  exact Block.split ban_6_25 ban_6_89 (by decide) (by decide) (by decide)

private theorem ban_9_395 : Block 1024 395 8 := by
  exact Block.shift ban_8_81 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_263 : Block 2048 263 9 := by
  exact Block.shift ban_9_395 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_175 : Block 4096 175 10 := by
  exact Block.shift ban_10_263 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_907 : Block 2048 907 14 := by
  exact Block.shift ban_9_337 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_3335 : Block 4096 3335 15 := by
  exact Block.shift ban_10_907 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_2223 : Block 8192 2223 16 := by
  exact Block.shift ban_11_3335 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_1931 : Block 4096 1931 10 := by
  exact Block.shift ban_10_849 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_1287 : Block 8192 1287 11 := by
  exact Block.shift ban_11_1931 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_13_6319 : Block 16384 6319 12 := by
  exact Block.shift ban_12_1287 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_6319 : Block 8192 6319 12 := by
  exact Block.split ban_13_6319 ban_13_14511 (by decide) (by decide) (by decide)

private theorem ban_11_2223 : Block 4096 2223 16 := by
  exact Block.split ban_12_2223 ban_12_6319 (by decide) (by decide) (by decide)

private theorem ban_10_175 : Block 2048 175 16 := by
  exact Block.split ban_11_175 ban_11_2223 (by decide) (by decide) (by decide)

private theorem ban_9_175 : Block 1024 175 16 := by
  exact Block.split ban_10_175 ban_10_1199 (by decide) (by decide) (by decide)

private theorem ban_8_175 : Block 512 175 16 := by
  exact Block.split ban_9_175 ban_9_687 (by decide) (by decide) (by decide)

private theorem ban_7_175 : Block 256 175 16 := by
  exact Block.split ban_8_175 ban_8_431 (by decide) (by decide) (by decide)

private theorem ban_6_47 : Block 128 47 16 := by
  exact Block.split ban_7_47 ban_7_175 (by decide) (by decide) (by decide)

private theorem ban_7_117 : Block 256 117 17 := by
  exact Block.shift ban_6_47 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_249 : Block 512 249 18 := by
  exact Block.shift ban_7_117 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_249 : Block 256 249 18 := by
  exact Block.split ban_8_249 ban_8_505 (by decide) (by decide) (by decide)

private theorem ban_6_121 : Block 128 121 18 := by
  exact Block.split ban_7_121 ban_7_249 (by decide) (by decide) (by decide)

private theorem ban_5_57 : Block 64 57 18 := by
  exact Block.split ban_6_57 ban_6_121 (by decide) (by decide) (by decide)

private theorem ban_4_25 : Block 32 25 18 := by
  exact Block.split ban_5_25 ban_5_57 (by decide) (by decide) (by decide)

private theorem ban_3_9 : Block 16 9 18 := by
  exact Block.split ban_4_9 ban_4_25 (by decide) (by decide) (by decide)

private theorem ban_2_1 : Block 8 1 18 := by
  exact Block.split ban_3_1 ban_3_9 (by decide) (by decide) (by decide)

private theorem ban_7_139 : Block 256 139 17 := by
  exact Block.shift ban_6_81 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_263 : Block 512 263 18 := by
  exact Block.shift ban_7_139 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_7 : Block 256 7 18 := by
  exact Block.split ban_8_7 ban_8_263 (by decide) (by decide) (by decide)

private theorem ban_6_7 : Block 128 7 18 := by
  exact Block.split ban_7_7 ban_7_135 (by decide) (by decide) (by decide)

private theorem ban_5_7 : Block 64 7 18 := by
  exact Block.split ban_6_7 ban_6_71 (by decide) (by decide) (by decide)

private theorem ban_9_827 : Block 1024 827 8 := by
  exact Block.shift ban_8_217 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_551 : Block 2048 551 9 := by
  exact Block.shift ban_9_827 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_551 : Block 1024 551 9 := by
  exact Block.split ban_10_551 ban_10_1575 (by decide) (by decide) (by decide)

private theorem ban_8_39 : Block 512 39 9 := by
  exact Block.split ban_9_39 ban_9_551 (by decide) (by decide) (by decide)

private theorem ban_7_39 : Block 256 39 9 := by
  exact Block.split ban_8_39 ban_8_295 (by decide) (by decide) (by decide)

private theorem ban_8_251 : Block 512 251 7 := by
  exact Block.shift ban_7_121 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_167 : Block 1024 167 8 := by
  exact Block.shift ban_8_251 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_1019 : Block 1024 1019 13 := by
  exact Block.shift ban_8_505 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_679 : Block 2048 679 14 := by
  exact Block.shift ban_9_1019 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_679 : Block 1024 679 14 := by
  exact Block.split ban_10_679 ban_10_1703 (by decide) (by decide) (by decide)

private theorem ban_8_167 : Block 512 167 14 := by
  exact Block.split ban_9_167 ban_9_679 (by decide) (by decide) (by decide)

private theorem ban_7_167 : Block 256 167 14 := by
  exact Block.split ban_8_167 ban_8_423 (by decide) (by decide) (by decide)

private theorem ban_6_39 : Block 128 39 14 := by
  exact Block.split ban_7_39 ban_7_167 (by decide) (by decide) (by decide)

private theorem ban_5_39 : Block 64 39 14 := by
  exact Block.split ban_6_39 ban_6_103 (by decide) (by decide) (by decide)

private theorem ban_4_7 : Block 32 7 18 := by
  exact Block.split ban_5_7 ban_5_39 (by decide) (by decide) (by decide)

private theorem ban_3_7 : Block 16 7 18 := by
  exact Block.split ban_4_7 ban_4_23 (by decide) (by decide) (by decide)

private theorem ban_8_367 : Block 512 367 10 := by
  exact Block.shift ban_7_39 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_111 : Block 256 111 10 := by
  exact Block.split ban_8_111 ban_8_367 (by decide) (by decide) (by decide)

private theorem ban_6_111 : Block 128 111 10 := by
  exact Block.split ban_7_111 ban_7_239 (by decide) (by decide) (by decide)

private theorem ban_5_47 : Block 64 47 16 := by
  exact Block.split ban_6_47 ban_6_111 (by decide) (by decide) (by decide)

private theorem ban_4_15 : Block 32 15 16 := by
  exact Block.split ban_5_15 ban_5_47 (by decide) (by decide) (by decide)

private theorem ban_3_15 : Block 16 15 16 := by
  exact Block.split ban_4_15 ban_4_31 (by decide) (by decide) (by decide)

private theorem ban_2_7 : Block 8 7 18 := by
  exact Block.split ban_3_7 ban_3_15 (by decide) (by decide) (by decide)

private theorem ban_3_5 : Block 16 5 19 := by
  exact Block.shift ban_2_7 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_29 : Block 128 29 5 := by
  exact Block.shift ban_5_43 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_93 : Block 1024 93 8 := by
  exact Block.shift ban_8_139 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_605 : Block 4096 605 15 := by
  exact Block.shift ban_10_907 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_605 : Block 2048 605 15 := by
  exact Block.split ban_11_605 ban_11_2653 (by decide) (by decide) (by decide)

private theorem ban_10_1629 : Block 2048 1629 9 := by
  exact Block.shift ban_9_395 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_605 : Block 1024 605 15 := by
  exact Block.split ban_10_605 ban_10_1629 (by decide) (by decide) (by decide)

private theorem ban_8_93 : Block 512 93 15 := by
  exact Block.split ban_9_93 ban_9_605 (by decide) (by decide) (by decide)

private theorem ban_7_11 : Block 256 11 11 := by
  exact Block.shift ban_6_17 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_349 : Block 512 349 12 := by
  exact Block.shift ban_7_11 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_93 : Block 256 93 15 := by
  exact Block.split ban_8_93 ban_8_349 (by decide) (by decide) (by decide)

private theorem ban_7_221 : Block 256 221 6 := by
  exact Block.shift ban_6_75 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_93 : Block 128 93 15 := by
  exact Block.split ban_7_93 ban_7_221 (by decide) (by decide) (by decide)

private theorem ban_5_29 : Block 64 29 15 := by
  exact Block.split ban_6_29 ban_6_93 (by decide) (by decide) (by decide)

private theorem ban_6_19 : Block 128 19 16 := by
  exact Block.shift ban_5_29 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_13 : Block 256 13 17 := by
  exact Block.shift ban_6_19 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_61 : Block 128 61 5 := by
  exact Block.shift ban_5_27 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_211 : Block 256 211 6 := by
  exact Block.shift ban_6_61 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_141 : Block 512 141 7 := by
  exact Block.shift ban_7_211 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_315 : Block 512 315 10 := by
  exact Block.shift ban_7_217 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_893 : Block 1024 893 11 := by
  exact Block.shift ban_8_315 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_595 : Block 2048 595 12 := by
  exact Block.shift ban_9_893 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_397 : Block 4096 397 13 := by
  exact Block.shift ban_10_595 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1405 : Block 2048 1405 9 := by
  exact Block.shift ban_9_59 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_3667 : Block 4096 3667 10 := by
  exact Block.shift ban_10_1405 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_2445 : Block 8192 2445 11 := by
  exact Block.shift ban_11_3667 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_571 : Block 2048 571 9 := by
  exact Block.shift ban_9_857 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_381 : Block 4096 381 10 := by
  exact Block.shift ban_10_571 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_5715 : Block 8192 5715 11 := by
  exact Block.shift ban_11_381 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_13_14733 : Block 16384 14733 12 := by
  exact Block.shift ban_12_5715 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_6541 : Block 8192 6541 12 := by
  exact Block.split ban_13_6541 ban_13_14733 (by decide) (by decide) (by decide)

private theorem ban_11_2445 : Block 4096 2445 12 := by
  exact Block.split ban_12_2445 ban_12_6541 (by decide) (by decide) (by decide)

private theorem ban_10_397 : Block 2048 397 13 := by
  exact Block.split ban_11_397 ban_11_2445 (by decide) (by decide) (by decide)

private theorem ban_8_125 : Block 512 125 7 := by
  exact Block.shift ban_7_187 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_83 : Block 1024 83 8 := by
  exact Block.shift ban_8_125 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1421 : Block 2048 1421 9 := by
  exact Block.shift ban_9_83 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_397 : Block 1024 397 13 := by
  exact Block.split ban_10_397 ban_10_1421 (by decide) (by decide) (by decide)

private theorem ban_6_123 : Block 128 123 19 := by
  exact Block.shift ban_5_57 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_253 : Block 256 253 20 := by
  exact Block.shift ban_6_123 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_339 : Block 512 339 21 := by
  exact Block.shift ban_7_253 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_909 : Block 1024 909 22 := by
  exact Block.shift ban_8_339 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_397 : Block 512 397 22 := by
  exact Block.split ban_9_397 ban_9_909 (by decide) (by decide) (by decide)

private theorem ban_7_141 : Block 256 141 22 := by
  exact Block.split ban_8_141 ban_8_397 (by decide) (by decide) (by decide)

private theorem ban_6_13 : Block 128 13 22 := by
  exact Block.split ban_7_13 ban_7_141 (by decide) (by decide) (by decide)

private theorem ban_5_13 : Block 64 13 22 := by
  exact Block.split ban_6_13 ban_6_77 (by decide) (by decide) (by decide)

private theorem ban_4_5 : Block 32 5 19 := by
  exact Block.shift ban_3_7 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_5_3 : Block 64 3 20 := by
  exact Block.shift ban_4_5 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_35 : Block 256 35 6 := by
  exact Block.shift ban_6_53 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_245 : Block 256 245 11 := by
  exact Block.shift ban_6_111 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_163 : Block 512 163 12 := by
  exact Block.shift ban_7_245 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_419 : Block 2048 419 9 := by
  exact Block.shift ban_9_629 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_3491 : Block 4096 3491 15 := by
  exact Block.shift ban_10_1141 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1443 : Block 2048 1443 15 := by
  exact Block.split ban_11_1443 ban_11_3491 (by decide) (by decide) (by decide)

private theorem ban_9_419 : Block 1024 419 15 := by
  exact Block.split ban_10_419 ban_10_1443 (by decide) (by decide) (by decide)

private theorem ban_9_931 : Block 1024 931 8 := by
  exact Block.shift ban_8_373 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_419 : Block 512 419 15 := by
  exact Block.split ban_9_419 ban_9_931 (by decide) (by decide) (by decide)

private theorem ban_7_163 : Block 256 163 15 := by
  exact Block.split ban_8_163 ban_8_419 (by decide) (by decide) (by decide)

private theorem ban_6_35 : Block 128 35 15 := by
  exact Block.split ban_7_35 ban_7_163 (by decide) (by decide) (by decide)

private theorem ban_6_99 : Block 128 99 5 := by
  exact Block.shift ban_5_21 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_5_35 : Block 64 35 15 := by
  exact Block.split ban_6_35 ban_6_99 (by decide) (by decide) (by decide)

private theorem ban_4_3 : Block 32 3 20 := by
  exact Block.split ban_5_3 ban_5_35 (by decide) (by decide) (by decide)

private theorem ban_5_45 : Block 64 45 21 := by
  exact Block.shift ban_4_3 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_4_13 : Block 32 13 22 := by
  exact Block.split ban_5_13 ban_5_45 (by decide) (by decide) (by decide)

private theorem ban_4_27 : Block 32 27 19 := by
  exact Block.shift ban_3_9 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_5_61 : Block 64 61 20 := by
  exact Block.shift ban_4_27 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_4_29 : Block 32 29 20 := by
  exact Block.split ban_5_29 ban_5_61 (by decide) (by decide) (by decide)

private theorem ban_3_13 : Block 16 13 22 := by
  exact Block.split ban_4_13 ban_4_29 (by decide) (by decide) (by decide)

private theorem ban_2_5 : Block 8 5 22 := by
  exact Block.split ban_3_5 ban_3_13 (by decide) (by decide) (by decide)

private theorem ban_1_1 : Block 4 1 22 := by
  exact Block.split ban_2_1 ban_2_5 (by decide) (by decide) (by decide)

private theorem ban_5_19 : Block 64 19 21 := by
  exact Block.shift ban_4_29 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_5 : Block 128 5 19 := by
  exact Block.shift ban_5_7 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_3 : Block 256 3 20 := by
  exact Block.shift ban_6_5 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_173 : Block 512 173 21 := by
  exact Block.shift ban_7_3 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_115 : Block 1024 115 22 := by
  exact Block.shift ban_8_173 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_387 : Block 512 387 7 := by
  exact Block.shift ban_7_69 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_941 : Block 1024 941 8 := by
  exact Block.shift ban_8_387 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_627 : Block 2048 627 9 := by
  exact Block.shift ban_9_941 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1477 : Block 2048 1477 9 := by
  exact Block.shift ban_9_167 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_3715 : Block 4096 3715 10 := by
  exact Block.shift ban_10_1477 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_2477 : Block 8192 2477 11 := by
  exact Block.shift ban_11_3715 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_13_1651 : Block 16384 1651 12 := by
  exact Block.shift ban_12_2477 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_1651 : Block 8192 1651 12 := by
  exact Block.split ban_13_1651 ban_13_9843 (by decide) (by decide) (by decide)

private theorem ban_10_643 : Block 2048 643 9 := by
  exact Block.shift ban_9_965 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_429 : Block 4096 429 10 := by
  exact Block.shift ban_10_643 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_12_5747 : Block 8192 5747 11 := by
  exact Block.shift ban_11_429 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_1651 : Block 4096 1651 12 := by
  exact Block.split ban_12_1651 ban_12_5747 (by decide) (by decide) (by decide)

private theorem ban_8_197 : Block 512 197 10 := by
  exact Block.shift ban_7_39 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_9_131 : Block 1024 131 11 := by
  exact Block.shift ban_8_197 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1453 : Block 2048 1453 12 := by
  exact Block.shift ban_9_131 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_11_3699 : Block 4096 3699 13 := by
  exact Block.shift ban_10_1453 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_10_1651 : Block 2048 1651 13 := by
  exact Block.split ban_11_1651 ban_11_3699 (by decide) (by decide) (by decide)

private theorem ban_9_627 : Block 1024 627 13 := by
  exact Block.split ban_10_627 ban_10_1651 (by decide) (by decide) (by decide)

private theorem ban_8_115 : Block 512 115 22 := by
  exact Block.split ban_9_115 ban_9_627 (by decide) (by decide) (by decide)

private theorem ban_6_67 : Block 128 67 5 := by
  exact Block.shift ban_5_37 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_45 : Block 256 45 6 := by
  exact Block.shift ban_6_67 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_8_371 : Block 512 371 7 := by
  exact Block.shift ban_7_45 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_115 : Block 256 115 22 := by
  exact Block.split ban_8_115 ban_8_371 (by decide) (by decide) (by decide)

private theorem ban_6_109 : Block 128 109 16 := by
  exact Block.shift ban_5_35 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_7_243 : Block 256 243 17 := by
  exact Block.shift ban_6_109 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_6_115 : Block 128 115 22 := by
  exact Block.split ban_7_115 ban_7_243 (by decide) (by decide) (by decide)

private theorem ban_5_51 : Block 64 51 22 := by
  exact Block.split ban_6_51 ban_6_115 (by decide) (by decide) (by decide)

private theorem ban_4_19 : Block 32 19 22 := by
  exact Block.split ban_5_19 ban_5_51 (by decide) (by decide) (by decide)

private theorem ban_3_3 : Block 16 3 22 := by
  exact Block.split ban_4_3 ban_4_19 (by decide) (by decide) (by decide)

private theorem ban_3_11 : Block 16 11 19 := by
  exact Block.shift ban_2_1 (by intro t; unfold E; split <;> split <;> omega)

private theorem ban_2_3 : Block 8 3 22 := by
  exact Block.split ban_3_3 ban_3_11 (by decide) (by decide) (by decide)

private theorem ban_1_3 : Block 4 3 22 := by
  exact Block.split ban_2_3 ban_2_7 (by decide) (by decide) (by decide)

theorem no_run_22 {n} (hn : Live n) : ¬ Run 22 n := by
  have ho := hn.2
  rcases (show n%4=1 ∨ n%4=3 by omega) with h|h
  · exact ban_1_1 n hn h
  · exact ban_1_3 n hn h
/-- At a draw the player can choose a drawing contraction if one exists. -/
theorem draw_choice {n} (h : D n) :
    (¬ P (E n) ∧ D (L n)) ∨ (N (L n) ∧ D (E n)) := by
  obtain ⟨hn, hw, hp⟩ := h
  have he : ¬ P (E n) := fun p => hw (.high hn p)
  have hl : ¬ P (L n) := fun p => hw (.low hn p)
  by_cases hL : N (L n)
  · exact .inr ⟨hL,(e_live hn).1,fun hE => hp (.both hn hE hL),he⟩
  have h1 : L n ≠ 1 := fun h1 => hl (h1.symm ▸ Cert.terminal)
  have ho := (l_spec hn).1
  exact .inl ⟨he,⟨by omega,ho⟩,hL,hl⟩

/-- A segment takes k expansions with certified winning alternatives, then
    one contraction into S whose alternative is not a certified loss. -/
inductive Segment (S : Nat → Prop) : Nat → Nat → Prop
  | stop {n} : Live n → ¬ P (E n) → S (L n) → Segment S 0 n
  | more {k n} : Live n → N (L n) → Segment S k (E n) → Segment S (k+1) n

theorem segment_of_bound {n k} (h : D n) (b : ¬ Run k n) :
    ∃ j, j < k ∧ Segment D j n := by
  induction k generalizing n with
  | zero => exact False.elim (b trivial)
  | succ k ih =>
    rcases draw_choice h with ⟨he,hl⟩ | ⟨hl,he⟩
    · exact ⟨0, by omega, .stop h.1 he hl⟩
    · obtain ⟨j,hj,hs⟩ := ih he (fun hr => b ⟨hl,hr⟩)
      exact ⟨j+1,by omega,.more h.1 hl hs⟩

theorem drawing_segment {n} (h : D n) : ∃ j, j < 22 ∧ Segment D j n :=
  segment_of_bound h (no_run_22 h.1)

def Closed (S : Nat → Prop) := ∀ n, S n → ∃ j, j < 22 ∧ Segment S j n

theorem cert_excludes_segment {S} (hs : Closed S) {n b} (h : Cert n b) :
    ∀ j, ¬ Segment S j n := by
  induction h with
  | terminal =>
    intro j seg
    cases seg with
    | stop hl _ _ | more hl _ _ => exact Nat.lt_irrefl 1 hl.1
  | high _ hp ih =>
    intro j seg
    cases seg with
    | stop _ he _ => exact he hp
    | more _ _ tail => exact ih _ tail
  | low _ hp ih =>
    intro j seg
    cases seg with
    | stop _ _ hL =>
      obtain ⟨i,_,s⟩ := hs _ hL
      exact ih i s
    | more _ hL _ => exact clash hL hp
  | both _ _ _ ihe ihl =>
    intro j seg
    cases seg with
    | stop _ _ hL =>
      obtain ⟨i,_,s⟩ := hs _ hL
      exact ihl i s
    | more _ _ tail => exact ihe _ tail

theorem closed_draws {S} (hs : Closed S) {n} (h : S n) : D n := by
  obtain ⟨j,_,s⟩ := hs n h
  refine ⟨?_,fun p => cert_excludes_segment hs p j s,fun p => cert_excludes_segment hs p j s⟩
  cases s with
  | stop hn _ _ | more hn _ _ => exact hn

/-- Equivalence with the existence of a closed set for the compressed game. -/
theorem reduction : (∃ n, D n) ↔ ∃ S, Closed S ∧ ∃ n, S n := by
  constructor
  · exact fun h => ⟨D,fun _ hn => drawing_segment hn,h⟩
  · rintro ⟨S,hS,n,hn⟩
    exact ⟨n,closed_draws hS hn⟩

def LeastDraw (n : Nat) := D n ∧ ∀ m, m < n → ¬ D m

theorem least_exists (h : ∃ n, D n) : ∃ n, LeastDraw n := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m < n ∧ D m
    · obtain ⟨m,hm,hd⟩ := e
      exact ih m hm hd
    exact ⟨n,h,fun m hm hd => e ⟨m,hm,hd⟩⟩

theorem least_step {m n} (hm : LeastDraw m) (hn : D n) (lt : L n < m) :
    N (L n) ∧ D (E n) := (draw_choice hn).resolve_left (fun h => hm.2 _ lt h.2)

#print axioms moves
#print axioms exclusive
#print axioms no_run_22
#print axioms drawing_segment
#print axioms reduction
#print axioms least_exists

/-- Equivalent target with one contraction per segment of at most 22 moves. -/
theorem all_decided_iff :
    (∀ n, n%2=1 → N n ∨ P n) ↔ ¬ ∃ S, Closed S ∧ ∃ n, S n := by
  rw [← reduction]
  constructor
  · rintro h ⟨n,hd⟩
    exact (h n hd.1.2).elim hd.2.1 hd.2.2
  · intro h n hn
    by_cases hm : n=1
    · exact .inr (hm.symm ▸ Cert.terminal)
    by_cases hw : N n
    · exact .inl hw
    by_cases hp : P n
    · exact .inr hp
    exact False.elim (h ⟨n,⟨by omega,hn⟩,hw,hp⟩)

#print axioms all_decided_iff


/-- These classes have an equivalent smaller state at scale about 9/16. -/
def Fast (n : Nat) : Prop :=
  n%32=9 ∨ n%32=23 ∨ n%128=51 ∨ n%128=77

theorem fast_smaller {n : Nat} (h : Fast n) :
    ∃ m, Same n m ∧ 16*m ≤ 9*n+5 := by
  rcases h with h|h|h|h
  · obtain ⟨t,rfl⟩ : ∃ t, n = 32*t+9 := ⟨n/32,by omega⟩
    exact ⟨_, same_32_9 t, by omega⟩
  · obtain ⟨t,rfl⟩ : ∃ t, n = 32*t+23 := ⟨n/32,by omega⟩
    exact ⟨_, same_32_23 t, by omega⟩
  · obtain ⟨t,rfl⟩ : ∃ t, n = 128*t+51 := ⟨n/128,by omega⟩
    exact ⟨_, same_128_51 t, by omega⟩
  · obtain ⟨t,rfl⟩ : ∃ t, n = 128*t+77 := ⟨n/128,by omega⟩
    exact ⟨_, same_128_77 t, by omega⟩

def Excluded (n : Nat) : Prop := Fast n ∨ n%36=1 ∨ n%36=35 ∨ Fast (E n)

theorem minimal_sieve {n} (h : LeastDraw n) : ¬ Excluded n := by
  have hn := h.1.1.1
  have he := (least_step h h.1 (l_spec h.1.1).2.2).2
  rintro (hx|hx|hx|hx)
  · obtain ⟨m,hs,hm⟩ := fast_smaller hx
    exact h.2 m (by omega) (hs.draw.mp h.1)
  · obtain ⟨t, rfl⟩ : ∃ t, n=36*t+37 := ⟨n/36-1,by omega⟩
    exact h.2 _ (by omega : 32*t+33 < 36*t+37) ((same_32_33 t).draw.mpr h.1)
  · obtain ⟨t, rfl⟩ : ∃ t, n=36*t+35 := ⟨n/36,by omega⟩
    exact h.2 _ (by omega : 32*t+31 < 36*t+35) ((same_32_31 t).draw.mpr h.1)
  · obtain ⟨m,hs,hm⟩ := fast_smaller hx
    have ha : 2*E n ≤ 3*n+1 := by unfold E; split <;> omega
    have hb : 9 ≤ E n := by unfold Fast at hx; omega
    exact h.2 m (by omega) (hs.draw.mp he)

theorem sieve_period (n : Nat) : Excluded (n+2304) ↔ Excluded n := by
  have he : E (n+2304) = E n + 3456 := by unfold E; split <;> split <;> omega
  unfold Excluded Fast
  rw [he]
  omega

def fastB (n : Nat) : Bool :=
  n%32==9 || n%32==23 || n%128==51 || n%128==77

def excludedB (n : Nat) : Bool :=
  fastB n || n%36==1 || n%36==35 || fastB (E n)

theorem excluded_spec (n) : excludedB n = true ↔ Excluded n := by
  simp [excludedB,fastB,Excluded,Fast,or_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sieve_count :
    ((List.range 1152).filter (fun i => excludedB (2*i+1))).length = 416 := by
  decide +kernel

#print axioms minimal_sieve
#print axioms sieve_count
#print axioms sieve_period


/- A limitation of finite forward tests. The colors below are free
   variables at the horizon. They are not strategy certificates. -/
namespace Horizon
inductive Color | win | loss | draw deriving DecidableEq
open Color

def rule (a b : Color) :=
  if a = loss ∨ b = loss then win else if a = win ∧ b = win then loss else draw

/-- All vertices through this depth are live. Repeated occurrences of the
    same integer have the same color. No smaller vertex is colored draw. -/
def Test (root : Nat) (f : Nat → Color) : Nat → Nat → Prop
  | 0, n => Live n ∧ (f n = draw → root ≤ n)
  | d+1, n => Live n ∧ (f n = draw → root ≤ n) ∧
      f n = rule (f (E n)) (f (L n)) ∧
      Test root f d (E n) ∧ Test root f d (L n)

def cell (u M t i : Nat) := 2^(M-(t+i)) * (3^t*u) + 1
def color (t i : Nat) := if 2*i ≤ t then draw else if t%2=0 then loss else win

theorem compatible (t i : Nat) :
    color t i = rule (color (t+1) i) (color (t+1) (i+1)) := by
  unfold color
  repeat' first | rfl | omega | split

theorem odd3 {u : Nat} (hu : u%2=1) (t : Nat) : 3^t*u % 2 = 1 := by
  induction t with
  | zero => simpa using hu
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_comm (3^t), Nat.mul_assoc]
    omega

theorem inject {u M t i s j : Nat} (hu : u%2=1) (h : t+i ≤ M) (g : s+j ≤ M)
    (e : cell u M t i = cell u M s j) : t=s ∧ i=j := by
  have up : 0 < u := by omega
  unfold cell at e
  have ha := Nat.add_right_cancel e
  have hb := congrArg strip ha
  rw [strip_pow,strip_pow,strip_odd (odd3 hu t),strip_odd (odd3 hu s)] at hb
  have ht := (Nat.pow_right_inj (by decide : 1<3)).mp (Nat.eq_of_mul_eq_mul_right up hb)
  subst s
  have he := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos (by decide : 0<3)) up) ha
  have hs := (Nat.pow_right_inj (by decide : 1<2)).mp he
  omega

theorem paint {u : Nat} (hu : u%2=1) (M : Nat) :
    ∃ f : Nat → Color, ∀ t i, t+i ≤ M → f (cell u M t i) = color t i := by
  classical
  have hp : ∀ n, ∃ c, ∀ t i, t+i ≤ M → cell u M t i = n → c = color t i := by
    intro n
    by_cases hx : ∃ t i, t+i ≤ M ∧ cell u M t i = n
    · obtain ⟨s,j,hs,rfl⟩ := hx
      refine ⟨color s j, ?_⟩
      intro t i h e
      obtain ⟨rfl,rfl⟩ := inject hu h hs e
      rfl
    · exact ⟨win,fun t i h e => False.elim (hx ⟨t,i,h,e⟩)⟩
  exact ⟨fun n => Classical.choose (hp n),fun t i h => Classical.choose_spec (hp _) t i h rfl⟩

theorem high_enough {u M t i : Nat} (h : t+i ≤ M) (hc : color t i = draw) :
    2^M*u+1 ≤ cell u M t i := by
  have hi : 2*i ≤ t := by
    unfold color at hc
    split at hc
    · assumption
    · split at hc <;> contradiction
  have hp : 2^(t+i) ≤ 3^t := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    have ha := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (t+i)*2 ≤ 3*t)
    have hb := Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) t
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 t] at hb
    exact Nat.le_trans ha hb
  unfold cell
  have e : 2^M = 2^(M-(t+i)) * 2^(t+i) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h]
  rw [e, Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)) _

theorem live_cell {u M t i : Nat} (hu : u%2=1) (h : t+i < M) : Live (cell u M t i) := by
  have e : ∃ k, M-(t+i) = k+1 := ⟨M-(t+i)-1,by omega⟩
  obtain ⟨k,hk⟩ := e
  unfold cell Live
  rw [hk,Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]
  have hp := Nat.mul_pos (Nat.two_pow_pos k)
    (Nat.mul_pos (Nat.pow_pos (n:=t) (by decide : 0<3)) (by omega : 0<u))
  omega

theorem next_cell {u M t i : Nat} (h : t+i+2 < M) :
    E (cell u M t i) = cell u M (t+1) i ∧
    L (cell u M t i) = cell u M (t+1) (i+1) := by
  let k := M-(t+i+3)
  have h0 : M-(t+i) = k+3 := by unfold k; omega
  have h1 : M-(t+1+i) = k+2 := by unfold k; omega
  have h2 : M-(t+1+(i+1)) = k+1 := by unfold k; omega
  unfold cell
  rw [h0,h1,h2,Nat.pow_add,Nat.pow_add (2:Nat) k 2,Nat.pow_succ 2 k,Nat.pow_succ 3 t]
  have a : 2^k * 2^3 * (3^t * u) = 8 * (2^k * (3^t * u)) := by
    rw [Nat.mul_comm (2^k), Nat.mul_assoc]
  have b : 2^k * 2^2 * (3^t * 3 * u) = 12 * (2^k * (3^t * u)) := by
    change 2^k * 4 * (3^t * 3 * u) = (4*3) * (2^k * (3^t * u))
    ac_rfl
  have c : 2^k * 2 * (3^t * 3 * u) = 6 * (2^k * (3^t * u)) := by
    change 2^k * 2 * (3^t * 3 * u) = (2*3) * (2^k * (3^t * u))
    ac_rfl
  rw [a,b,c]
  generalize 2^k * (3^t * u) = z
  unfold E L
  rw [if_pos (by omega : (8*z+1)%4=1),if_pos (by omega : (8*z+1)%4=1)]
  rw [show 3*(8*z+1)+1 = 2^2*(6*z+1) by omega,strip_pow,strip_odd (by omega : (6*z+1)%2=1)]
  omega

theorem grid_test {u M : Nat} (hu : u%2=1) {f : Nat → Color}
    (hf : ∀ t i, t+i ≤ M → f (cell u M t i) = color t i)
    (d t i : Nat) (h : t+i+2*d < M) :
    Test (2^M*u+1) f d (cell u M t i) := by
  have hl := live_cell (M:=M) (t:=t) (i:=i) hu (by omega)
  have hg : f (cell u M t i) = draw → 2^M*u+1 ≤ cell u M t i := by
    rw [hf t i (by omega)]
    exact high_enough (by omega)
  induction d generalizing t i with
  | zero => exact ⟨hl,hg⟩
  | succ d ih =>
    obtain ⟨ha,hb⟩ := next_cell (M:=M) (u:=u) (t:=t) (i:=i) (by omega)
    rw [Test,ha,hb]
    refine ⟨hl,hg,?_,?_,?_⟩
    · rw [hf t i (by omega),hf (t+1) i (by omega),hf (t+1) (i+1) (by omega), compatible]
    · apply ih
      · omega
      · exact live_cell hu (by omega)
      rw [hf _ _ (by omega)]
      exact high_enough (by omega)
    · apply ih
      · omega
      · exact live_cell hu (by omega)
      rw [hf _ _ (by omega)]
      exact high_enough (by omega)

/-- Any prescribed finite depth permits a locally consistent drawing root
    without a smaller draw, for an infinite family of actual starting values. -/
theorem finite_obstruction (d M u : Nat) (hm : 2*d < M) (hu : u%2=1) :
    ∃ f : Nat → Color, f (2^M*u+1) = draw ∧ Test (2^M*u+1) f d (2^M*u+1) := by
  obtain ⟨f,hf⟩ := paint hu M
  refine ⟨f,?_,?_⟩
  · simpa [cell,color] using hf 0 0 (by omega)
  · simpa [cell] using grid_test hu hf d 0 0 (by omega)

#print axioms finite_obstruction
end Horizon
end Althofer

