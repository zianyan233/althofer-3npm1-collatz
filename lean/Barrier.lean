import Mathlib.Tactic.IntervalCases
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The only inputs considered in the game are positive odd naturals.
    The inductive family below encodes finite winning/losing proof trees.
    Infinite plays do not generate proofs. -/
namespace Three

def strip (x : ℕ) : ℕ :=
  if 0 < x ∧ x % 2 = 0 then strip (x / 2) else x
termination_by x
decreasing_by omega

theorem strip_odd {x : ℕ} (hx : x % 2 = 1) : strip x = x := by
  rw [strip, if_neg (by omega)]

theorem strip_two (x : ℕ) : strip (2*x) = strip x := by
  by_cases h : x = 0
  · simp [h]
  rw [strip, if_pos (by omega), show 2*x/2 = x by omega]

theorem strip_pow (k x : ℕ) : strip (2^k * x) = strip x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, strip_two, ih]

def lo (n : ℕ) := strip (3*n-1)
def hi (n : ℕ) := strip (3*n+1)

inductive Cert : Bool → ℕ → Prop where
  | terminal : Cert false 1
  | winL {n} : 1 < n → Cert false (lo n) → Cert true n
  | winR {n} : 1 < n → Cert false (hi n) → Cert true n
  | loss {n} : 1 < n → Cert true (lo n) → Cert true (hi n) → Cert false n

abbrev N := Cert true
abbrev P := Cert false
def D (n : ℕ) := ¬N n ∧ ¬P n

theorem separate {b n} (h : Cert b n) : ¬ Cert (!b) n := by
  induction h with
  | terminal => intro h; cases h <;> omega
  | winL _ _ ih => intro h; cases h with
    | terminal => omega
    | loss _ l _ => exact ih l
  | winR _ _ ih => intro h; cases h with
    | terminal => omega
    | loss _ _ r => exact ih r
  | loss _ _ _ il ir => intro h; cases h with
    | winL _ h => exact il h
    | winR _ h => exact ir h

def Pair (n x y : ℕ) := 1 < n ∧ ((lo n = x ∧ hi n = y) ∨ (lo n = y ∧ hi n = x))
def Edge (n x : ℕ) := 1 < n ∧ (lo n = x ∨ hi n = x)

theorem edgeN {n x} (e : Edge n x) (p : P x) : N n := by
  rcases e with ⟨h, h'|h'⟩
  · exact .winL h (h'.symm ▸ p)
  · exact .winR h (h'.symm ▸ p)

theorem win {n x y} (e : Pair n x y) : N n ↔ P x ∨ P y := by
  have h : N n ↔ P (lo n) ∨ P (hi n) := by
    constructor
    · intro a
      cases a with
      | winL _ l => exact .inl l
      | winR _ r => exact .inr r
    · rintro (l|r)
      · exact .winL e.1 l
      · exact .winR e.1 r
  rcases e.2 with ⟨a,b⟩|⟨a,b⟩ <;> rw [h,a,b]
  · exact or_comm

theorem lose {n x y} (e : Pair n x y) : P n ↔ N x ∧ N y := by
  have h : P n ↔ N (lo n) ∧ N (hi n) := by
    constructor
    · intro a
      cases a with
      | terminal => have := e.1; omega
      | loss _ l r => exact ⟨l,r⟩
    · exact fun a => .loss e.1 a.1 a.2
  rcases e.2 with ⟨a,b⟩|⟨a,b⟩ <;> rw [h,a,b]
  · exact and_comm

structure Same (x y : ℕ) : Prop where
  wins : N x ↔ N y
  loses : P x ↔ P y

theorem draw_equation {x : ℕ} (hx : 1 < x) :
    D x ↔ (¬ P (lo x)) ∧ (¬ P (hi x)) ∧ (D (lo x) ∨ D (hi x)) := by
  have e : Pair x (lo x) (hi x) := ⟨hx,.inl ⟨rfl,rfl⟩⟩
  constructor
  · intro d
    have l : ¬ P (lo x) := fun p => d.1 ((win e).mpr (.inl p))
    have r : ¬ P (hi x) := fun p => d.1 ((win e).mpr (.inr p))
    refine ⟨l,r,?_⟩
    by_cases w : N (lo x)
    · exact .inr ⟨fun w' => d.2 ((lose e).mpr ⟨w,w'⟩),r⟩
    · exact .inl ⟨w,l⟩
  · rintro ⟨l,r,d⟩
    refine ⟨fun w => ((win e).mp w).elim l r, fun p => ?_⟩
    obtain ⟨u,v⟩ := (lose e).mp p
    exact d.elim (fun g => g.1 u) (fun g => g.1 v)

theorem trap_sound (S : ℕ → Prop) (closed : ∀ n, S n →
    1 < n ∧ (¬ P (lo n)) ∧ (¬ P (hi n)) ∧ (S (lo n) ∨ S (hi n))) :
    ∀ n, S n → D n := by
  have safe (n : ℕ) (s : S n) : ¬ N n := by
    obtain ⟨hn,l,r,_⟩ := closed n s
    exact fun w => ((win (show Pair n (lo n) (hi n) from
      ⟨hn,.inl ⟨rfl,rfl⟩⟩)).mp w).elim l r
  intro n s
  obtain ⟨hn,_,_,d⟩ := closed n s
  refine ⟨safe n s, fun p => ?_⟩
  obtain ⟨l,r⟩ := (lose (show Pair n (lo n) (hi n) from ⟨hn,.inl ⟨rfl,rfl⟩⟩)).mp p
  exact d.elim (fun h => safe _ h l) (fun h => safe _ h r)

theorem Same.draws {x y} (s : Same x y) : D x ↔ D y := by
  unfold D
  rw [s.wins, s.loses]

theorem diamond {n x y g a b : ℕ}
    (h : Pair n x y) (l : Pair x g a) (r : Pair y g b) (pg : P g) : P n :=
  (lose h).2 ⟨(win l).2 (.inl pg), (win r).2 (.inl pg)⟩

-- Both children have a common child g. Each move of g is also a move
-- of at least one of the two remaining grandchildren a, b.
theorem overlap {n x y g a b : ℕ}
    (h : Pair n x y) (l : Pair x g a) (r : Pair y g b)
    (hg : 1 < g) (ea : Edge a (lo g)) (eb : Edge b (hi g)) : Same n g := by
  have cover : N g → N a ∨ N b := by
    intro w
    cases w with
    | winL _ p => exact .inl (edgeN ea p)
    | winR _ p => exact .inr (edgeN eb p)
  constructor
  · rw [win h, lose l, lose r]
    exact ⟨fun p => p.elim And.left And.left, fun w =>
      (cover w).elim (fun v => .inl ⟨w,v⟩) (fun v => .inr ⟨w,v⟩)⟩
  · refine ⟨?_, diamond h l r⟩
    rw [lose h, win l, win r]
    rintro ⟨p|p, q|q⟩
    · exact p
    · exact p
    · exact q
    · have aux {t z} (e : Edge t z) (pt : P t) : N z := by
        rcases (lose (show Pair t (lo t) (hi t) from ⟨e.1,.inl ⟨rfl,rfl⟩⟩)).1 pt with ⟨u,v⟩
        rcases e.2 with eq|eq
        · exact eq ▸ u
        · exact eq ▸ v
      exact .loss hg (aux ea p) (aux eb q)

theorem strip_eq {x y k : ℕ} (h : x = 2^k * y) : strip x = strip y := by
  rw [h, strip_pow]

theorem lo_eq {x y k : ℕ} (h : 3*x-1 = 2^k * y) (o : y%2 = 1) : lo x = y :=
  (strip_eq h).trans (strip_odd o)

theorem hi_eq {x y k : ℕ} (h : 3*x+1 = 2^k * y) (o : y%2 = 1) : hi x = y :=
  (strip_eq h).trans (strip_odd o)

theorem reduce_plus1 (t : ℕ) (ht : 1 ≤ t) : Same (32*t+1) (36*t+1) := by
  apply overlap (x := (48*t+1)) (y := (24*t+1)) (a := (72*t+1)) (b := (18*t+1))
  · refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 2) <;> norm_num <;> omega
  · refine ⟨by omega, .inr ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 2) <;> norm_num <;> omega
  · refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 2) <;> norm_num <;> omega
  · omega
  · refine ⟨by omega, .inr ?_⟩
    unfold lo hi
    apply strip_eq (k := 1); norm_num; omega
  · refine ⟨by omega, .inl ?_⟩
    unfold lo hi
    symm; apply strip_eq (k := 1); norm_num; omega

theorem reduce_minus1 (t : ℕ) (ht : 1 ≤ t) : Same (32*t-1) (36*t-1) := by
  apply overlap (x := (24*t-1)) (y := (48*t-1)) (a := (18*t-1)) (b := (72*t-1))
  · refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 2) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  · refine ⟨by omega, .inr ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 2) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  · refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 2) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  · omega
  · refine ⟨by omega, .inr ?_⟩
    unfold lo hi
    symm; apply strip_eq (k := 1); norm_num; omega
  · refine ⟨by omega, .inl ?_⟩
    unfold lo hi
    apply strip_eq (k := 1); norm_num; omega

theorem reduce_plus9 (t : ℕ) : Same (32*t+9) (18*t+5) := by
  apply overlap (x := (48*t+13)) (y := (24*t+7)) (a := (72*t+19)) (b := (36*t+11))
  · refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 2) <;> norm_num <;> omega
  · refine ⟨by omega, .inr ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 3) <;> norm_num <;> omega
  · refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 2) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  · omega
  · refine ⟨by omega, .inl ?_⟩
    unfold lo
    apply strip_eq (k := 2); norm_num; omega
  · refine ⟨by omega, .inl ?_⟩
    unfold lo hi
    apply strip_eq (k := 1); norm_num; omega

theorem reduce_minus9 (t : ℕ) (ht : 1 ≤ t) : Same (32*t-9) (18*t-5) := by
  apply overlap (x := (24*t-7)) (y := (48*t-13)) (a := (36*t-11)) (b := (72*t-19))
  · refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 2) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  · refine ⟨by omega, .inr ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 2) <;> norm_num <;> omega
  · refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 3) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  · omega
  · refine ⟨by omega, .inr ?_⟩
    unfold lo hi
    apply strip_eq (k := 1); norm_num; omega
  · refine ⟨by omega, .inr ?_⟩
    unfold hi
    apply strip_eq (k := 2); norm_num; omega

theorem reduce_plus51 (t : ℕ) : Same (128*t+51) (72*t+29) := by
  apply overlap (x := (192*t+77)) (y := (48*t+19)) (a := (288*t+115)) (b := (18*t+7))
  · refine ⟨by omega, .inr ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 3) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  · refine ⟨by omega, .inr ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 3) <;> norm_num <;> omega
  · refine ⟨by omega, .inr ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 3) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  · omega
  · refine ⟨by omega, .inl ?_⟩
    unfold lo
    apply strip_eq (k := 2); norm_num; omega
  · refine ⟨by omega, .inr ?_⟩
    unfold hi
    symm; apply strip_eq (k := 2); norm_num; omega

theorem reduce_minus51 (t : ℕ) (ht : 1 ≤ t) : Same (128*t-51) (72*t-29) := by
  apply overlap (x := (48*t-19)) (y := (192*t-77)) (a := (18*t-7)) (b := (288*t-115))
  · refine ⟨by omega, .inr ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 3) <;> norm_num <;> omega
  · refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 3) <;> norm_num <;> omega
  · refine ⟨by omega, .inl ⟨?_, ?_⟩⟩
    · apply lo_eq (k := 3) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  · omega
  · refine ⟨by omega, .inl ?_⟩
    unfold lo
    symm; apply strip_eq (k := 2); norm_num; omega
  · refine ⟨by omega, .inr ?_⟩
    unfold hi
    apply strip_eq (k := 2); norm_num; omega

/-! A period p in this section is a period of the odd index i, for n=2*i+1.
    The two ±9 identities already suffice for the period obstruction. -/
def Tail (f : ℕ → Prop) (B p : ℕ) :=
  ∀ x y, B ≤ x → B ≤ y → x ≡ y [MOD p] → (f x ↔ f y)

structure Shifts (f : ℕ → Prop) : Prop where
  plus : ∀ t, f (9*t+2) ↔ f (16*t+4)
  minus : ∀ t, f (9*t+6) ↔ f (16*t+11)

theorem solve_large {p c : ℕ} (hp : 0 < p) (_hc : 0 < c) (u : p.Coprime c)
    (r x B : ℕ) (hr : r < c) :
    ∃ t, B ≤ t ∧ c*t+r ≡ x [MOD p] := by
  obtain ⟨z,hz,hrz⟩ := Nat.chineseRemainder u x r
  have zr : z % c = r := Eq.trans hrz (Nat.mod_eq_of_lt hr)
  refine ⟨z/c + p*B, (Nat.le_mul_of_pos_left B hp).trans (Nat.le_add_left _ _), ?_⟩
  rw [show c*(z/c+p*B)+r = z+p*(c*B) by
    have e := Nat.div_add_mod z c
    rw [zr] at e
    calc
      _ = (c*(z/c)+r)+p*(c*B) := by ring
      _ = _ := by rw [e]]
  unfold Nat.ModEq at *
  simpa using hz

theorem scale {p B : ℕ} {f : ℕ → Prop} (per : Tail f B p)
    {c d r s : ℕ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (hr : r < c)
    (u : p.Coprime c) (eq : ∀ t, f (c*t+r) ↔ f (d*t+s))
    {x y : ℕ} (hx : B ≤ x) (hy : B ≤ y) (h : d*x ≡ d*y [MOD p]) :
    f x ↔ f y := by
  obtain ⟨t,ht,et⟩ := solve_large hp hc u r x B hr
  obtain ⟨v,hv,ev⟩ := solve_large hp hc u r y B hr
  have e := ((et.mul_left d).trans h).trans (ev.mul_left d).symm
  rw [show d*(c*t+r) = c*(d*t)+d*r by ring,
      show d*(c*v+r) = c*(d*v)+d*r by ring] at e
  have g := (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e).cancel_left_of_coprime u.gcd_eq_one
  have c1 := Nat.le_mul_of_pos_left t hc
  have c2 := Nat.le_mul_of_pos_left v hc
  have d1 := Nat.le_mul_of_pos_left t hd
  have d2 := Nat.le_mul_of_pos_left v hd
  exact (per _ _ hx (by omega) et.symm).trans ((eq t).trans
    ((per _ _ (by omega) (by omega) (g.add_right s)).trans
      ((eq v).symm.trans (per _ _ (by omega) hy ev))))

theorem unit_step {p B : ℕ} {f : ℕ → Prop} (per : Tail f B p)
    (sh : Shifts f) (hp : 0 < p) (u : p.Coprime 16)
    {x y : ℕ} (hx : B ≤ x) (hy : B ≤ y) (h : 9*x+1 ≡ 9*y [MOD p]) :
    f x ↔ f y := by
  obtain ⟨t,ht,et⟩ := solve_large hp (by decide) u 11 x B (by decide)
  obtain ⟨v,hv,ev⟩ := solve_large hp (by decide) u 4 y B (by decide)
  have e := (((et.mul_left 9).add_right 1).trans h).trans (ev.mul_left 9).symm
  rw [show 9*(16*t+11)+1 = 16*(9*t+6)+4 by omega,
      show 9*(16*v+4) = 16*(9*v+2)+4 by omega] at e
  have g := (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e).cancel_left_of_coprime u.gcd_eq_one
  exact (per x (16*t+11) hx (by omega) et.symm).trans ((sh.minus t).symm.trans
    ((per (9*t+6) (9*v+2) (by omega) (by omega) g).trans
      ((sh.plus v).trans (per (16*v+4) y (by omega) hy ev))))

theorem coprime_constant {p B : ℕ} {f : ℕ → Prop} (per : Tail f B p)
    (sh : Shifts f) (hp : 0 < p) (u : p.Coprime 16) (v : p.Coprime 9)
    (x y : ℕ) (hx : B ≤ x) (hy : B ≤ y) : f x ↔ f y := by
  have walk (a : ℕ) (ha : B ≤ a) (k : ℕ) :
      ∃ z, B ≤ z ∧ (f a ↔ f z) ∧ 9*z ≡ 9*a+k [MOD p] := by
    induction k with
    | zero => exact ⟨a,ha,Iff.rfl,Nat.ModEq.refl _⟩
    | succ k ih =>
      obtain ⟨z,hz,az,ez⟩ := ih
      obtain ⟨w,hw,ew⟩ := solve_large hp (by decide) v 0 (9*z+1) B (by decide)
      have hw9 : 9*w ≡ 9*z+1 [MOD p] := ew
      exact ⟨w, hw, az.trans (unit_step per sh hp u hz hw hw9.symm),
        hw9.trans (ez.add_right 1)⟩
  obtain ⟨z,hz,az,ez⟩ := walk x hx (9*y)
  obtain ⟨w,hw,aw,ew⟩ := walk y hy (9*x)
  rw [add_comm (9*y) (9*x)] at ew
  exact az.trans ((per z w hz hw ((ez.trans ew.symm).cancel_left_of_coprime
    v.gcd_eq_one)).trans aw.symm)

theorem period_obstruction {f : ℕ → Prop} (sh : Shifts f) (B p : ℕ)
    (hp : 0 < p) (good : ¬ 6 ∣ p) (per : Tail f B p) :
    ∀ x y, B ≤ x → B ≤ y → (f x ↔ f y) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h2 : 2 ∣ p
    · have h3 : ¬ 3 ∣ p := fun h3 => good
        ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3)
      have u : p.Coprime 9 := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right 2)
      obtain ⟨m,rfl⟩ := h2
      apply ih m (by omega) (by omega) (fun h => good (dvd_mul_of_dvd_right h 2))
      intro x y hx hy he
      apply scale per (c := 9) (d := 16) (r := 2) (s := 4) hp (by decide)
        (by decide) (by decide) u sh.plus hx hy
      exact (he.mul_left' 16).of_dvd (Nat.mul_dvd_mul_right (by decide : 2 ∣ 16) m)
    have u : p.Coprime 16 := ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right 4)
    by_cases h3 : 3 ∣ p
    · obtain ⟨m,rfl⟩ := h3
      apply ih m (by omega) (by omega) (fun h => good (dvd_mul_of_dvd_right h 3))
      intro x y hx hy he
      apply scale per (c := 16) (d := 9) (r := 4) (s := 2) hp (by decide)
        (by decide) (by decide) u (fun t => (sh.plus t).symm) hx hy
      exact (he.mul_left' 9).of_dvd (Nat.mul_dvd_mul_right (by decide : 3 ∣ 9) m)
    exact coprime_constant per sh hp u ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right 2)

/-! The four disjoint families are the odd inputs whose larger halving
    exponent is 2 or 3. No bound on the valuation of the grandchild. -/
theorem transfer1 (t : ℕ) (ht : 0 < t) (pg : P (strip (9*t+1))) :
    P (8*t+1) ∧ N (12*t+1) := by
  have e : Pair (8*t+1) (12*t+1) (6*t+1) := by
    refine ⟨by omega, .inl ⟨?_,?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 2) <;> norm_num <;> omega
  have l : N (12*t+1) := by
    apply Cert.winR (by omega)
    rwa [show hi (12*t+1) = strip (9*t+1) by apply strip_eq (k := 2); norm_num; omega]
  refine ⟨(lose e).2 ⟨l, ?_⟩, l⟩
  apply Cert.winL (by omega)
  rwa [show lo (6*t+1) = strip (9*t+1) by apply strip_eq (k := 1); norm_num; omega]

theorem transfer7 (t : ℕ) (pg : P (strip (9*t+8))) : P (8*t+7) := by
  have e : Pair (8*t+7) (12*t+11) (6*t+5) := by
    refine ⟨by omega, .inr ⟨?_,?_⟩⟩
    · apply lo_eq (k := 2) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  apply (lose e).2
  constructor
  · apply Cert.winL (by omega)
    rwa [show lo (12*t+11) = strip (9*t+8) by apply strip_eq (k := 2); norm_num; omega]
  · apply Cert.winR (by omega)
    rwa [show hi (6*t+5) = strip (9*t+8) by apply strip_eq (k := 1); norm_num; omega]

theorem transfer3 (t : ℕ) (ht : 0 < t) (pg : P (strip (9*t+2))) : P (16*t+3) := by
  have e : Pair (16*t+3) (24*t+5) (6*t+1) := by
    refine ⟨by omega, .inr ⟨?_,?_⟩⟩
    · apply lo_eq (k := 3) <;> norm_num <;> omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega
  apply (lose e).2
  constructor
  · apply Cert.winR (by omega)
    rwa [show hi (24*t+5) = strip (9*t+2) by apply strip_eq (k := 3); norm_num; omega]
  · apply Cert.winR (by omega)
    rwa [show hi (6*t+1) = strip (9*t+2) by apply strip_eq (k := 1); norm_num; omega]

theorem transfer13 (t : ℕ) (pg : P (strip (9*t+7))) : P (16*t+13) := by
  have e : Pair (16*t+13) (24*t+19) (6*t+5) := by
    refine ⟨by omega, .inl ⟨?_,?_⟩⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply hi_eq (k := 3) <;> norm_num <;> omega
  apply (lose e).2
  constructor
  · apply Cert.winL (by omega)
    rwa [show lo (24*t+19) = strip (9*t+7) by apply strip_eq (k := 3); norm_num; omega]
  · apply Cert.winL (by omega)
    rwa [show lo (6*t+5) = strip (9*t+7) by apply strip_eq (k := 1); norm_num; omega]

theorem unbounded (B : ℕ) :
    ∃ i j, B ≤ i ∧ B ≤ j ∧ P (2*i+1) ∧ N (2*j+1) := by
  have seed (k : ℕ) : ∃ t, k ≤ t ∧ strip (9*t+1) = 1 := by
    induction k with
    | zero => exact ⟨0, by omega, strip_odd (by decide)⟩
    | succ k ih =>
      obtain ⟨t,h,e⟩ := ih
      refine ⟨64*t+7,by omega,?_⟩
      exact (strip_eq (y := 9*t+1) (k := 6) (by norm_num; omega)).trans e
  obtain ⟨t,h,e⟩ := seed (B+1)
  have r := transfer1 t (by omega) (by rw [e]; exact .terminal)
  exact ⟨4*t,6*t,by omega,by omega,by rw [show 2*(4*t)+1 = 8*t+1 by omega]; exact r.1,
    by rw [show 2*(6*t)+1 = 12*t+1 by omega]; exact r.2⟩

theorem shifts_of_same (F : ℕ → Prop) (resp : ∀ {x y}, Same x y → (F x ↔ F y)) :
    Shifts (fun i => F (2*i+1)) := by
  constructor
  · intro t
    rw [show 2*(9*t+2)+1 = 18*t+5 by omega, show 2*(16*t+4)+1 = 32*t+9 by omega]
    exact (resp (reduce_plus9 t)).symm
  · intro t
    rw [show 2*(9*t+6)+1 = 18*(t+1)-5 by omega, show 2*(16*t+11)+1 = 32*(t+1)-9 by omega]
    exact (resp (reduce_minus9 (t+1) (by omega))).symm

theorem periodic_draw_tail {B p : ℕ} (hp : 0 < p) (good : ¬6 ∣ p)
    (per : Tail (fun i => D (2*i+1)) B p) :
    ∀ i, B ≤ i → ¬ D (2*i+1) := by
  obtain ⟨_,j,_,hj,_,w⟩ := unbounded B
  intro i hi d
  have e := period_obstruction (shifts_of_same D Same.draws) B p hp good per i j hi hj
  exact (e.mp d).1 w

theorem no_period_P {B p : ℕ} (hp : 0 < p) (good : ¬6 ∣ p) :
    ¬ Tail (fun i => P (2*i+1)) B p := by
  obtain ⟨i,j,hi,hj,l,w⟩ := unbounded B
  intro per
  exact separate w ((period_obstruction (shifts_of_same P Same.loses) B p hp good per i j hi hj).mp l)

theorem no_period_N {B p : ℕ} (hp : 0 < p) (good : ¬6 ∣ p) :
    ¬ Tail (fun i => N (2*i+1)) B p := by
  obtain ⟨i,j,hi,hj,l,w⟩ := unbounded B
  intro per
  exact separate l ((period_obstruction (shifts_of_same N Same.wins) B p hp good per i j hi hj).mpr w)

/-! Arithmetic used at the unconstrained end of a dyadic prescription.
    Powers of two with arbitrarily large exponents cover all units mod 3^b. -/
theorem cube_lift (b : ℕ) :
    ∃ t : ℕ, 2^(2*3^b) = 1 + 3^(b+1)*(3*t+1) := by
  induction b with
  | zero => exact ⟨0,by decide⟩
  | succ b ih =>
    obtain ⟨t,e⟩ := ih
    refine ⟨t + 3^b*(3*t+1)^2 + (3^b)^2*(3*t+1)^3, ?_⟩
    rw [show 2*3^(b+1) = (2*3^b)*3 by ring, pow_mul, e]
    ring

theorem linear_mod (v u j : ℕ) (hv : 3 ∣ v) :
    (1+v*u)^j ≡ 1+v*u*j [MOD v*3] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    have z : v*u*j*(v*u) ≡ 0 [MOD v*3] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      obtain ⟨w,rfl⟩ := hv
      exact ⟨w*u*j*u,by ring⟩
    rw [show (1+v*u*j)*(1+v*u) = 1+v*u*(j+1)+v*u*j*(v*u) by ring]
    exact z.add_left _

theorem powers_dense (a b L : ℕ) (ha : ¬3 ∣ a) :
    ∃ k, L ≤ k ∧ 2^k ≡ a [MOD 3^(b+1)] := by
  induction b with
  | zero =>
    have eq : 2^(2*L) ≡ 1 [MOD 3] := by
      rw [pow_mul]
      simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow L
    have : a%3 = 1 ∨ a%3 = 2 := by omega
    rcases this with h|h
    · exact ⟨2*L,by omega,eq.trans (show 1%3=a%3 by omega)⟩
    · refine ⟨2*L+1,by omega,?_⟩
      rw [pow_succ]
      exact (eq.mul_right 2).trans (show (1*2)%3=a%3 by omega)
  | succ b ih =>
    obtain ⟨k,hk,e⟩ := ih
    obtain ⟨t,te⟩ := cube_lift b
    let v := 3^(b+1)
    let u := 3*t+1
    have hv : 3 ∣ v := by exact ⟨3^b,by unfold v; ring⟩
    obtain ⟨h,i,g⟩ := Nat.mod_eq_mod_iff.mp e
    have cu : Nat.Coprime 3 u := Nat.prime_three.coprime_iff_not_dvd.mpr (by unfold u; omega)
    have cd : Nat.Coprime 3 (2^k*u) :=
      ((show Nat.Coprime 3 2 by decide).pow_right k).mul_right cu
    have hd := Nat.le_mul_of_pos_left u (Nat.one_le_pow k 2 (by decide))
    have hu : 0 < u := by unfold u; omega
    obtain ⟨j,_,adj⟩ := solve_large (by decide) (by omega) cd 0 (h+2*i) 0 (by omega)
    have adj' : 2^k*u*j+i ≡ h [MOD 3] := by
      unfold Nat.ModEq at *
      omega
    refine ⟨k+2*3^b*j,by omega,?_⟩
    rw [pow_add 2 k, pow_mul (2:ℕ) (2*3^b) j, te, pow_succ 3 (b+1)]
    refine ((linear_mod v u j hv).mul_left (2^k)).trans ?_
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (i*v))
    change 2^k+h*v = a+i*v at g
    rw [show 2^k*(1+v*u*j)+i*v = 2^k+(2^k*u*j+i)*v by ring, ← g, mul_comm v 3]
    exact (adj'.mul_right' v).add_left _

-- A class contains arbitrarily large examples in *each* simultaneous
-- residue class modulo *each* power of 3.
def Rich (F : ℕ → Prop) (k r : ℕ) :=
  ∀ b z L : ℕ, ∃ n, L ≤ n ∧ n%2 = 1 ∧ F n ∧ n ≡ r [MOD 2^k] ∧ n ≡ z [MOD 3^b]

theorem extract_linear {a m z w d L : ℕ} (ha : 0 < a)
    (big : a*L+d ≤ w) (cw : w ≡ a*z+d [MOD a*m]) :
    ∃ n, L ≤ n ∧ w = a*n+d ∧ n ≡ z [MOD m] := by
  have h : w-d ≡ a*z [MOD a*m] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl d)
    rwa [Nat.sub_add_cancel (by omega : d ≤ w)]
  have h0 : w-d ≡ 0 [MOD a] :=
    (h.of_mul_right m).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  obtain ⟨n,e⟩ := Nat.modEq_zero_iff_dvd.mp h0
  rw [e] at h
  exact ⟨n, Nat.le_of_mul_le_mul_left (by omega : a*L ≤ a*n) ha,
    by omega, h.mul_left_cancel' ha.ne'⟩

theorem rich_base : Rich P 0 0 := by
  intro b z L
  let w := z + 3^b
  have hw : 1 ≤ w := by
    have := Nat.one_le_pow b 3 (by decide)
    unfold w
    omega
  obtain ⟨j,hj,ej⟩ := powers_dense (9*w-1) (b+1) (9*(L+10)) (by omega)
  have hpow : j < 2^j := Nat.lt_two_pow_self
  rw [show 3^(b+1+1)=9*3^b by ring] at ej
  have c : 2^j + 1 ≡ 9*z+0 [MOD 9*3^b] := by
    have wz : w ≡ z [MOD 3^b] := by simp [w,Nat.ModEq]
    have hh := ej.add_right 1
    rw [show 9*w-1+1 = 9*w by omega] at hh
    exact hh.trans (wz.mul_left' 9)
  obtain ⟨n,hn,e,nz⟩ := extract_linear (L := L+10) (by decide) (by omega) c
  have eq : 8*(2^(j-3))+1 = 9*n := by
    rw [show 8*2^(j-3) = 2^j from calc
      8*2^(j-3) = 2^(3+(j-3)) := (pow_add 2 3 (j-3)).symm
      _ = 2^j := by rw [show 3+(j-3) = j by omega]]
    exact e
  let t := n/8
  have nt : n = 8*t+1 := by unfold t; omega
  have pg : P (strip (9*t+1)) := by
    rw [show 9*t+1 = 2^(j-3)*1 by omega, strip_pow, strip_odd (by decide : 1%2 = 1)]
    exact .terminal
  refine ⟨n, by omega, by omega, ?_, Nat.modEq_one, nz⟩
  rw [nt]
  exact (transfer1 t (by omega) pg).1

theorem rich_lift {F : ℕ → Prop} {k r l j u s d : ℕ}
    (seed : Rich P (k-j) s)
    (compatible : 2^j*s+u ≡ 3^l*r+d [MOD 2^k])
    (rule : ∀ n y : ℕ, 3 < n → y%2 = 1 → P y → 2^j*y+u = 3^l*n+d →
      n%2 = 1 ∧ F n) : Rich F k r := by
  intro b z L
  let m := 3^l*3^b
  have hp : 0 < m := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
  have hc : 0 < 2^j := Nat.two_pow_pos _
  have co : m.Coprime (2^j) := by
    unfold m
    rw [← pow_add]
    exact ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  let target := 3^l*z+d
  obtain ⟨q,_,hq⟩ := solve_large hp hc co 0 (target+(m-1)*u) 0 hc
  have aq : 2^j*q+u ≡ target [MOD m] := by
    have h := hq.add_right u
    rw [add_zero, add_assoc, show (m-1)*u+u = m*u by
      rw [← Nat.succ_mul, show (m-1).succ = m by omega]] at h
    exact h.trans (by simp [Nat.ModEq])
  obtain ⟨y,hy,yo,yp,ys,yq⟩ := seed (l+b) q (3^l*(L+4)+d)
  rw [pow_add] at yq
  have e := ((yq.mul_left (2^j)).add_right u).trans aq
  have hlarge := hy.trans (Nat.le_mul_of_pos_left y hc)
  obtain ⟨n,hn,ey,nz⟩ := extract_linear (L := L+4) (Nat.one_le_pow l 3 (by decide))
    (hlarge.trans (Nat.le_add_right _ _)) e
  obtain ⟨no,nf⟩ := rule n y (by omega) yo yp ey
  have yd : 2^j*y ≡ 2^j*s [MOD 2^k] := by
    apply (ys.mul_left' (2^j)).of_dvd
    rw [← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  have eq := (yd.add_right u).trans compatible
  rw [ey] at eq
  have cr : (2^k).Coprime (3^l) :=
    ((show Nat.Coprime 2 3 by decide).pow_left k).pow_right l
  exact ⟨n,by omega,no,nf,
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) eq).cancel_left_of_coprime cr.gcd_eq_one,nz⟩

-- The six inverse moves in the independent construction of the two seed sets.
theorem seed_P_plus1 {k j s x : ℕ} (hj : 3 ≤ j)
    (src : Rich P (k-j) s) (e : 2^j*s+1 ≡ 9*x+0 [MOD 2^k]) :
    Rich P k x := by
  apply rich_lift (l := 2) (u := 1) (d := 0) src e
  intro n y hn yo py h
  have de : 2^j*y = 8*(2^(j-3)*y) := by
    rw [← mul_assoc, show 8 * 2^(j-3) = 2^j from calc
      _ = 2^(3+(j-3)) := (pow_add 2 3 (j-3)).symm
      _ = _ := by rw [show 3+(j-3) = j by omega]]
  norm_num at h
  refine ⟨by omega, ?_⟩
  let t := n/8
  have nt : n = 8*t+1 := by unfold t; omega
  have pg : P (strip (9*t+1)) := by
    rw [show 9*t+1 = 2^(j-3)*y by omega, strip_pow, strip_odd yo]
    exact py
  rw [nt]
  exact (transfer1 t (by omega) pg).1

theorem seed_P_minus1 {k j s x : ℕ} (hj : 3 ≤ j)
    (src : Rich P (k-j) s) (e : 2^j*s+0 ≡ 9*x+1 [MOD 2^k]) :
    Rich P k x := by
  apply rich_lift (l := 2) (u := 0) (d := 1) src e
  intro n y hn yo py h
  have de : 2^j*y = 8*(2^(j-3)*y) := by
    rw [← mul_assoc, show 8 * 2^(j-3) = 2^j from calc
      _ = 2^(3+(j-3)) := (pow_add 2 3 (j-3)).symm
      _ = _ := by rw [show 3+(j-3) = j by omega]]
  norm_num at h
  refine ⟨by omega, ?_⟩
  let t := n/8
  have nt : n = 8*t+7 := by unfold t; omega
  have pg : P (strip (9*t+8)) := by
    rw [show 9*t+8 = 2^(j-3)*y by omega, strip_pow, strip_odd yo]
    exact py
  rw [nt]
  exact transfer7 t pg

theorem seed_P_plus5 {k j s x : ℕ} (hj : 4 ≤ j)
    (src : Rich P (k-j) s) (e : 2^j*s+5 ≡ 9*x+0 [MOD 2^k]) :
    Rich P k x := by
  apply rich_lift (l := 2) (u := 5) (d := 0) src e
  intro n y hn yo py h
  have de : 2^j*y = 16*(2^(j-4)*y) := by
    rw [← mul_assoc, show 16 * 2^(j-4) = 2^j from calc
      _ = 2^(4+(j-4)) := (pow_add 2 4 (j-4)).symm
      _ = _ := by rw [show 4+(j-4) = j by omega]]
  norm_num at h
  refine ⟨by omega, ?_⟩
  let t := n/16
  have nt : n = 16*t+13 := by unfold t; omega
  have pg : P (strip (9*t+7)) := by
    rw [show 9*t+7 = 2^(j-4)*y by omega, strip_pow, strip_odd yo]
    exact py
  rw [nt]
  exact transfer13 t pg

theorem seed_P_minus5 {k j s x : ℕ} (hj : 4 ≤ j)
    (src : Rich P (k-j) s) (e : 2^j*s+0 ≡ 9*x+5 [MOD 2^k]) :
    Rich P k x := by
  apply rich_lift (l := 2) (u := 0) (d := 5) src e
  intro n y hn yo py h
  have de : 2^j*y = 16*(2^(j-4)*y) := by
    rw [← mul_assoc, show 16 * 2^(j-4) = 2^j from calc
      _ = 2^(4+(j-4)) := (pow_add 2 4 (j-4)).symm
      _ = _ := by rw [show 4+(j-4) = j by omega]]
  norm_num at h
  refine ⟨by omega, ?_⟩
  let t := n/16
  have nt : n = 16*t+3 := by unfold t; omega
  have pg : P (strip (9*t+2)) := by
    rw [show 9*t+2 = 2^(j-4)*y by omega, strip_pow, strip_odd yo]
    exact py
  rw [nt]
  exact transfer3 t (by omega) pg

theorem seed_N_plus1 {k j s x : ℕ} (hj : 1 ≤ j)
    (src : Rich P (k-j) s) (e : 2^j*s+1 ≡ 3*x+0 [MOD 2^k]) :
    Rich N k x := by
  apply rich_lift (l := 1) (u := 1) (d := 0) src e
  intro n y hn yo py h
  have de : 2^j*y = 2*(2^(j-1)*y) := by
    rw [← mul_assoc, show 2 * 2^(j-1) = 2^j from calc
      _ = 2^(1+(j-1)) := (pow_add 2 1 (j-1)).symm
      _ = _ := by rw [show 1+(j-1) = j by omega]]
  norm_num at h
  refine ⟨by omega, ?_⟩
  exact Cert.winL (by omega) (by rwa [lo_eq (k := j) (y := y) (by omega) yo])

theorem seed_N_minus1 {k j s x : ℕ} (hj : 1 ≤ j)
    (src : Rich P (k-j) s) (e : 2^j*s+0 ≡ 3*x+1 [MOD 2^k]) :
    Rich N k x := by
  apply rich_lift (l := 1) (u := 0) (d := 1) src e
  intro n y hn yo py h
  have de : 2^j*y = 2*(2^(j-1)*y) := by
    rw [← mul_assoc, show 2 * 2^(j-1) = 2^j from calc
      _ = 2^(1+(j-1)) := (pow_add 2 1 (j-1)).symm
      _ = _ := by rw [show 1+(j-1) = j by omega]]
  norm_num at h
  refine ⟨by omega, ?_⟩
  exact Cert.winR (by omega) (by rwa [hi_eq (k := j) (y := y) (by omega) yo])


theorem near_one_aux (a q L : ℕ) (odd : Odd q) :
    ∃ t, L < t ∧ P (2*(2^a*q*t)+1) := by
  induction a generalizing q with
  | zero =>
    have cq : Nat.Coprime 2 q :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp odd))
    have co := (show Nat.Coprime 2 9 by decide).mul_right cq
    have qp : 0 < q := by have := Nat.odd_iff.mp odd; omega
    let m := 9*q
    have mp : 0 < m := by unfold m; omega
    let j := m.totient * (m*L+2)
    have big : m*L+2 ≤ j := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr mp)
    have gt : j < 2^j := Nat.lt_two_pow_self
    have e : 2^j ≡ 1 [MOD m] := by
      unfold j
      rw [pow_mul]
      simpa using (Nat.ModEq.pow_totient co).pow (m*L+2)
    obtain ⟨w,h⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^j)).mp e.symm
    have hw : L < w := by
      by_contra! le
      have := Nat.mul_le_mul_left m le
      omega
    have pg : P (strip (9*(q*w)+1)) := by
      have ee : 9*(q*w)+1 = 2^j*1 := by
        rw [← mul_assoc 9 q w]
        change m*w+1 = 2^j*1
        omega
      rw [ee,strip_pow,strip_odd (by decide : 1%2 = 1)]
      exact .terminal
    refine ⟨4*w,by omega,?_⟩
    rw [show 2*(2^0*q*(4*w))+1 = 8*(q*w)+1 by ring]
    exact (transfer1 (q*w) (Nat.mul_pos qp (by omega)) pg).1
  | succ a ih =>
    obtain ⟨w,hw,hp⟩ := ih (9*q) ((show Odd 9 by decide).mul odd)
    let t := 2*(2^a*q*w)
    have qt : 0 < q := by have := Nat.odd_iff.mp odd; omega
    have ht : 0 < t := by unfold t; have hw0 : 0 < w := (by omega); positivity
    have pg : P (strip (9*t+1)) := by
      rw [show 9*t+1 = 2*(2^a*(9*q)*w)+1 by unfold t; ring, strip_odd (by omega)]
      exact hp
    refine ⟨4*w,by omega,?_⟩
    rw [show 2*(2^(a+1)*q*(4*w))+1 = 8*t+1 by unfold t; ring]
    exact (transfer1 t ht pg).1

-- For every modulus p, there are arbitrarily late losing and winning
-- positions in the very same odd-index class 0 modulo p.
theorem near_one (p L : ℕ) (hp : 0 < p) :
    ∃ i j, L < i ∧ L < j ∧ i ≡ j [MOD p] ∧ p ∣ i ∧ P (2*i+1) ∧ N (2*j+1) := by
  obtain ⟨a,q,oq,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 9*p ≠ 0)
  obtain ⟨w,hw,wp⟩ := near_one_aux a q L oq
  rw [← eq] at wp
  let t := 2*(p*w)
  have tw : w ≤ t := by unfold t; have := Nat.le_mul_of_pos_left w hp; omega
  have pg : P (strip (9*t+1)) := by
    rw [show 9*t+1 = 2*(9*p*w)+1 by unfold t; ring,strip_odd (by omega)]
    exact wp
  have r := transfer1 t (by omega) pg
  have di : p ∣ 4*t := ⟨8*w,by unfold t; ring⟩
  have dj : p ∣ 6*t := ⟨12*w,by unfold t; ring⟩
  refine ⟨4*t,6*t,by omega,by omega,(Nat.modEq_zero_iff_dvd.mpr di).trans
    (Nat.modEq_zero_iff_dvd.mpr dj).symm, di, ?_, ?_⟩
  · rw [show 2*(4*t)+1 = 8*t+1 by omega]; exact r.1
  · rw [show 2*(6*t)+1 = 12*t+1 by omega]; exact r.2

theorem no_eventual_period {B p : ℕ} (hp : 0 < p) :
    (¬ Tail (fun i => P (2*i+1)) B p) ∧ (¬ Tail (fun i => N (2*i+1)) B p) := by
  obtain ⟨i,j,hi,hj,eq,_,l,w⟩ := near_one p B hp
  exact ⟨fun h => separate w ((h i j hi.le hj.le eq).mp l),
         fun h => separate l ((h i j hi.le hj.le eq).mpr w)⟩

/-! Proof obligations for the finite certificates. A rank table may be
    partial. Each recorded proof must only use earlier recorded facts. -/
theorem retro_sound (A : Bool → ℕ → ℕ → Prop)
    (valid : ∀ b n h, A b n h →
      (b = false ∧ n = 1) ∨ (1 < n ∧
        ((b = true ∧ ∃ j < h, A false (lo n) j ∨ A false (hi n) j) ∨
         (b = false ∧ (∃ j < h, A true (lo n) j) ∧ (∃ j < h, A true (hi n) j))))) :
    ∀ h b n, A b n h → Cert b n := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro b n a
    rcases valid b n h a with ⟨rfl,rfl⟩|⟨hn,⟨rfl,j,hj,l|r⟩|⟨rfl,⟨j,hj,l⟩,k,hk,r⟩⟩
    · exact .terminal
    · exact .winL hn (ih j hj _ _ l)
    · exact .winR hn (ih j hj _ _ r)
    · exact .loss hn (ih j hj _ _ l) (ih k hk _ _ r)

def Rejection (k : ℕ) (H : ℕ → ℕ) (x : ℕ) :=
  Rich P k x ∨ Rich N k x ∨
    ∃ y i j a b : ℕ, y < 2^(2*k) ∧ 1 < y ∧ y ≡ x [MOD 2^k] ∧
      i < k ∧ j < k ∧ a%2 = 1 ∧ b%2 = 1 ∧
      3*y-1 = 2^i*a ∧ 3*y+1 = 2^j*b ∧
      H (a%2^k) < H (x%2^k) ∧ H (b%2^k) < H (x%2^k)

theorem raised_child {k i a : ℕ} (hi : i < k) (ha : a%2 = 1) (t : ℕ) :
    t ≤ strip (2^i*a+3*(2^(2*k)*t)) ∧
    strip (2^i*a+3*(2^(2*k)*t)) ≡ a [MOD 2^k] := by
  let c := 2^(2*k-i)
  have ce : 2^i*c = 2^(2*k) := by
    unfold c
    rw [← pow_add, show i+(2*k-i)=2*k by omega]
  have dc : 2^k ∣ c := Nat.pow_dvd_pow 2 (by omega)
  have ev : 2 ∣ c := Nat.pow_dvd_pow 2 (show 1 ≤ 2*k-i by omega)
  have aa : (a+c*(3*t))%2 = 1 := by
    have := dvd_mul_of_dvd_left ev (3*t)
    omega
  rw [show 2^i*a+3*(2^(2*k)*t) = 2^i*(a+c*(3*t)) by rw [← ce]; ring,
      strip_pow, strip_odd aa]
  have cm := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dc (3*t))
  have ct := Nat.le_mul_of_pos_left (3*t) (show 0 < c from Nat.two_pow_pos _)
  exact ⟨by omega,cm.add_left a⟩

-- S may include finitely many exceptional small states. Above B, each
-- included class must be included in full, with arbitrary triadic precision.
theorem sieve_sound (k h B : ℕ) (H : ℕ → ℕ)
    (check : ∀ x, x%2 = 1 → Rejection k H x) (S : ℕ → Prop)
    (period : ∀ x n, B ≤ x → B ≤ n → S x →
      n ≡ x [MOD 2^k] → n ≡ x [MOD 3^h] → S n)
    (safe : ∀ n, S n → n%2 = 1 ∧ D n ∧ (S (lo n) ∨ S (hi n))) :
    ∀ x, B ≤ x → ¬ S x := by
  suffices ∀ q x, H (x%2^k) = q → B ≤ x → ¬ S x from fun x => this _ x rfl
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro x eq hx sx
    rcases check x (safe x sx).1 with rp|rn|⟨y,i,j,a,b,hy,ly,yx,li,lj,ao,bo,ea,eb,da,db⟩
    · obtain ⟨n,hn,_,pn,nx,tx⟩ := rp h x B
      exact (safe n (period x n hx hn sx nx tx)).2.1.2 pn
    · obtain ⟨n,hn,_,wn,nx,tx⟩ := rn h x B
      exact (safe n (period x n hx hn sx nx tx)).2.1.1 wn
    · have co : (3^h).Coprime (2^(2*k)) :=
        ((show Nat.Coprime 3 2 by decide).pow_left h).pow_right _
      obtain ⟨t,ht,tx⟩ := solve_large (Nat.one_le_pow h 3 (by decide)) (Nat.two_pow_pos _) co y x B hy
      let n := 2^(2*k)*t+y
      have nt : B ≤ n := by
        have := Nat.le_mul_of_pos_left t (Nat.two_pow_pos (2*k))
        unfold n; omega
      have nx : n ≡ x [MOD 2^k] := by
        have d := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show k ≤ 2*k by omega)) t
        exact (by simpa [n] using (Nat.modEq_zero_iff_dvd.mpr d).add_right y :
          n ≡ y [MOD 2^k]).trans yx
      rcases (safe n (period x n hx nt sx nx tx)).2.2 with l|r
      · have la := raised_child li ao t
        rw [show lo n = strip (2^i*a+3*(2^(2*k)*t)) by unfold lo n; apply congrArg strip; omega] at l
        exact ih _ (da.trans_eq eq) _ (congrArg H la.2) (ht.trans la.1) l
      · have lb := raised_child lj bo t
        rw [show hi n = strip (2^j*b+3*(2^(2*k)*t)) by unfold hi n; apply congrArg strip; omega] at r
        exact ih _ (db.trans_eq eq) _ (congrArg H lb.2) (ht.trans lb.1) r
-- BEGIN generated by dyadic.py
set_option maxHeartbeats 4000000 in
private theorem cover_aux (i : ℕ) (hi : i < 128) :
    Rich P 8 (2*i+1) ∨ Rich N 8 (2*i+1) := by
  interval_cases i
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 1) (x := 1) (by decide) (seed_P_plus1 (k := 5) (j := 3) (s := 1) (x := 1) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 5) (s := 1) (x := 3) (by decide) (seed_P_plus1 (k := 3) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 7) (x := 5) (by decide) (seed_P_minus1 (k := 7) (j := 6) (s := 1) (x := 7) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 6) (s := 1) (x := 7) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 13) (x := 9) (by decide) (seed_P_plus5 (k := 7) (j := 4) (s := 7) (x := 13) (by decide) (seed_P_minus1 (k := 3) (j := 3) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 5) (s := 1) (x := 11) (by decide) (seed_P_plus1 (k := 3) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 4) (s := 7) (x := 13) (by decide) (seed_P_minus1 (k := 4) (j := 4) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 17) (x := 15) (by decide) (seed_P_plus1 (k := 5) (j := 3) (s := 3) (x := 17) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 19) (x := 17) (by decide) (seed_P_minus5 (k := 5) (j := 4) (s := 1) (x := 19) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 3) (s := 7) (x := 19) (by decide) (seed_P_minus1 (k := 5) (j := 5) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 31) (x := 21) (by decide) (seed_P_minus1 (k := 7) (j := 3) (s := 3) (x := 31) (by decide) (seed_P_minus5 (k := 4) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 4) (s := 13) (x := 23) (by decide) (seed_P_plus5 (k := 4) (j := 4) (s := 0) (x := 13) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 5) (s := 7) (x := 25) (by decide) (seed_P_minus1 (k := 3) (j := 3) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_minus1 (k := 8) (j := 1) (s := 41) (x := 27) (by decide) (seed_P_plus1 (k := 7) (j := 4) (s := 7) (x := 41) (by decide) (seed_P_minus1 (k := 3) (j := 3) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 8) (s := 0) (x := 29) (by decide) rich_base (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 3) (x := 31) (by decide) (seed_P_minus5 (k := 5) (j := 5) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 49) (x := 33) (by decide) (seed_P_plus1 (k := 7) (j := 3) (s := 7) (x := 49) (by decide) (seed_P_minus1 (k := 4) (j := 4) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 6) (s := 1) (x := 35) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 55) (x := 37) (by decide) (seed_P_minus1 (k := 7) (j := 4) (s := 7) (x := 55) (by decide) (seed_P_minus1 (k := 3) (j := 3) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 5) (s := 3) (x := 39) (by decide) (seed_P_minus5 (k := 3) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 4) (s := 7) (x := 41) (by decide) (seed_P_minus1 (k := 4) (j := 4) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 7) (s := 1) (x := 43) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 4) (s := 9) (x := 45) (by decide) (seed_P_plus1 (k := 4) (j := 4) (s := 0) (x := 9) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 2) (s := 35) (x := 47) (by decide) (seed_P_minus5 (k := 6) (j := 6) (s := 0) (x := 35) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 23) (x := 49) (by decide) (seed_P_minus1 (k := 5) (j := 4) (s := 1) (x := 23) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 4) (s := 13) (x := 51) (by decide) (seed_P_plus5 (k := 4) (j := 4) (s := 0) (x := 13) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 79) (x := 53) (by decide) (seed_P_minus1 (k := 7) (j := 3) (s := 9) (x := 79) (by decide) (seed_P_plus1 (k := 4) (j := 4) (s := 0) (x := 9) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 4) (s := 15) (x := 55) (by decide) (seed_P_minus1 (k := 4) (j := 3) (s := 1) (x := 15) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 8) (s := 0) (x := 57) (by decide) rich_base (by decide))
  · exact .inr (seed_N_minus1 (k := 8) (j := 1) (s := 89) (x := 59) (by decide) (seed_P_plus1 (k := 7) (j := 5) (s := 1) (x := 89) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 5) (s := 1) (x := 61) (by decide) (seed_P_plus1 (k := 3) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 7) (x := 63) (by decide) (seed_P_minus1 (k := 5) (j := 5) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 9) (x := 65) (by decide) (seed_P_plus1 (k := 5) (j := 4) (s := 1) (x := 9) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 5) (s := 3) (x := 67) (by decide) (seed_P_minus5 (k := 3) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 103) (x := 69) (by decide) (seed_P_minus1 (k := 7) (j := 5) (s := 1) (x := 103) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 7) (s := 1) (x := 71) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 4) (s := 9) (x := 73) (by decide) (seed_P_plus1 (k := 4) (j := 4) (s := 0) (x := 9) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 5) (s := 7) (x := 75) (by decide) (seed_P_minus1 (k := 3) (j := 3) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 115) (x := 77) (by decide) (seed_P_minus5 (k := 7) (j := 4) (s := 1) (x := 115) (by decide) (seed_P_plus1 (k := 3) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 25) (x := 79) (by decide) (seed_P_plus1 (k := 5) (j := 5) (s := 0) (x := 25) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 121) (x := 81) (by decide) (seed_P_plus1 (k := 7) (j := 6) (s := 1) (x := 121) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 4) (s := 15) (x := 83) (by decide) (seed_P_minus1 (k := 4) (j := 3) (s := 1) (x := 15) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 127) (x := 85) (by decide) (seed_P_minus1 (k := 7) (j := 3) (s := 15) (x := 127) (by decide) (seed_P_minus1 (k := 4) (j := 3) (s := 1) (x := 15) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 4) (s := 1) (x := 87) (by decide) (seed_P_plus1 (k := 4) (j := 3) (s := 1) (x := 1) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 5) (s := 1) (x := 89) (by decide) (seed_P_plus1 (k := 3) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 4) (s := 1) (x := 91) (by decide) (seed_P_plus1 (k := 4) (j := 3) (s := 1) (x := 1) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 6) (s := 1) (x := 93) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 2) (s := 7) (x := 95) (by decide) (seed_P_minus1 (k := 6) (j := 6) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 13) (x := 97) (by decide) (seed_P_plus5 (k := 5) (j := 4) (s := 1) (x := 13) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 7) (s := 1) (x := 99) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 23) (x := 101) (by decide) (seed_P_minus1 (k := 7) (j := 4) (s := 5) (x := 23) (by decide) (seed_P_plus5 (k := 3) (j := 4) (s := 0) (x := 5) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 5) (s := 5) (x := 103) (by decide) (seed_P_plus5 (k := 3) (j := 4) (s := 0) (x := 5) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 29) (x := 105) (by decide) (seed_P_plus5 (k := 7) (j := 7) (s := 0) (x := 29) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 6) (s := 1) (x := 107) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 4) (s := 13) (x := 109) (by decide) (seed_P_plus5 (k := 4) (j := 4) (s := 0) (x := 13) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 29) (x := 111) (by decide) (seed_P_plus5 (k := 5) (j := 5) (s := 0) (x := 29) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 31) (x := 113) (by decide) (seed_P_minus1 (k := 5) (j := 3) (s := 3) (x := 31) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 4) (s := 1) (x := 115) (by decide) (seed_P_plus1 (k := 4) (j := 3) (s := 1) (x := 1) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inr (seed_N_minus1 (k := 8) (j := 5) (s := 3) (x := 117) (by decide) (seed_P_minus5 (k := 3) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 4) (s := 3) (x := 119) (by decide) (seed_P_minus5 (k := 4) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 6) (s := 1) (x := 121) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 4) (s := 7) (x := 123) (by decide) (seed_P_minus1 (k := 4) (j := 4) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 5) (s := 3) (x := 125) (by decide) (seed_P_minus5 (k := 3) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 15) (x := 127) (by decide) (seed_P_minus1 (k := 5) (j := 3) (s := 1) (x := 15) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 17) (x := 129) (by decide) (seed_P_plus1 (k := 5) (j := 3) (s := 3) (x := 17) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 5) (s := 5) (x := 131) (by decide) (seed_P_plus5 (k := 3) (j := 4) (s := 0) (x := 5) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 71) (x := 133) (by decide) (seed_P_minus1 (k := 7) (j := 7) (s := 0) (x := 71) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 6) (s := 3) (x := 135) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 4) (s := 13) (x := 137) (by decide) (seed_P_plus5 (k := 4) (j := 4) (s := 0) (x := 13) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 5) (s := 5) (x := 139) (by decide) (seed_P_plus5 (k := 3) (j := 4) (s := 0) (x := 5) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 4) (s := 15) (x := 141) (by decide) (seed_P_minus1 (k := 4) (j := 3) (s := 1) (x := 15) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 1) (x := 143) (by decide) (seed_P_plus1 (k := 5) (j := 3) (s := 1) (x := 1) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 3) (x := 145) (by decide) (seed_P_minus5 (k := 5) (j := 5) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 4) (s := 3) (x := 147) (by decide) (seed_P_minus5 (k := 4) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_minus1 (k := 8) (j := 6) (s := 3) (x := 149) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 2) (s := 49) (x := 151) (by decide) (seed_P_plus1 (k := 6) (j := 3) (s := 7) (x := 49) (by decide) (seed_P_minus1 (k := 3) (j := 3) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 5) (s := 3) (x := 153) (by decide) (seed_P_minus5 (k := 3) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 4) (s := 13) (x := 155) (by decide) (seed_P_plus5 (k := 4) (j := 4) (s := 0) (x := 13) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 7) (s := 1) (x := 157) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 19) (x := 159) (by decide) (seed_P_minus5 (k := 5) (j := 4) (s := 1) (x := 19) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 113) (x := 161) (by decide) (seed_P_plus1 (k := 7) (j := 3) (s := 15) (x := 113) (by decide) (seed_P_minus1 (k := 4) (j := 3) (s := 1) (x := 15) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 6) (s := 3) (x := 163) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 119) (x := 165) (by decide) (seed_P_minus1 (k := 7) (j := 4) (s := 3) (x := 119) (by decide) (seed_P_minus5 (k := 3) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 5) (s := 7) (x := 167) (by decide) (seed_P_minus1 (k := 3) (j := 3) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 4) (s := 15) (x := 169) (by decide) (seed_P_minus1 (k := 4) (j := 3) (s := 1) (x := 15) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 8) (s := 0) (x := 171) (by decide) rich_base (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 4) (s := 1) (x := 173) (by decide) (seed_P_plus1 (k := 4) (j := 3) (s := 1) (x := 1) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 2) (s := 3) (x := 175) (by decide) (seed_P_minus5 (k := 6) (j := 5) (s := 1) (x := 3) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 7) (x := 177) (by decide) (seed_P_minus1 (k := 5) (j := 5) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 3) (s := 3) (x := 179) (by decide) (seed_P_minus5 (k := 5) (j := 5) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 15) (x := 181) (by decide) (seed_P_minus1 (k := 7) (j := 3) (s := 1) (x := 15) (by decide) (seed_P_plus1 (k := 4) (j := 3) (s := 1) (x := 1) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 4) (s := 7) (x := 183) (by decide) (seed_P_minus1 (k := 4) (j := 4) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 7) (s := 1) (x := 185) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 4) (s := 3) (x := 187) (by decide) (seed_P_minus5 (k := 4) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 5) (s := 5) (x := 189) (by decide) (seed_P_plus5 (k := 3) (j := 4) (s := 0) (x := 5) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 23) (x := 191) (by decide) (seed_P_minus1 (k := 5) (j := 4) (s := 1) (x := 23) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 25) (x := 193) (by decide) (seed_P_plus1 (k := 5) (j := 5) (s := 0) (x := 25) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 5) (s := 7) (x := 195) (by decide) (seed_P_minus1 (k := 3) (j := 3) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 39) (x := 197) (by decide) (seed_P_minus1 (k := 7) (j := 5) (s := 3) (x := 39) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 8) (s := 0) (x := 199) (by decide) rich_base (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 4) (s := 1) (x := 201) (by decide) (seed_P_plus1 (k := 4) (j := 3) (s := 1) (x := 1) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 5) (s := 3) (x := 203) (by decide) (seed_P_minus5 (k := 3) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 4) (s := 3) (x := 205) (by decide) (seed_P_minus5 (k := 4) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 9) (x := 207) (by decide) (seed_P_plus1 (k := 5) (j := 4) (s := 1) (x := 9) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 57) (x := 209) (by decide) (seed_P_plus1 (k := 7) (j := 7) (s := 0) (x := 57) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 4) (s := 7) (x := 211) (by decide) (seed_P_minus1 (k := 4) (j := 4) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 63) (x := 213) (by decide) (seed_P_minus1 (k := 7) (j := 3) (s := 7) (x := 63) (by decide) (seed_P_minus1 (k := 4) (j := 4) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 4) (s := 9) (x := 215) (by decide) (seed_P_plus1 (k := 4) (j := 4) (s := 0) (x := 9) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 5) (s := 5) (x := 217) (by decide) (seed_P_plus5 (k := 3) (j := 4) (s := 0) (x := 5) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 4) (s := 9) (x := 219) (by decide) (seed_P_plus1 (k := 4) (j := 4) (s := 0) (x := 9) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 6) (s := 3) (x := 221) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 2) (s := 39) (x := 223) (by decide) (seed_P_minus1 (k := 6) (j := 5) (s := 1) (x := 39) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 29) (x := 225) (by decide) (seed_P_plus5 (k := 5) (j := 5) (s := 0) (x := 29) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 8) (s := 0) (x := 227) (by decide) rich_base (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 87) (x := 229) (by decide) (seed_P_minus1 (k := 7) (j := 4) (s := 1) (x := 87) (by decide) (seed_P_plus1 (k := 3) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 5) (s := 1) (x := 231) (by decide) (seed_P_plus1 (k := 3) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 4) (s := 3) (x := 233) (by decide) (seed_P_minus5 (k := 4) (j := 4) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 6) (s := 3) (x := 235) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 99) (x := 237) (by decide) (seed_P_minus5 (k := 7) (j := 7) (s := 0) (x := 99) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 13) (x := 239) (by decide) (seed_P_plus5 (k := 5) (j := 4) (s := 1) (x := 13) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 3) (s := 15) (x := 241) (by decide) (seed_P_minus1 (k := 5) (j := 3) (s := 1) (x := 15) (by decide) (seed_P_plus1 (k := 2) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_minus5 (k := 8) (j := 4) (s := 9) (x := 243) (by decide) (seed_P_plus1 (k := 4) (j := 4) (s := 0) (x := 9) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 1) (s := 111) (x := 245) (by decide) (seed_P_minus1 (k := 7) (j := 3) (s := 13) (x := 111) (by decide) (seed_P_plus5 (k := 4) (j := 4) (s := 0) (x := 13) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 2) (s := 57) (x := 247) (by decide) (seed_P_plus1 (k := 6) (j := 6) (s := 0) (x := 57) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_plus1 (k := 8) (j := 6) (s := 3) (x := 249) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide))
  · exact .inr (seed_N_plus1 (k := 8) (j := 4) (s := 15) (x := 251) (by decide) (seed_P_minus1 (k := 4) (j := 3) (s := 1) (x := 15) (by decide) (seed_P_plus1 (k := 1) (j := 3) (s := 0) (x := 1) (by decide) rich_base (by decide)) (by decide)) (by decide))
  · exact .inl (seed_P_plus5 (k := 8) (j := 5) (s := 7) (x := 253) (by decide) (seed_P_minus1 (k := 3) (j := 3) (s := 0) (x := 7) (by decide) rich_base (by decide)) (by decide))
  · exact .inl (seed_P_minus1 (k := 8) (j := 3) (s := 31) (x := 255) (by decide) (seed_P_minus1 (k := 5) (j := 3) (s := 3) (x := 31) (by decide) (seed_P_minus1 (k := 2) (j := 3) (s := 0) (x := 3) (by decide) rich_base (by decide)) (by decide)) (by decide))
-- END generated by dyadic.py

theorem cover_256 (x : ℕ) (hx : x%2=1) : Rich P 8 x ∨ Rich N 8 x := by
  have transport (F : ℕ → Prop) (h : Rich F 8 (2*(x%256/2)+1)) : Rich F 8 x := by
    intro b z L
    obtain ⟨n,hn,no,nf,nx,nz⟩ := h b z L
    exact ⟨n,hn,no,nf,nx.trans (by unfold Nat.ModEq; norm_num; omega),nz⟩
  exact (cover_aux (x%256/2) (by omega)).imp (transport P) (transport N)

theorem no_draw_class_256 (x b z L : ℕ) (hx : x%2=1) :
    ∃ n, L ≤ n ∧ n%2=1 ∧ ¬ D n ∧ n ≡ x [MOD 256] ∧ n ≡ z [MOD 3^b] := by
  rcases cover_256 x hx with g|g
  · obtain ⟨n,hn,no,np,nx,nz⟩ := g b z L
    exact ⟨n,hn,no,fun d => d.2 np,nx,nz⟩
  · obtain ⟨n,hn,no,nn,nx,nz⟩ := g b z L
    exact ⟨n,hn,no,fun d => d.1 nn,nx,nz⟩

theorem strip_info {x : ℕ} (hx : 0 < x) : strip x ≤ x ∧ strip x%2 = 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x%2=1
    · rw [strip_odd e]
      exact ⟨le_rfl,e⟩
    have h := ih (x/2) (by omega) (by omega)
    rw [strip, if_pos (by omega)]
    exact ⟨h.1.trans (by omega), h.2⟩

def E (x : ℕ) := if x%4=1 then (3*x-1)/2 else (3*x+1)/2

theorem expansion_pair {x : ℕ} (hx : 1 < x) (xo : x%2=1) :
    x < E x ∧ 2*E x ≤ 3*x+1 ∧ ∃ c, Pair x (E x) c ∧ c < x ∧ c%2=1 := by
  by_cases h : x%4=1
  · rw [E,if_pos h]
    have s := strip_info (show 0 < (3*x+1)/4 by omega)
    refine ⟨by omega,by omega,strip ((3*x+1)/4),⟨hx,.inl ⟨?_,?_⟩⟩,by omega,s.2⟩
    · apply lo_eq (k := 1) <;> norm_num <;> omega
    · apply strip_eq (k := 2); norm_num; omega
  · rw [E,if_neg h]
    have s := strip_info (show 0 < (3*x-1)/4 by omega)
    refine ⟨by omega,by omega,strip ((3*x-1)/4),⟨hx,.inr ⟨?_,?_⟩⟩,by omega,s.2⟩
    · apply strip_eq (k := 2); norm_num; omega
    · apply hi_eq (k := 1) <;> norm_num <;> omega

def First (m : ℕ) := m%2=1 ∧ D m ∧ ∀ n, n < m → n%2=1 → ¬D n
def Drop (x : ℕ) := x%32=9 ∨ x%32=23 ∨ x%128=51 ∨ x%128=77

theorem first_expands {m : ℕ} (f : First m) :
    1 < m ∧ m < E m ∧ 2*E m ≤ 3*m+1 ∧ D (E m) := by
  obtain ⟨mo,md,small⟩ := f
  have hm : 1 < m := by
    by_contra h
    have em : m=1 := by omega
    subst m
    exact md.2 .terminal
  obtain ⟨ex,eb,c,p,ltc,co⟩ := expansion_pair hm mo
  have nc : N c := by
    by_contra h
    exact small c ltc co ⟨h,fun pc => md.1 ((win p).2 (.inr pc))⟩
  exact ⟨hm,ex,eb,fun e => md.2 ((lose p).2 ⟨e,nc⟩),
    fun e => md.1 ((win p).2 (.inl e))⟩

theorem exclude_drop {m x : ℕ} (f : First m) (bound : 2*x ≤ 3*m+1)
    (dx : D x) : ¬ Drop x := by
  have hm := (first_expands f).1
  rcases f with ⟨_,_,small⟩
  rintro (e|e|e|e)
  · have g := (reduce_plus9 (x/32)).draws
    rw [show 32*(x/32)+9 = x by omega] at g
    exact small _ (by omega : 18*(x/32)+5 < m) (by omega) (g.mp dx)
  · have g := (reduce_minus9 (x/32+1) (by omega)).draws
    rw [show 32*(x/32+1)-9 = x by omega] at g
    exact small _ (by omega : 18*(x/32+1)-5 < m) (by omega) (g.mp dx)
  · have g := (reduce_plus51 (x/128)).draws
    rw [show 128*(x/128)+51 = x by omega] at g
    exact small _ (by omega : 72*(x/128)+29 < m) (by omega) (g.mp dx)
  · have g := (reduce_minus51 (x/128+1) (by omega)).draws
    rw [show 128*(x/128+1)-51 = x by omega] at g
    exact small _ (by omega : 72*(x/128+1)-29 < m) (by omega) (g.mp dx)

theorem least_barrier {m : ℕ} (f : First m) :
    ¬ Drop m ∧ ¬ Drop (E m) ∧ m%36 ≠ 1 ∧ m%36 ≠ 35 := by
  obtain ⟨hm,_,eb,ed⟩ := first_expands f
  refine ⟨exclude_drop f (by omega) f.2.1, exclude_drop f eb ed, ?_, ?_⟩
  · intro h
    have g := (reduce_plus1 (m/36) (by omega)).draws
    rw [show 36*(m/36)+1 = m by omega] at g
    exact f.2.2 _ (by omega : 32*(m/36)+1 < m) (by omega) (g.mpr f.2.1)
  · intro h
    have g := (reduce_minus1 (m/36+1) (by omega)).draws
    rw [show 36*(m/36+1)-1 = m by omega] at g
    exact f.2.2 _ (by omega : 32*(m/36+1)-1 < m) (by omega) (g.mpr f.2.1)

def dropTest (x : ℕ) : Bool :=
  x%32==9 || x%32==23 || x%128==51 || x%128==77

def banned (x : ℕ) : Bool :=
  dropTest x || dropTest (E x) || x%36==1 || x%36==35

theorem first_not_banned {m : ℕ} (f : First m) : banned m = false := by
  have ⟨a,b,c,d⟩ := least_barrier f
  unfold Drop at a b
  simp [banned,dropTest]
  omega

theorem banned_period (x : ℕ) : banned (x+2304) = banned x := by
  have e : E (x+2304) = E x+3456 ∨ x = 0 := by
    unfold E
    split_ifs <;> omega
  rcases e with h|rfl
  · unfold banned dropTest
    rw [h]
    rw [show (x+2304)%32=x%32 by omega,show (x+2304)%128=x%128 by omega,
      show (E x+3456)%32=E x%32 by omega, show (E x+3456)%128=E x%128 by omega,
      show (x+2304)%36=x%36 by omega]
  · decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem banned_count :
    ((List.range 1152).filter (fun i => banned (2*i+1))).length = 416 := by
  decide +kernel

end Three

#print axioms Three.separate
#print axioms Three.draw_equation
#print axioms Three.trap_sound
#print axioms Three.retro_sound
#print axioms Three.reduce_plus1
#print axioms Three.reduce_minus1
#print axioms Three.reduce_plus9
#print axioms Three.reduce_minus9
#print axioms Three.reduce_plus51
#print axioms Three.reduce_minus51
#print axioms Three.periodic_draw_tail
#print axioms Three.no_eventual_period
#print axioms Three.near_one
#print axioms Three.powers_dense
#print axioms Three.rich_base
#print axioms Three.rich_lift
#print axioms Three.seed_P_plus1
#print axioms Three.seed_P_minus1
#print axioms Three.seed_P_plus5
#print axioms Three.seed_P_minus5
#print axioms Three.seed_N_plus1
#print axioms Three.seed_N_minus1
#print axioms Three.sieve_sound
#print axioms Three.no_draw_class_256
#print axioms Three.first_expands
#print axioms Three.first_not_banned
#print axioms Three.banned_period
#print axioms Three.banned_count
