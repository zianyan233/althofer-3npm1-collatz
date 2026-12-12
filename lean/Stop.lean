import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Stopping in the stochastic ± Collatz chain
The elementary chain definitions, basic identities and harmonic limit argument
are adapted from the sibling branch w1_lyapunov/Obstruction.lean.
-/
namespace Stopped

def strip (n : ℕ) : ℕ :=
  if h : 0 < n ∧ n % 2 = 0 then strip (n / 2) else n
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

def minus (n : ℕ) := strip (3*n - 1)
def plus (n : ℕ) := strip (3*n + 1)

/-- The expectation over the two independent, equally likely subtrees. -/
noncomputable def avg (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => f n
  | m + 1, n => (avg f m (minus n) + avg f m (plus n)) / 2

lemma strip_odd {n : ℕ} (h : n % 2 = 1) : strip n = n := by
  rw [strip]
  simp [h]

lemma strip_twice {n : ℕ} (h : 0 < n) : strip (2*n) = strip n := by
  rw [strip, dif_pos (by omega : 0 < 2*n ∧ 2*n % 2 = 0)]
  congr 1
  omega

lemma split {u : ℕ} (hu : u % 2 = 0) :
    minus (1 + 4*u) = 1 + 6*u ∧ plus (1 + 4*u) = 1 + 3*u := by
  constructor
  · unfold minus
    rw [show 3*(1+4*u)-1 = 2*(1+6*u) by omega, strip_twice (by omega), strip_odd (by omega)]
  · unfold plus
    rw [show 3*(1+4*u)+1 = 2*(2*(1+3*u)) by omega,
        strip_twice (by omega), strip_twice (by omega), strip_odd (by omega)]

open Filter Topology

lemma strip_properties (n : ℕ) (hn : 0 < n) : strip n % 2 = 1 ∧ strip n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [strip, dif_pos ⟨hn, he⟩]
      have hdiv := ih (n/2) (Nat.div_lt_self hn (by decide)) (by omega)
      exact ⟨hdiv.1, hdiv.2.trans (Nat.div_le_self ..)⟩
    · rw [strip_odd ho]
      exact ⟨ho, le_rfl⟩

lemma next_odd {n : ℕ} (hn : n % 2 = 1) : minus n % 2 = 1 ∧ plus n % 2 = 1 :=
  ⟨(strip_properties _ (by omega : 0 < 3*n-1)).1, (strip_properties _ (by omega : 0 < 3*n+1)).1⟩

lemma absorbing : minus 1 = 1 ∧ plus 1 = 1 := by
  simpa using split (u := 0) (by decide)

lemma descent {n : ℕ} (hn : n % 2 = 1) (hne : n ≠ 1) :
    minus n < n ∨ plus n < n := by
  have aux (y : ℕ) (hy : 0 < y) (hm : y % 4 = 0) (hb : y < 4*n) : strip y < n := by
    have he : y = 2*(2*(y/4)) := by omega
    conv => lhs; arg 1; rw [he]
    rw [strip_twice (by omega), strip_twice (by omega)]
    exact lt_of_le_of_lt (strip_properties _ (by omega)).2 (by omega)
  by_cases h : (3*n-1) % 4 = 0
  · exact Or.inl (aux _ (by omega) h (by omega))
  · exact Or.inr (aux (3*n+1) (by omega) (by omega) (by omega))

def outside (n : ℕ) : ℝ := if n = 1 then 0 else 1

lemma at_one (m : ℕ) : avg outside m 1 = 0 := by
  induction m with
  | zero => simp [avg, outside]
  | succ m ih => rw [avg, absorbing.1, absorbing.2, ih]; norm_num

lemma bounds (m n : ℕ) : 0 ≤ avg outside m n ∧ avg outside m n ≤ 1 := by
  induction m generalizing n with
  | zero => rw [avg]; unfold outside; split <;> norm_num
  | succ m ih => rw [avg]; constructor <;> linarith [ih (minus n), ih (plus n)]

lemma decreasing (n : ℕ) : Antitone (fun m => avg outside m n) := by
  apply antitone_nat_of_succ_le
  intro m
  induction m generalizing n with
  | zero =>
    by_cases h : n = 1
    · rw [h, at_one, at_one]
    · change avg outside 1 n ≤ outside n
      rw [outside, if_neg h]
      exact (bounds 1 n).2
  | succ m ih =>
    change avg outside (m+2) n ≤ avg outside (m+1) n
    conv => lhs; rw [avg]
    conv => rhs; rw [avg]
    linarith [ih (minus n), ih (plus n)]

noncomputable def escape (n : ℕ) := ⨅ t, avg outside t n

lemma survival_limit (n : ℕ) : Tendsto (fun t => avg outside t n) atTop (𝓝 (escape n)) := by
  apply tendsto_atTop_ciInf (decreasing n)
  exact ⟨0, by rintro _ ⟨t, rfl⟩; exact (bounds t n).1⟩

lemma escape_bounds (n : ℕ) : 0 ≤ escape n ∧ escape n ≤ 1 :=
  ⟨ge_of_tendsto (survival_limit n) (Eventually.of_forall (fun t => (bounds t n).1)),
   le_of_tendsto (survival_limit n) (Eventually.of_forall (fun t => (bounds t n).2))⟩

lemma escape_one : escape 1 = 0 := by simp [escape, at_one]

lemma harmonic (n : ℕ) : escape n = (escape (minus n) + escape (plus n))/2 := by
  have h := (tendsto_add_atTop_iff_nat 1).mpr (survival_limit n)
  exact tendsto_nhds_unique h (((survival_limit (minus n)).add
    (survival_limit (plus n))).div_const 2)

/-- A shell with an explicit cofactor. For a positive odd u the index is exact. -/
def shell (k u : ℕ) := 1 + 2^k*u

lemma deep (j u : ℕ) :
    minus (shell (j+3) u) = shell (j+2) (3*u) ∧
    plus (shell (j+3) u) = shell (j+1) (3*u) := by
  have he : 2^(j+1)*u % 2 = 0 := by rw [pow_succ', mul_assoc, Nat.mul_mod_right]
  unfold shell
  rw [show 2^(j+3)*u = 4*(2^(j+1)*u) by ring, (split he).1, (split he).2]
  constructor <;> ring

lemma boundary (u : ℕ) :
    minus (1+4*u) = 1+6*u ∧ plus (1+4*u) = strip (1+3*u) := by
  unfold minus plus
  rw [show 3*(1+4*u)-1 = 2*(1+6*u) by omega,
      show 3*(1+4*u)+1 = 2*(2*(1+3*u)) by omega,
      strip_twice (by omega), strip_odd (by omega),
      strip_twice (by omega), strip_twice (by omega)]
  exact ⟨rfl, rfl⟩

/-- First hit of depth 1 or 2, with the remaining budget as a recursion argument. -/
noncomputable def early (V : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => V n
  | m+1, n => if n % 8 = 1 then
      (early V m (minus n) + early V m (plus n))/2 else V n

/-- Mean number of steps from depth j+2 to the first depth at most two. -/
noncomputable def duration (j : ℕ) : ℝ :=
  2/3*j + 2/9*(1-(-1/2:ℝ)^j)

def disp (n : ℕ) : ℕ := n-1
noncomputable def logD (n : ℕ) : ℝ := Real.log (disp n)
noncomputable def gain : ℝ := Real.log 3 - 3/2 * Real.log 2

lemma gain_pos : 0 < gain := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2^3)
    (by norm_num : (2:ℝ)^3 < 3^2)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  unfold gain
  linarith

lemma log_shell (k u : ℕ) (hu : 0 < u) :
    logD (shell k u) = k * Real.log 2 + Real.log u := by
  unfold logD disp shell
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

lemma mod_deep (j u : ℕ) : shell (j+3) u % 8 = 1 := by
  unfold shell
  rw [pow_add, mul_comm (2^j), mul_assoc, show 2^3 = 8 by decide, Nat.add_mul_mod_self_left]

lemma mod_two {u : ℕ} (hu : u%2 = 1) : shell 2 u % 8 ≠ 1 := by
  unfold shell
  norm_num
  omega

lemma mod_one {u : ℕ} (hu : u%2 = 1) : shell 1 u % 8 ≠ 1 := by
  unfold shell
  norm_num
  omega

theorem exact_early_log (j m u : ℕ) (hu : u % 2 = 1) (hm : j ≤ m) :
    early logD m (shell (j+2) u) =
      logD (shell (j+2) u) + duration j * gain := by
  induction j using Nat.twoStepInduction generalizing m u with
  | zero =>
    cases m <;> simp [early, mod_two hu, duration]
  | one =>
    obtain ⟨m,rfl⟩ : ∃ i, m = i+1 := ⟨m-1, by omega⟩
    have hv : 3*u % 2 = 1 := by omega
    rw [early, if_pos (mod_deep 0 u), (deep 0 u).1, (deep 0 u).2]
    have h1 : early logD m (shell 1 (3*u)) = logD (shell 1 (3*u)) := by
      cases m <;> simp [early, mod_one hv]
    have h2 : early logD m (shell 2 (3*u)) = logD (shell 2 (3*u)) := by
      cases m <;> simp [early, mod_two hv]
    rw [h1, h2, log_shell _ _ (by omega), log_shell _ _ (by omega),
        log_shell _ _ (by omega)]
    push_cast
    have hpos : 0 < u := by omega
    rw [Real.log_mul (by norm_num) (by positivity)]
    unfold gain duration
    norm_num
    ring
  | more j ih ih' =>
    obtain ⟨m,rfl⟩ : ∃ i, m = i+1 := ⟨m-1, by omega⟩
    rw [early, if_pos (mod_deep (j+1) u), (deep (j+1) u).1, (deep (j+1) u).2,
      ih' m (3*u) (by omega) (by omega), ih m (3*u) (by omega) (by omega),
      log_shell _ _ (by omega), log_shell _ _ (by omega), log_shell _ _ (by omega)]
    push_cast
    have hpos : 0 < u := by omega
    rw [Real.log_mul (by norm_num) (by positivity)]
    unfold gain duration
    push_cast
    ring

#print axioms exact_early_log
#print axioms gain_pos

/-! ## The full exit with absorption counted as termination
For V 1 = 0 this convention computes the contribution of actual exits.
An unfinished path at the horizon contributes zero.
-/

def done (n : ℕ) := n = 1 ∨ n % 4 = 3
instance (x : ℕ) : Decidable (done x) := by unfold done; infer_instance

noncomputable def pay (V : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if done n then V n else 0
  | t+1, n => if done n then V n else (pay V t (minus n) + pay V t (plus n))/2

noncomputable def ret (V : ℕ → ℝ) (t n : ℕ) : ℝ :=
  (pay V t (minus n) + pay V t (plus n))/2

lemma pay_done (V : ℕ → ℝ) (t n : ℕ) (h : done n) : pay V t n = V n := by
  cases t <;> simp [pay,h]

lemma pay_pos {V : ℕ → ℝ} (hv : ∀ n, 0 ≤ V n) (m n : ℕ) : 0 ≤ pay V m n := by
  induction m generalizing n with
  | zero => simp only [pay]; split <;> simp [hv]
  | succ m ih =>
    rw [pay]
    split
    · exact hv _
    · exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

lemma pay_mono {V : ℕ → ℝ} (hv : ∀ n, 0 ≤ V n) (n : ℕ) :
    Monotone (fun m => pay V m n) := by
  apply monotone_nat_of_le_succ
  intro m
  induction m generalizing n with
  | zero =>
    by_cases h : done n
    · simp [pay_done _ _ _ h]
    · change pay V 0 n ≤ pay V 1 n
      rw [pay, if_neg h]
      exact pay_pos hv _ _
  | succ m ih =>
    by_cases h : done n
    · simp [pay_done _ _ _ h]
    · change pay V (m+1) n ≤ pay V (m+2) n
      conv => lhs; rw [pay, if_neg h]
      conv => rhs; rw [pay, if_neg h]
      linarith [ih (minus n), ih (plus n)]

lemma not_done_deep (j u : ℕ) (hu : 0 < u) : ¬ done (shell (j+3) u) := by
  have h := mod_deep j u
  have he : 1 < shell (j+3) u := by unfold shell; exact lt_add_of_pos_right _ (by positivity)
  unfold done
  omega

lemma pay_deep (V : ℕ → ℝ) (j m u : ℕ) (hu : 0 < u) :
    pay V (m+1) (shell (j+3) u) =
    (pay V m (shell (j+2) (3*u)) + pay V m (shell (j+1) (3*u)))/2 := by
  rw [pay, if_neg (not_done_deep j u hu), (deep j u).1, (deep j u).2]

lemma half_exit (V : ℕ → ℝ) (m u : ℕ) (hu : u%2 = 1) :
    pay V (m+1) (shell 2 u) =
    (V (1+6*u) + pay V m (strip (1+3*u)))/2 := by
  have hd : ¬ done (shell 2 u) := by unfold done shell; norm_num; omega
  rw [pay, if_neg hd]
  change (pay V m (minus (1+4*u)) + pay V m (plus (1+4*u)))/2 = _
  rw [(boundary u).1, (boundary u).2, pay_done V m _ (by unfold done; omega)]

noncomputable def mass (m n : ℕ) := pay (fun _ => 1) m n

lemma mass_le (m n : ℕ) : mass m n ≤ 1 := by
  unfold mass
  induction m generalizing n with
  | zero => rw [pay]; split <;> norm_num
  | succ m ih =>
    rw [pay]
    split
    · exact le_rfl
    · linarith [ih (minus n), ih (plus n)]

lemma shell_mass (r : ℕ)
    (h : ∀ x : ℕ, x%2 = 1 → ∃ m, 1 - (1/2:ℝ)^r ≤ mass m x)
    (k u : ℕ) (hu : u%2 = 1) :
    ∃ m, 1 - (1/2:ℝ)^(r+1) ≤ mass m (shell (k+1) u) := by
  have mono (x : ℕ) : Monotone (fun m => mass m x) := pay_mono (fun _ => zero_le_one) x
  induction k using Nat.twoStepInduction generalizing u with
  | zero =>
    refine ⟨0, ?_⟩
    unfold mass
    rw [pay_done _ _ _ (by unfold done shell; norm_num; omega)]
    exact sub_le_self _ (by positivity)
  | one =>
    obtain ⟨m,hm⟩ := h _ (strip_properties (1+3*u) (by omega)).1
    refine ⟨m+1, ?_⟩
    unfold mass at *
    rw [half_exit _ m u hu, pow_succ]
    linarith
  | more k ih ih' =>
    obtain ⟨s,hs⟩ := ih (3*u) (by omega)
    obtain ⟨t,ht⟩ := ih' (3*u) (by omega)
    have hs' := hs.trans (mono _ (show s ≤ s+t by omega))
    have ht' := ht.trans (mono _ (show t ≤ s+t by omega))
    refine ⟨s+t+1, ?_⟩
    unfold mass at *
    rw [pay_deep _ k _ u (by omega)]
    linarith

lemma shell_fact (x : ℕ) (hx : x%2 = 1) (hx1 : x ≠ 1) :
    ∃ k u : ℕ, u%2 = 1 ∧ x = shell (k+1) u := by
  have fact (y : ℕ) (hy : 0 < y) : ∃ k u : ℕ, u%2 = 1 ∧ y = 2^k*u := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · obtain ⟨k,u,ho,he⟩ := ih (y/2) (by omega) (by omega)
        exact ⟨k+1,u,ho,by rw [pow_succ', mul_assoc, ← he]; omega⟩
      · exact ⟨0,y,h,by simp⟩
  obtain ⟨k,u,ho,he⟩ := fact (x/2) (by omega)
  exact ⟨k,u,ho,by unfold shell; rw [pow_succ',mul_assoc,← he]; omega⟩

theorem exit_as (n : ℕ) (hn : n % 2 = 1) :
    Tendsto (fun m => mass m n) atTop (𝓝 1) := by
  have h (r : ℕ) : ∀ x : ℕ, x % 2 = 1 → ∃ m, 1 - (1/2:ℝ)^r ≤ mass m x := by
    induction r with
    | zero =>
      intro x _
      refine ⟨0, ?_⟩
      rw [pow_zero, sub_self]
      exact pay_pos (fun _ => zero_le_one) _ _
    | succ r ih =>
      intro x hx
      by_cases hx1 : x = 1
      · refine ⟨0, ?_⟩
        unfold mass
        rw [pay_done _ _ _ (Or.inl hx1)]
        exact sub_le_self _ (by positivity)
      obtain ⟨k,u,hu,he⟩ := shell_fact x hx hx1
      rw [he]
      exact shell_mass r ih k u hu
  refine tendsto_order.2 ⟨?_, fun b hb => Eventually.of_forall (fun m => (mass_le m n).trans_lt hb)⟩
  intro a ha
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ha) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨m,hm⟩ := h r n hn
  filter_upwards [eventually_ge_atTop m] with t ht
  exact lt_of_lt_of_le (by linarith : a < mass m n) (pay_mono (fun _ => zero_le_one) n ht)

#print axioms deep
#print axioms half_exit
#print axioms exit_as

/-! ## The Foster criterion on the return section -/

lemma pay_bound (V : ℕ → ℝ) (b e : ℝ)
    (h : ∀ n : ℕ, n%2 = 1 → done n → escape n ≤ b + e * V n)
    (m n : ℕ) (hn : n%2 = 1) :
    escape n ≤ b * mass m n + e * pay V m n + (1 - mass m n) := by
  unfold mass
  induction m generalizing n with
  | zero =>
    by_cases hd : done n
    · simpa [pay,hd] using h n hn hd
    · simpa [pay,hd] using (escape_bounds n).2
  | succ m ih =>
    by_cases hd : done n
    · simpa [pay_done _ _ _ hd] using h n hn hd
    · rw [pay, pay, if_neg hd, if_neg hd, harmonic n]
      linarith [ih _ (next_odd hn).1, ih _ (next_odd hn).2]

lemma return_bound (V : ℕ → ℝ) (b e : ℝ) (he : 0 ≤ e)
    (h : ∀ n : ℕ, n%2 = 1 → done n → escape n ≤ b + e * V n)
    (x : ℕ) (hx : x%2 = 1) (c : ℝ) (hret : ∀ m, ret V m x ≤ c) :
    escape x ≤ b + e * c := by
  have hl := exit_as _ (next_odd hx).1
  have hr := exit_as _ (next_odd hx).2
  have lim := ((hl.add hr).div_const 2)
  have hh := ((tendsto_const_nhds (x := b)).mul lim).add (tendsto_const_nhds (x := e*c))
  have hh' := hh.add ((tendsto_const_nhds (x := (1:ℝ))).sub lim)
  have aux : escape x ≤ b*((1+1)/2) + e*c + (1-(1+1)/2) := by
    apply ge_of_tendsto hh'
    apply Eventually.of_forall
    intro m
    have hcost := mul_le_mul_of_nonneg_left (hret m) he
    unfold ret at hcost
    linarith [pay_bound V b e h m _ (next_odd hx).1, pay_bound V b e h m _ (next_odd hx).2,
      harmonic x]
  linarith

theorem foster_return (V : ℕ → ℝ) (N : ℕ) (d : ℝ) (hd : 0 < d)
    (hv : ∀ n, 0 ≤ V n)
    (drift : ∀ n : ℕ, n%4 = 3 → N < n → ∀ m, ret V m n ≤ V n - d)
    (n : ℕ) (hn : n % 2 = 1) : Tendsto (fun t => avg outside t n) atTop (𝓝 0) := by
  classical
  let S := (Finset.range (N+2)).filter (fun x => x % 2 = 1)
  have hS : S.Nonempty := ⟨1, by simp [S]⟩
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image S escape hS
  have small (x : ℕ) (hx : x % 2 = 1) (hle : x ≤ N) : escape x ≤ escape a :=
    hm x (by simp [S, hx]; omega)
  have upperA (y : ℕ) (hy : y%2 = 1) (hya : done y) : escape y ≤ escape a := by
    by_contra! bad
    let e := (escape y - escape a) / (V y + 1)
    have he : 0 < e := div_pos (sub_pos.mpr bad) (by linarith [hv y])
    have aux (i : ℕ) : ∀ x : ℕ, x % 2 = 1 → done x →
        escape x ≤ escape a + max 0 (1 - (i:ℝ)*e*d) + e * V x := by
      induction i with
      | zero =>
        intro x hx _
        norm_num
        linarith [(escape_bounds x).2, (escape_bounds a).1, mul_nonneg he.le (hv x)]
      | succ i ih =>
        intro x hx ha'
        push_cast
        have hm' := le_max_left (0:ℝ) (1-((i:ℝ)+1)*e*d)
        rcases ha' with h1 | h3
        · rw [h1, escape_one]
          linarith [(escape_bounds a).1, mul_nonneg he.le (hv 1)]
        rcases le_or_gt x N with hle | hgt
        · linarith [small x hx hle, mul_nonneg he.le (hv x)]
        have hu := return_bound V _ _ he.le ih x hx _ (drift x h3 hgt)
        rcases le_total (1 - (i:ℝ)*e*d) 0 with hi | hi
        · rw [max_eq_left hi] at hu
          linarith [mul_pos he hd]
        · rw [max_eq_right hi] at hu
          linarith [le_max_right (0:ℝ) (1-((i:ℝ)+1)*e*d)]
    obtain ⟨i, hi⟩ := exists_nat_gt (1 / (e*d))
    have hj := (div_lt_iff₀ (mul_pos he hd)).mp hi
    have hlast := aux i y hy hya
    rw [max_eq_left (by linarith : 1 - (i:ℝ)*e*d ≤ 0)] at hlast
    have heq : e * (V y + 1) = escape y - escape a - 0 := by
      rw [sub_zero]; exact div_mul_cancel₀ _ (by linarith [hv y])
    linarith
  have upper (x : ℕ) (hx : x%2 = 1) : escape x ≤ escape a := by
    have lim := exit_as x hx
    have hh := ((tendsto_const_nhds (x := escape a)).mul lim).add
      ((tendsto_const_nhds (x := (1:ℝ))).sub lim)
    have aux : escape x ≤ escape a * 1 + (1-1) := by
      apply ge_of_tendsto hh
      apply Eventually.of_forall
      intro m
      simpa using pay_bound V (escape a) 0 (by simpa using upperA) m x hx
    simpa using aux
  have down (x : ℕ) (hx : x % 2 = 1) (he : escape x = escape a) : escape a = 0 := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases h1 : x = 1
      · rw [← he, h1, escape_one]
      · obtain ⟨hl, hr⟩ := next_odd hx
        rcases descent hx h1 with hlt | hlt
        · exact ih _ hlt hl (by linarith [upper _ hl, upper _ hr, harmonic x])
        · exact ih _ hlt hr (by linarith [upper _ hl, upper _ hr, harmonic x])
  have hzero := down a (Finset.mem_filter.mp ha).2 rfl
  have hn0 : escape n = 0 := le_antisymm ((upper _ hn).trans hzero.le) (escape_bounds n).1
  rw [← hn0]
  exact survival_limit n
#print axioms foster_return

/-! ## A fixed finite averaging argument for logarithmic drift
Average over the low b bits of the cofactor, splitting off one bit at a time.
-/
noncomputable def mean : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | b+1, f => (mean b (fun t => f (2*t)) + mean b (fun t => f (2*t+1)))/2

lemma mean_le (b : ℕ) {f g : ℕ → ℝ} (h : ∀ t, t < 2^b → f t ≤ g t) :
    mean b f ≤ mean b g := by
  induction b generalizing f g with
  | zero => exact h 0 (by decide)
  | succ b ih =>
    rw [mean,mean]
    rw [pow_succ] at h
    exact div_le_div_of_nonneg_right (add_le_add
      (ih (fun t ht => h (2*t) (by omega))) (ih (fun t ht => h (2*t+1) (by omega)))) (by norm_num)

lemma mean_const (b : ℕ) (x : ℝ) : mean b (fun _ => x) = x := by
  induction b with
  | zero => rfl
  | succ b ih => rw [mean,ih]; ring

lemma mean_lower (b : ℕ) {f : ℕ → ℝ} {x : ℝ} (h : ∀ t, x ≤ f t) : x ≤ mean b f := by
  exact (mean_const b x).symm.le.trans (mean_le b (fun t _ => h t))

lemma mean_pair (b : ℕ) (f g : ℕ → ℝ) :
    mean b (fun t => (f t+g t)/2) = (mean b f+mean b g)/2 := by
  induction b generalizing f g with
  | zero => rfl
  | succ b ih =>
    simp only [mean, ih]
    ring

noncomputable def ln (n : ℕ) := Real.log n
lemma ln_pos (n : ℕ) : 0 ≤ ln n := by
  by_cases h : n = 0
  · simp [h, ln]
  · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))

lemma ln_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : ln a ≤ ln b :=
  Real.log_le_log (by positivity) (by exact_mod_cast hab)

lemma ln_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ln (a*b) = ln a + ln b := by
  unfold ln
  push_cast
  rw [Real.log_mul (by positivity) (by positivity)]

lemma ln_pow (a k : ℕ) : ln (a^k) = k * ln a := by
  unfold ln; push_cast; rw [Real.log_pow]

noncomputable def value (m x : ℕ) := pay ln m (strip x)

lemma value_even (m u : ℕ) (hu : 0 < u) : value m (2*u) = value m u := by
  unfold value
  rw [strip_twice hu]

lemma value_stop (m x : ℕ) (hx : x%4 = 3) : value m x = ln x := by
  unfold value
  rw [strip_odd (by omega),pay_done _ _ _ (Or.inr hx)]

lemma value_go (m u : ℕ) : value (m+1) (1+4*u) =
    (value m (1+6*u)+value m (2+6*u))/2 := by
  unfold value
  rw [strip_odd (by omega : (1+4*u)%2 = 1),strip_odd (by omega : (1+6*u)%2 = 1),
    show 2+6*u = 2*(1+3*u) by omega,strip_twice (by omega)]
  by_cases hu : u = 0
  · subst u
    norm_num [strip_odd, pay_done _ _ _ (Or.inl (rfl : (1:ℕ) = 1))]
  · rw [pay, if_neg (by unfold done; omega), (boundary u).1, (boundary u).2]

noncomputable def prog (b m a c : ℕ) := mean b (fun t => value m (a+2*c*t))
lemma prog_split (b m a c : ℕ) : prog (b+1) m a c =
    (prog b m a (2*c) + prog b m (a+2*c) (2*c))/2 := by
  unfold prog
  rw [mean]
  simp only [show ∀ t, a+2*c*(2*t) = a+2*(2*c)*t by intro t; ring,
    show ∀ t, a+2*c*(2*t+1) = a+2*c+2*(2*c)*t by intro t; ring]

lemma prog_stop (b m a c : ℕ) (ha : a%4 = 3) :
    ln a ≤ prog b m a (2*c) := by
  apply mean_lower
  intro t
  rw [value_stop _ _ (by rw [show a+2*(2*c)*t = a+4*(c*t) by ring]; omega)]
  exact ln_mono (by omega) (by omega)

lemma prog_go (b m u c : ℕ) :
    prog b (m+1) (1+4*u) (2*c) =
      (prog b m (1+6*u) (3*c) + prog b m (2+6*u) (3*c))/2 := by
  unfold prog
  rw [← mean_pair]
  congr 1
  funext t
  rw [show 1+4*u+2*(2*c)*t = 1+4*(u+c*t) by ring, value_go]
  ring_nf

lemma prog_even (b m u c : ℕ) (hu : 0 < u) :
    prog b m (2*u) (2*c) = prog b m u c := by
  unfold prog
  congr 1
  funext t
  rw [show 2*u+2*(2*c)*t = 2*(u+2*c*t) by ring, value_even _ _ (by omega)]

lemma prog_pos (b m a c : ℕ) : 0 ≤ prog b m a c :=
  mean_lower b (fun _ => pay_pos ln_pos _ _)

noncomputable def budget (b a : ℕ) := ln a - b * ln 2

lemma budget_le (b : ℕ) {a a' : ℕ} (ha : 0 < a) (h : a ≤ 2*a') :
    budget (b+1) a ≤ budget b a' := by
  have hl := ln_mono ha h
  rw [ln_mul (by omega) (by omega)] at hl
  unfold budget
  push_cast
  linarith

lemma budget_mono (b : ℕ) {a a' : ℕ} (ha : 0 < a) (h : a ≤ a') :
    budget b a ≤ budget b a' := by
  unfold budget
  linarith [ln_mono ha h]

lemma budget_top (b : ℕ) {a : ℕ} : budget b a ≤ ln a :=
  sub_le_self _ (mul_nonneg (by positivity) (ln_pos _))

noncomputable def frac (b a : ℕ) : ℝ := if a%2 = 1 then 1-(3/4:ℝ)^b/2 else 1-(3/4:ℝ)^b
lemma frac_pos (b a : ℕ) : 0 ≤ frac b a := by
  have hp := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ) ≤ 1) (n := b)
  unfold frac
  split <;> linarith

lemma prog_bound (b m a c : ℕ) (hm : b+1 ≤ m) (ha : 0 < a) (hc : c%2 = 1) :
    frac b a * budget b a ≤ prog (b+1) m a c := by
  induction b generalizing m a c with
  | zero =>
    rw [prog_split]
    by_cases ho : a%2 = 1
    · simp only [frac, if_pos ho, pow_zero, budget, Nat.cast_zero, zero_mul, sub_zero]
      rcases (by omega : a%4 = 3 ∨ (a+2*c)%4 = 3) with h | h
      · linarith [prog_stop 0 m a c h, prog_pos 0 m (a+2*c) (2*c)]
      · linarith [prog_stop 0 m (a+2*c) c h, prog_pos 0 m a (2*c), ln_mono ha (Nat.le_add_right a (2*c))]
    · simp only [frac, if_neg ho, pow_zero, sub_self, zero_mul]
      linarith [prog_pos 0 m a (2*c), prog_pos 0 m (a+2*c) (2*c)]
  | succ b ih =>
    obtain ⟨m,rfl⟩ : ∃ t, m=t+1 := ⟨m-1, by omega⟩
    have aux (x d M : ℕ) (hx : a ≤ 2*x) (hd : d%2 = 1) (hM : b+1 ≤ M) :
        frac b x * budget (b+1) a ≤ prog (b+1) M x d :=
      (mul_le_mul_of_nonneg_left (budget_le b ha hx) (frac_pos b x)).trans
        (ih M x d hM (by omega) hd)
    have step (u : ℕ) (hu : a ≤ 1+4*u) :
        (1-(3/4:ℝ)^(b+1)) * budget (b+1) a ≤ prog (b+1) (m+1) (1+4*u) (2*c) := by
      have h1 := aux (1+6*u) (3*c) m (by omega) (by omega) (by omega)
      have h2 := aux (2+6*u) (3*c) m (by omega) (by omega) (by omega)
      rw [frac,if_pos (by omega)] at h1
      rw [frac,if_neg (by omega)] at h2
      rw [prog_go,pow_succ]
      linarith
    have step' (x : ℕ) (hx : a ≤ x) (hx' : x%4 = 1) :
        (1-(3/4:ℝ)^(b+1)) * budget (b+1) a ≤ prog (b+1) (m+1) x (2*c) := by
      obtain ⟨u,rfl⟩ : ∃ u, x = 1+4*u := ⟨x/4,by omega⟩
      exact step u hx
    have last (x : ℕ) (hx : a ≤ x) (hx' : x%4 = 3) :
        budget (b+1) a ≤ prog (b+1) (m+1) x (2*c) :=
      (budget_top _).trans ((ln_mono ha hx).trans (prog_stop _ _ _ _ hx'))
    rw [prog_split]
    by_cases ho : a%2 = 1
    · rw [frac,if_pos ho]
      rcases (by omega : a%4 = 3 ∨ (a+2*c)%4 = 3) with h | h
      · linarith [last a le_rfl h, step' (a+2*c) (by omega) (by omega)]
      · linarith [last (a+2*c) (by omega) h, step' a le_rfl (by omega)]
    · obtain ⟨u,rfl⟩ : ∃ u, a=2*u := ⟨a/2,by omega⟩
      rw [frac,if_neg ho, prog_even _ _ _ _ (by omega), ← Nat.left_distrib,
        prog_even _ _ _ _ (by omega), pow_succ]
      have h1 := aux u c (m+1) (by omega) hc (by omega)
      have h2 := aux (u+c) c (m+1) (by omega) hc (by omega)
      rw [frac] at h1 h2
      split at h1 <;> split at h2 <;> first | omega | linarith

#print axioms prog_bound

/-- At most 17 random bits of cofactor are used for this bound. -/
lemma fixed_low (a c m : ℕ) (ha : 0 < a) (hc : c%2 = 1) (hm : 17 ≤ m) :
    (63:ℝ)/64 * (ln a - 16*ln 2) ≤ prog 17 m a c := by
  have h := prog_bound 16 m a c hm ha hc
  have hp : (63:ℝ)/64 ≤ frac 16 a := by unfold frac; split <;> norm_num
  have he : budget 16 a = ln a - 16*ln 2 := by norm_num [budget]
  rw [← he]
  rcases le_total 0 (budget 16 a) with h0 | h0
  · exact (mul_le_mul_of_nonneg_right hp h0).trans h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h0).trans (prog_pos ..)

noncomputable def family (k c m : ℕ) :=
  mean 17 (fun t => pay ln m (shell k (c*(1+t))))

lemma family_eq (k c m : ℕ) :
    family (k+1) c m = prog 17 m (shell (k+1) c) (2^k*c) := by
  unfold family prog value
  congr 1
  funext t
  unfold shell
  rw [pow_succ', mul_assoc 2 (2^k) c, mul_assoc 2 (2^k*c) t, strip_odd (by omega)]
  congr 1
  ring

noncomputable def slope := 21/32 * ln 3
noncomputable def slack := 16 * ln 2 + 2*slope

lemma slope_gt : ln 2 < slope := by
  have h : ln (2^32) < ln (3^21) := Real.log_lt_log (by positivity) (by norm_num)
  rw [ln_pow,ln_pow] at h
  norm_num at h
  unfold slope
  linarith

lemma fam_deep (k c m : ℕ) (hc : 0 < c) :
    family (k+3) c (m+1) =
    (family (k+2) (3*c) m + family (k+1) (3*c) m)/2 := by
  unfold family
  rw [← mean_pair]
  congr 1
  funext t
  rw [pay_deep _ _ _ _ (by positivity),← mul_assoc]

/-- A linear lower bound with slope strictly greater than log 2. -/
theorem family_lower (k c m : ℕ) (hc : c%2 = 1) (hm : k+18 ≤ m) :
    (63:ℝ)/64*ln c + ((k:ℝ)+1)*slope - slack ≤ family (k+1) c m := by
  have hs : 0 < slope := lt_of_le_of_lt (ln_pos 2) slope_gt
  induction k using Nat.twoStepInduction generalizing c m with
  | zero =>
    rw [family_eq,pow_zero,one_mul]
    have h := fixed_low (shell 1 c) c m (by unfold shell; omega) hc (by omega)
    have h' := ln_mono (a:=c) (b:=shell 1 c) (by omega) (by unfold shell; norm_num; omega)
    unfold slack
    push_cast
    linarith [ln_pos 2]
  | one =>
    obtain ⟨m,rfl⟩ : ∃ t, m=t+1 := ⟨m-1,by omega⟩
    rw [family_eq]
    change _ ≤ prog 17 (m+1) (1+4*c) (2*c)
    rw [prog_go]
    have h := fixed_low (1+6*c) (3*c) m (by omega) (by omega) (by omega)
    have h' := fixed_low (2+6*c) (3*c) m (by omega) (by omega) (by omega)
    unfold slack
    push_cast
    linarith [ln_pos 2, ln_mono (a:=c) (b:=1+6*c) (by omega) (by omega),
      ln_mono (a:=c) (b:=2+6*c) (by omega) (by omega)]
  | more k ih ih' =>
    obtain ⟨m,rfl⟩ : ∃ t, m=t+1 := ⟨m-1,by omega⟩
    rw [fam_deep _ _ _ (by omega)]
    have h := ih (3*c) m (by omega) (by omega)
    have h' := ih' (3*c) m (by omega) (by omega)
    rw [ln_mul (by omega) (by omega)] at h h'
    unfold slope at *
    push_cast at *
    linarith

#print axioms slope_gt
#print axioms family_lower

/-- At p = 3+8t, the two-step return computation has just three terms. -/
lemma return_three (V : ℕ → ℝ) (t m : ℕ) (ht : t%8 = 0) :
    ret V (m+1) (3+8*t) =
      (pay V (m+1) (1+3*t) + (V (7+18*t) + pay V m (1+9*(t/4)))/2)/2 := by
  have hl : minus (3+8*t) = 1+3*t := by
    unfold minus
    rw [show 3*(3+8*t)-1 = 2*(2*(2*(1+3*t))) by omega,
      strip_twice (by omega),strip_twice (by omega),strip_twice (by omega),strip_odd (by omega)]
  have hr : plus (3+8*t) = 1+4*(1+3*t) := by
    unfold plus
    rw [show 3*(3+8*t)+1 = 2*(1+4*(1+3*t)) by omega,strip_twice (by omega),strip_odd (by omega)]
  rw [ret,hl,hr]
  have hh := half_exit V m (1+3*t) (by omega)
  change pay V (m+1) (1+4*(1+3*t)) = _ at hh
  rw [hh,show 1+6*(1+3*t) = 7+18*t by omega,
    show 1+3*(1+3*t) = 2*(2*(1+9*(t/4))) by omega,
    strip_twice (by omega),strip_twice (by omega),strip_odd (by omega)]

noncomputable def offset (k t : ℕ) := 2^(k+3)*(1+t)
noncomputable def parent (k t : ℕ) := 3+8*offset k t

lemma offset_mod (k t : ℕ) : offset k t % 8 = 0 := by
  unfold offset
  rw [pow_add,mul_comm (2^k),mul_assoc,show 2^3 = 8 by decide,Nat.mul_mod_right]

lemma offset_ge (k t : ℕ) : 2^k ≤ offset k t := by
  exact le_trans (Nat.pow_le_pow_right (by decide) (show k ≤ k+3 by omega))
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+t))

lemma parent_upper (k t : ℕ) (ht : t < 2^17) :
    ln (parent k t) ≤ k * ln 2 + 24 * ln 2 := by
  have h : parent k t ≤ 2^k*2^24 := by
    unfold parent offset
    have hl := Nat.mul_le_mul_left (2^k) (show 1+t ≤ 2^17 by omega)
    have hp : 0 < 2^k := by positivity
    rw [show 2^(k+3)*(1+t) = 8*(2^k*(1+t)) by ring]
    rw [show 2^24 = 16777216 by decide]
    rw [show 2^17 = 131072 by decide] at hl
    omega
  have h' := ln_mono (a:=parent k t) (by unfold parent; omega) h
  rw [ln_mul (by positivity) (by positivity),ln_pow,ln_pow] at h'
  norm_num at h'
  exact h'

lemma ret_family (k m : ℕ) (hm : k+20 ≤ m) :
    (3*((k:ℝ)*slope-slack)+k*ln 2)/4 ≤
      mean 17 (fun t => ret ln (m+1) (parent k t)) := by
  have he (t : ℕ) : ret ln (m+1) (parent k t) =
      (pay ln (m+1) (shell (k+3) (3*(1+t))) +
      (ln (7+18*offset k t) + pay ln m (shell (k+1) (9*(1+t))))/2)/2 := by
    unfold parent
    rw [return_three _ _ _ (offset_mod ..)]
    have hdiv : offset k t / 4 = 2^(k+1)*(1+t) := by
      rw [show offset k t = 4*(2^(k+1)*(1+t)) by unfold offset; ring]
      omega
    rw [hdiv, show 1+3*offset k t = shell (k+3) (3*(1+t)) by unfold offset shell; ring,
      show 1+9*(2^(k+1)*(1+t)) = shell (k+1) (9*(1+t)) by unfold shell; ring]
  simp only [he,mean_pair]
  have hstop : (k:ℝ)*ln 2 ≤ mean 17 (fun t => ln (7+18*offset k t)) := by
    rw [← ln_pow]
    apply mean_lower
    intro t
    exact ln_mono (by positivity) (by have := offset_ge k t; omega)
  have h1 := family_lower (k+2) 3 (m+1) (by decide) (by omega)
  have h2 := family_lower k 9 m (by decide) (by omega)
  unfold family at h1 h2
  push_cast at h1 h2
  linarith [ln_pos 3,ln_pos 9,slope_gt,ln_pos 2]

#print axioms return_three
#print axioms ret_family

theorem log_return_obstruction (N : ℕ) (C : ℝ) :
    ∃ n m : ℕ, N < n ∧ n%4 = 3 ∧ ln n + C < ret ln m n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (N:ℝ)
      ((96*ln 2 + 4*C + 3*slack)/(3*(slope-ln 2))))
  obtain ⟨hn,hr⟩ := max_lt_iff.mp hk
  have hn' : N < k := by exact_mod_cast hn
  have high := (div_lt_iff₀ (by linarith [slope_gt] : 0 < 3*(slope-ln 2))).mp hr
  by_contra! h
  have hlow := ret_family k (k+20) le_rfl
  have hu : mean 17 (fun t => ret ln (k+20+1) (parent k t)) ≤
      mean 17 (fun _ => (k:ℝ)*ln 2 + 24*ln 2 + C) := by
    apply mean_le
    intro t ht
    have hx : N < parent k t := by
      have : k < 2^k := Nat.lt_two_pow_self
      have := offset_ge k t
      unfold parent
      omega
    exact (h _ _ hx (by unfold parent; omega)).trans (add_le_add_left (parent_upper k t ht) _)
  rw [mean_const] at hu
  linarith

#print axioms log_return_obstruction

theorem log_exit_obstruction (N : ℕ) (C : ℝ) :
    ∃ n m : ℕ, N < n ∧ n%4 = 1 ∧ ln n + C < pay ln m n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (N:ℝ)
      ((24*ln 2 + C + slack)/(slope-ln 2)))
  obtain ⟨hn,hr⟩ := max_lt_iff.mp hk
  have hn' : N < k := by exact_mod_cast hn
  have high := (div_lt_iff₀ (sub_pos.mpr slope_gt)).mp hr
  by_contra! h
  have hlow := family_lower (k+2) 1 (k+20) (by decide) (by omega)
  have hu : family (k+3) 1 (k+20) ≤ mean 17 (fun _ => (k:ℝ)*ln 2 + 24*ln 2 + C) := by
    apply mean_le
    intro t ht
    have ho : shell (k+3) (1*(1+t)) = 1+offset k t := by simp [shell,offset]
    rw [ho]
    have hx : N < 1+offset k t := by
      have : k < 2^k := Nat.lt_two_pow_self
      have := offset_ge k t
      omega
    have hm := ln_mono (a:=1+offset k t) (b:=parent k t) (by omega) (by unfold parent; omega)
    exact (h _ _ hx (by have := offset_mod k t; omega)).trans
      (add_le_add_left (hm.trans (parent_upper k t ht)) _)
  rw [mean_const] at hu
  push_cast at hlow
  linarith [slope_gt, ln_pos 2, ln_pos 1]

#print axioms log_exit_obstruction

noncomputable def power (a : ℝ) (n : ℕ) := (n:ℝ)^a

lemma tangent (a : ℝ) (_ha : 0 < a) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (a * power a x) * (ln y - ln x) ≤ power a y := by
  unfold power ln
  have hx' : 0 < (x:ℝ)^a := by positivity
  have hy' : 0 < (y:ℝ)^a := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne',Real.log_rpow (by positivity),Real.log_rpow (by positivity)] at h
  have h' := (le_div_iff₀ hx').mp (show a * Real.log y - a * Real.log x ≤
      (y:ℝ)^a/(x:ℝ)^a by linarith)
  linarith

lemma pay_tangent (a : ℝ) (ha : 0 < a) (x m n : ℕ) (hx : 0 < x) (hn : n%2 = 1) :
    (a * power a x) * (pay ln m n - ln x) ≤ pay (power a) m n := by
  induction m generalizing n with
  | zero =>
    by_cases hd : done n
    · simpa [pay,hd] using tangent a ha x n hx (by omega)
    · simp only [pay,if_neg hd,zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (by unfold power; positivity) (neg_nonpos.mpr (ln_pos _))
  | succ m ih =>
    by_cases hd : done n
    · simpa [pay_done _ _ _ hd] using tangent a ha x n hx (by omega)
    · rw [pay,pay,if_neg hd,if_neg hd]
      linarith [ih _ (next_odd hn).1,ih _ (next_odd hn).2]

theorem power_return_obstruction (N : ℕ) (C a : ℝ) (ha : 0 < a) :
    ∃ n m : ℕ, N < n ∧ n%4 = 3 ∧ C * power a n < ret (power a) m n := by
  obtain ⟨n,m,hN,hn,h⟩ := log_return_obstruction N (C/a)
  refine ⟨n,m,hN,hn,?_⟩
  have ht := (div_lt_iff₀ ha).mp (show C/a < ret ln m n - ln n by linarith)
  have hmul := mul_lt_mul_of_pos_right ht (show 0 < power a n by
    have : 0 < n := by omega
    unfold power
    positivity)
  have ho := next_odd (n:=n) (by omega)
  unfold ret at *
  linarith [pay_tangent a ha n m _ (by omega) ho.1, pay_tangent a ha n m _ (by omega) ho.2]

theorem power_exit_obstruction (N : ℕ) (C a : ℝ) (ha : 0 < a) :
    ∃ n m : ℕ, N < n ∧ n%4 = 1 ∧ C * power a n < pay (power a) m n := by
  obtain ⟨n,m,hN,hn,h⟩ := log_exit_obstruction N (C/a)
  refine ⟨n,m,hN,hn,?_⟩
  have ht := (div_lt_iff₀ ha).mp (show C/a < pay ln m n - ln n by linarith)
  have hmul := mul_lt_mul_of_pos_right ht (show 0 < power a n by
    have : 0 < n := by omega
    unfold power
    positivity)
  linarith [pay_tangent a ha n m n (by omega) (by omega)]

#print axioms power_return_obstruction
#print axioms power_exit_obstruction

/-! ## Finiteness of the actual logarithmic expectation -/

lemma shell_to_log (m : ℕ)
    (h : ∀ k u : ℕ, u%2 = 1 → pay ln m (shell (k+1) u) ≤
       2*ln u + 3*((k:ℝ)+1)*ln 2)
    (x : ℕ) (hx : x%2 = 1) : pay ln m x ≤ 3*ln x := by
  by_cases hx1 : x = 1
  · rw [pay_done _ _ _ (Or.inl hx1)]
    linarith [ln_pos x]
  obtain ⟨k,u,hu,rfl⟩ := shell_fact x hx hx1
  have h1 : 0 < u := by omega
  have hl := ln_mono (a:=2^(k+1)*u) (b:=shell (k+1) u) (by positivity) (by unfold shell; omega)
  rw [ln_mul (by positivity) h1,ln_pow] at hl
  push_cast at hl
  linarith [h k u hu, ln_pos u]

lemma ln_cap (a b p : ℕ) (ha : 0 < a) (hb : 0 < b) (hle : a ≤ 2^p*b) :
    ln a ≤ (p:ℝ)*ln 2 + ln b := by
  have hl := ln_mono ha hle
  rw [ln_mul (by positivity) hb,ln_pow] at hl
  exact hl

lemma shell_cap (m k u : ℕ) (hu : u%2 = 1) :
    pay ln m (shell (k+1) u) ≤ 2*ln u + 3*((k:ℝ)+1)*ln 2 := by
  induction m generalizing k u with
  | zero =>
    cases k with
    | zero =>
      rw [pay_done _ _ _ (by unfold done shell; norm_num; omega)]
      have h := ln_cap (shell 1 u) u 2 (by unfold shell; omega) (by omega)
        (by unfold shell; norm_num; omega)
      push_cast at *
      linarith [ln_pos u,ln_pos 2]
    | succ k =>
      have hd : ¬ done (shell (k+1+1) u) := by
        unfold done shell
        rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
        have : 0 < u := by omega
        have hp : 0 < 2^k*u := by positivity
        omega
      rw [pay,if_neg hd]
      have := ln_pos u
      have := ln_pos 2
      positivity
  | succ m ih =>
    match k with
    | 0 =>
      rw [pay_done _ _ _ (by unfold done shell; norm_num; omega)]
      have h := ln_cap (shell 1 u) u 2 (by unfold shell; omega) (by omega)
        (by unfold shell; norm_num; omega)
      push_cast at *
      linarith [ln_pos u,ln_pos 2]
    | 1 =>
      rw [half_exit _ _ _ hu]
      obtain ⟨hy,hy'⟩ := strip_properties (1+3*u) (by omega)
      have he : strip (1+3*u) ≤ 2^1*u := by
        have h := (strip_properties ((1+3*u)/2) (by omega)).2
        have hh : strip (1+3*u) = strip ((1+3*u)/2) := by
          rw [strip,dif_pos (by omega : 0 < 1+3*u ∧ (1+3*u)%2 = 0)]
        omega
      have h := ln_cap (strip (1+3*u)) u 1 (by omega) (by omega) he
      have h' := ln_cap (1+6*u) u 3 (by omega) (by omega) (by norm_num; omega)
      have hy'' := shell_to_log m ih _ hy
      push_cast at *
      linarith [ln_pos 2]
    | j+2 =>
      rw [pay_deep _ _ _ _ (by omega)]
      have h := ih j (3*u) (by omega)
      have h' := ih (j+1) (3*u) (by omega)
      have hl := ln_cap (3*u) u 2 (by omega) (by omega) (by norm_num; omega)
      push_cast at *
      linarith [ln_pos 2]

theorem log_cap (m x : ℕ) (hx : x%2 = 1) : pay ln m x ≤ 3*ln x :=
  shell_to_log m (shell_cap m) x hx

noncomputable def exitLog (x : ℕ) := ⨆ m, pay ln m x
noncomputable def returnLog (x : ℕ) := (exitLog (minus x) + exitLog (plus x))/2

theorem log_limit (x : ℕ) (hx : x%2 = 1) :
    Tendsto (fun m => pay ln m x) atTop (𝓝 (exitLog x)) := by
  apply tendsto_atTop_ciSup (pay_mono ln_pos x)
  exact ⟨3*ln x, by rintro _ ⟨t,rfl⟩; exact log_cap t x hx⟩

lemma pay_le_exit (m x : ℕ) (hx : x%2 = 1) : pay ln m x ≤ exitLog x := by
  exact ge_of_tendsto (log_limit x hx) (by
    filter_upwards [eventually_ge_atTop m] with i hi
    exact pay_mono ln_pos x hi)

theorem return_limit (x : ℕ) (hx : x%2 = 1) :
    Tendsto (fun m => ret ln m x) atTop (𝓝 (returnLog x)) :=
  ((log_limit _ (next_odd hx).1).add (log_limit _ (next_odd hx).2)).div_const 2

theorem log_formula (x : ℕ) (hx : x%2 = 1) :
    exitLog x = if done x then ln x else returnLog x := by
  split
  next hd =>
    exact tendsto_nhds_unique (log_limit x hx) (by
      simpa only [pay_done _ _ _ hd] using
        (tendsto_const_nhds (x:=ln x) : Tendsto (fun _ : ℕ => ln x) atTop (𝓝 (ln x))))
  next hd =>
    have h := (tendsto_add_atTop_iff_nat 1).mpr (log_limit x hx)
    apply tendsto_nhds_unique h
    simpa only [pay,if_neg hd,ret] using return_limit x hx

theorem actual_log_obstruction (N : ℕ) (C : ℝ) :
    (∃ x : ℕ, N < x ∧ x%4 = 1 ∧ ln x + C < exitLog x) ∧
    (∃ x : ℕ, N < x ∧ x%4 = 3 ∧ ln x + C < returnLog x) := by
  obtain ⟨x,m,hN,hx,h⟩ := log_exit_obstruction N C
  obtain ⟨y,t,hN',hy,h'⟩ := log_return_obstruction N C
  have ho := next_odd (n:=y) (by omega)
  refine ⟨⟨x,hN,hx,h.trans_le (pay_le_exit m x (by omega))⟩,⟨y,hN',hy,h'.trans_le ?_⟩⟩
  unfold ret returnLog
  linarith [pay_le_exit t _ ho.1,pay_le_exit t _ ho.2]

#print axioms log_cap
#print axioms log_limit
#print axioms return_limit
#print axioms log_formula
#print axioms actual_log_obstruction

/-! ## Finite survival counts and an equivalence for the original conjecture -/

/-- Count sign strings that hit 1 within t steps without visiting cap or above.
After a hit the two signs both keep the state at 1. -/
def captured (cap : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if x < cap ∧ x = 1 then 1 else 0
  | t+1, x => if x < cap then
      captured cap t (minus x) + captured cap t (plus x) else 0

theorem capture_bound (cap t x : ℕ) :
    (captured cap t x:ℝ) ≤ (1-avg outside t x)*2^t := by
  induction t generalizing x with
  | zero =>
    rw [captured,avg,outside]
    split_ifs <;> norm_num; tauto
  | succ t ih =>
    rw [captured]
    split
    · rw [avg,pow_succ]
      push_cast
      linarith [ih (minus x),ih (plus x)]
    · rw [Nat.cast_zero]
      exact mul_nonneg (sub_nonneg.mpr (bounds _ _).2) (by positivity)

lemma capture_exact (t x : ℕ) :
    ∃ cap, ∀ c ≥ cap, (captured c t x:ℝ) = (1-avg outside t x)*2^t := by
  induction t generalizing x with
  | zero =>
    refine ⟨x+1,fun c hc => ?_⟩
    have h : x < c := by omega
    by_cases hx : x = 1 <;> simp [captured,avg,outside,h,hx]; omega
  | succ t ih =>
    obtain ⟨a,ha⟩ := ih (minus x)
    obtain ⟨b,hb⟩ := ih (plus x)
    refine ⟨a+b+x+1,fun c hc => ?_⟩
    rw [captured,if_pos (by omega : x < c),Nat.cast_add,ha c (by omega),hb c (by omega),
        avg,pow_succ]
    ring

lemma escape_le_avg (t x : ℕ) : escape x ≤ avg outside t x :=
  le_of_tendsto (survival_limit x) (by
    filter_upwards [eventually_ge_atTop t] with i hi
    exact decreasing x hi)

def certified (x : ℕ) : Prop := ∃ c t : ℕ, 2^t ≤ 2 * captured c t x

lemma cert_half (x : ℕ) (h : certified x) : escape x ≤ 1/2 := by
  obtain ⟨c,t,ht⟩ := h
  have hh : (2:ℝ)^t ≤ 2*(captured c t x:ℝ) := by exact_mod_cast ht
  apply (escape_le_avg t x).trans
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^t by positivity)
  linarith [capture_bound c t x]

lemma cert_of_zero (x : ℕ) (h : escape x = 0) : certified x := by
  have lim := survival_limit x
  rw [h] at lim
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).exists
  change avg outside m x < 1/2 at hm
  obtain ⟨c,hc⟩ := capture_exact m x
  refine ⟨c,m,?_⟩
  have hl : (2:ℝ)^m ≤ 2*(captured c m x:ℝ) := by
    rw [hc c le_rfl]
    linarith [mul_lt_mul_of_pos_right hm (by positivity : (0:ℝ)<2^m)]
  exact_mod_cast hl

lemma up_limit (x : ℕ) (hx : x%2 = 1) :
    2 * minus x ≤ 3*x+1 ∧ 2*plus x ≤ 3*x+1 := by
  have aux (y : ℕ) (hy : 0 < y) (he : y%2 = 0) : 2 * strip y ≤ y := by
    rw [strip, dif_pos ⟨hy,he⟩]
    have := (strip_properties (y/2) (by omega)).2
    omega
  unfold minus plus
  exact ⟨(aux _ (by omega : 0 < 3*x-1) (by omega)).trans (by omega),aux _ (by omega) (by omega)⟩

/-- Harmonic maximum principle below a finite cutoff. -/
lemma cutoff_bound (B : ℕ) (hB : 1 ≤ B)
    (h : ∀ y : ℕ, y%2 = 1 → B < y → 2*y ≤ 3*B+1 → escape y ≤ 1/2)
    (n : ℕ) (hn : n%2 = 1) (hN : n ≤ B) : escape n ≤ 1/2 := by
  classical
  let S := (Finset.range (B+1)).filter (fun x => x % 2 = 1)
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image S escape
    (show S.Nonempty from ⟨1, by simp [S]; omega⟩)
  have upper (x : ℕ) (hx : x%2 = 1) (hle : x ≤ B) : escape x ≤ escape a :=
    hm x (by simp [S,hx]; omega)
  apply (upper n hn hN).trans
  by_contra! bad
  have max' (y : ℕ) (hy : y%2 = 1) (hle : 2*y ≤ 3*B+1) : escape y ≤ escape a := by
    rcases le_or_gt y B with hh | hh
    · exact upper _ hy hh
    · exact (h _ hy hh hle).trans bad.le
  have down (x : ℕ) (hx : x%2 = 1) (hxB : x ≤ B) (he : escape x = escape a) : False := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hx1 : x = 1
      · rw [hx1,escape_one] at he
        linarith
      obtain ⟨hl,hr⟩ := next_odd hx
      obtain ⟨hl',hr'⟩ := up_limit x hx
      have hlm := max' _ hl (by omega)
      have hrm := max' _ hr (by omega)
      rcases descent hx hx1 with hlt | hlt
      · exact ih _ hlt hl (by omega) (by linarith [harmonic x])
      · exact ih _ hlt hr (by omega) (by linarith [harmonic x])
  exact down a (Finset.mem_filter.mp ha).2
    (by have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; omega) rfl

lemma uniform_half (h : ∀ x : ℕ, x%2 = 1 → escape x ≤ 1/2)
    (n : ℕ) (hn : n%2 = 1) : escape n = 0 := by
  have aux (m x : ℕ) (hx : x%2 = 1) : escape x ≤ avg outside m x / 2 := by
    induction m generalizing x with
    | zero =>
      rw [avg,outside]
      split
      next he => rw [he,escape_one]; norm_num
      next => exact h x hx
    | succ m ih =>
      rw [avg,harmonic x]
      linarith [ih _ (next_odd hx).1,ih _ (next_odd hx).2]
  have hb : escape n ≤ escape n / 2 :=
    ge_of_tendsto ((survival_limit n).div_const 2) (Eventually.of_forall (fun m => aux m n hn))
  linarith [(escape_bounds n).1]

/-- The original almost-sure statement is equivalent to passing arbitrarily
high finite tests, each requiring at least half the sign strings to hit 1.
Both the time limit and the cap may depend on the individual state. -/
theorem finite_test_iff :
    (∀ n : ℕ, n%2 = 1 → Tendsto (fun m => avg outside m n) atTop (𝓝 0)) ↔
      ∀ N : ℕ, ∃ B ≥ N, ∀ x : ℕ, x%2 = 1 → B < x → 2*x ≤ 3*B+1 → certified x := by
  constructor
  · intro h N
    exact ⟨N,le_rfl,fun x hx _ _ => cert_of_zero x
      (tendsto_nhds_unique (survival_limit x) (h x hx))⟩
  · intro h n hn
    have half (x : ℕ) (hx : x%2 = 1) : escape x ≤ 1/2 := by
      obtain ⟨B,hB,hcert⟩ := h x
      exact cutoff_bound B (by omega)
        (fun y hy hyB hy' => cert_half y (hcert y hy hyB hy')) x hx hB
    rw [← uniform_half half n hn]
    exact survival_limit n

#print axioms capture_bound
#print axioms finite_test_iff

/-! ## Exact renewal formula and a certified error after finitely many rounds -/

/-- The index i denotes depth i+1. The continuation g is used only on
the plus sign from depth two. The other boundary cases are finished. -/
noncomputable def block (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, u => ln (shell 1 u)
  | 1, u => (ln (1+6*u) + g (strip (1+3*u)))/2
  | i+2, u => (block g (i+1) (3*u) + block g i (3*u))/2

lemma exit_done (x : ℕ) (hx : x%2 = 1) (hd : done x) : exitLog x = ln x := by
  rw [log_formula x hx,if_pos hd]

lemma exit_go (x : ℕ) (hx : x%2 = 1) (hd : ¬done x) :
    exitLog x = (exitLog (minus x)+exitLog (plus x))/2 := by
  rw [log_formula x hx,if_neg hd,returnLog]

theorem block_identity (i u : ℕ) (hu : u%2 = 1) :
    exitLog (shell (i+1) u) = block exitLog i u := by
  induction i using Nat.twoStepInduction generalizing u with
  | zero =>
    rw [block,exit_done _ (by unfold shell; norm_num) (by unfold done shell; norm_num; omega)]
  | one =>
    change exitLog (1+4*u) = _
    rw [exit_go _ (by omega) (by unfold done; omega), (boundary u).1, (boundary u).2,
      exit_done _ (by omega : (1+6*u)%2 = 1) (by unfold done; omega),block]
  | more i ih ih' =>
    have ho : shell (i+3) u % 2 = 1 := by have := mod_deep i u; omega
    rw [exit_go _ ho (not_done_deep i u (by omega)),(deep i u).1,(deep i u).2,
        ih' _ (by omega),ih _ (by omega),block]

lemma block_gap (g : ℕ → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hg : ∀ y : ℕ, y%2 = 1 → 0 ≤ exitLog y - g y ∧ exitLog y - g y ≤ p*ln y)
    (i u : ℕ) (hu : u%2 = 1) :
    0 ≤ block exitLog i u - block g i u ∧
      block exitLog i u - block g i u ≤ p/2 * (ln u + ((i:ℝ)+1)*ln 3) := by
  induction i using Nat.twoStepInduction generalizing u with
  | zero =>
    rw [block,block,sub_self]
    exact ⟨le_rfl, mul_nonneg (by positivity)
      (add_nonneg (ln_pos _) (mul_nonneg (by positivity) (ln_pos _)))⟩
  | one =>
    obtain ⟨ho,hs⟩ := strip_properties (1+3*u) (by omega)
    have h := hg _ ho
    have h' := ln_mono (a:=strip (1+3*u)) (b:=3^2*u) (by omega) (by norm_num; omega)
    rw [ln_mul (by decide) (by omega),ln_pow] at h'
    rw [block,block]
    push_cast at *
    constructor <;> linarith [mul_le_mul_of_nonneg_left h' hp]
  | more i ih ih' =>
    have hl := ih' (3*u) (by omega)
    have hr := ih (3*u) (by omega)
    rw [ln_mul (by decide) (by omega)] at hl hr
    rw [block,block]
    push_cast at *
    constructor <;> linarith [mul_nonneg hp (ln_pos 3)]

lemma block_cost (i u : ℕ) (hu : u%2 = 1) :
    ln u + ((i:ℝ)+1)*ln 3 ≤ 5/3 * ln (shell (i+1) u) := by
  have h : ln (3^3) ≤ ln (2^5) := ln_mono (by decide) (by decide)
  rw [ln_pow,ln_pow] at h
  have hu' : 0 < u := by omega
  have h' := ln_mono (a:=2^(i+1)*u) (b:=shell (i+1) u) (by positivity) (by unfold shell; omega)
  rw [ln_mul (by positivity) hu',ln_pow] at h'
  push_cast at *
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (i:ℝ) by positivity),ln_pos u]

def isShell (x : ℕ) (z : ℕ × ℕ) : Prop := z.2%2 = 1 ∧ x = shell (z.1+1) z.2

lemma hasShell (x : ℕ) (hx : x%2 = 1 ∧ x ≠ 1) : ∃ z, isShell x z := by
  obtain ⟨i,u,hu,he⟩ := shell_fact x hx.1 hx.2
  exact ⟨(i,u),hu,he⟩

noncomputable def rounds : ℕ → ℕ → ℝ
  | 0, _ => 0
  | r+1, x =>
    if hx : x%2 = 1 ∧ x ≠ 1 then
      let z := (hasShell x hx).choose
      block (rounds r) z.1 z.2
    else 0

theorem exact_error (r x : ℕ) (hx : x%2 = 1) :
    0 ≤ exitLog x - rounds r x ∧
    exitLog x - rounds r x ≤ 3*(5/6:ℝ)^r * ln x := by
  induction r generalizing x with
  | zero =>
    rw [rounds,sub_zero,pow_zero,mul_one]
    exact ⟨(pay_pos ln_pos 0 x).trans (pay_le_exit _ _ hx),
      le_of_tendsto (log_limit x hx) (Eventually.of_forall (fun m => log_cap m x hx))⟩
  | succ r ih =>
    by_cases hx1 : x = 1
    · subst x
      rw [exit_done 1 hx (Or.inl rfl)]
      simp [rounds,ln]
    have hx' : x%2 = 1 ∧ x ≠ 1 := ⟨hx,hx1⟩
    let z := (hasShell x hx').choose
    have hz : isShell x z := (hasShell x hx').choose_spec
    have hp : 0 ≤ 3*(5/6:ℝ)^r := by positivity
    obtain ⟨hlo,hhi⟩ := block_gap (rounds r) _ hp ih z.1 z.2 hz.1
    have hh := hhi.trans (mul_le_mul_of_nonneg_left (block_cost z.1 z.2 hz.1)
      (by positivity))
    rw [rounds,dif_pos hx']
    change 0 ≤ exitLog x - block (rounds r) z.1 z.2 ∧
      exitLog x - block (rounds r) z.1 z.2 ≤ _
    rw [← block_identity z.1 z.2 hz.1, ← hz.2] at hlo hh
    rw [pow_succ]
    exact ⟨hlo,by linarith⟩

#print axioms block_identity
#print axioms exact_error

/-- Elapsed time to depth at most two, truncated after m steps. -/
noncomputable def elapsed : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m+1, x => if x%8 = 1 then 1+(elapsed m (minus x)+elapsed m (plus x))/2 else 0

theorem expected_duration (j m u : ℕ) (hu : u%2 = 1) (hm : j ≤ m) :
    elapsed m (shell (j+2) u) = duration j := by
  induction j using Nat.twoStepInduction generalizing m u with
  | zero => cases m <;> simp [elapsed, mod_two hu, duration]
  | one =>
    obtain ⟨m,rfl⟩ : ∃ t, m=t+1 := ⟨m-1,by omega⟩
    have hv : 3*u%2 = 1 := by omega
    rw [elapsed,if_pos (mod_deep 0 u),(deep 0 u).1,(deep 0 u).2]
    cases m <;> norm_num [elapsed,mod_two hv,mod_one hv,duration]
  | more j ih ih' =>
    obtain ⟨m,rfl⟩ : ∃ t, m=t+1 := ⟨m-1,by omega⟩
    rw [elapsed,if_pos (mod_deep (j+1) u),(deep (j+1) u).1,(deep (j+1) u).2,
        ih' m (3*u) (by omega) (by omega), ih m (3*u) (by omega) (by omega)]
    unfold duration
    push_cast
    ring

theorem reset (k : ℕ) :
    (5+16*2^(k+1)) % 8 = 5 ∧ plus (5+16*2^(k+1)) = shell (k+1) 3 := by
  refine ⟨by omega,?_⟩
  have he : 3*(5+16*2^(k+1))+1 = 2*(2*(2*(2*shell (k+1) 3))) := by unfold shell; ring
  have ho : shell (k+1) 3 % 2 = 1 := by
    unfold shell
    rw [pow_succ',mul_assoc,Nat.add_mul_mod_self_left]
  unfold plus
  rw [he,strip_twice (by omega),strip_twice (by omega),strip_twice (by omega),
      strip_twice (by omega),strip_odd ho]

#print axioms expected_duration
#print axioms reset
end Stopped
