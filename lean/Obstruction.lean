import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Expanding finite trees in the stochastic ± Collatz chain

For any fixed finite horizon and any power of two, there are arbitrarily
large odd starts for which every node is 1 modulo that power of two.
The ordinary finite-time expectation strictly increases on these trees
for all positive powers and the logarithm, even with residue weights.
-/

namespace Althofer

/-- Remove all factors of two. The value at zero is irrelevant. -/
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

/-- Both children have the same weighted residue for a remaining horizon m. -/
def start (K m t : ℕ) := 1 + 2^(K+1) * 4^m * t

lemma start_mod (K m t : ℕ) : start K m t % 2^K = 1 % 2^K := by
  unfold start
  rw [pow_succ, mul_assoc, mul_assoc, Nat.add_mul_mod_self_left]

lemma start_odd (K m t : ℕ) : start K m t % 2 = 1 := by
  unfold start
  rw [pow_succ', mul_assoc, mul_assoc, Nat.add_mul_mod_self_left]

lemma start_gt (K m t : ℕ) : t < start K m t := by
  unfold start
  have h : 0 < 2^(K+1) * 4^m := by positivity
  have := Nat.mul_le_mul_right t (show 1 ≤ 2^(K+1) * 4^m from h)
  rw [one_mul] at this
  omega

lemma start_split (K m t : ℕ) :
    minus (start K (m+1) t) = start K m (6*t) ∧
    plus (start K (m+1) t) = start K m (3*t) := by
  let u := 2^(K+1) * 4^m * t
  have he : u % 2 = 0 := by
    dsimp [u]
    rw [pow_succ', mul_assoc, mul_assoc, Nat.mul_mod_right]
  rw [show start K (m+1) t = 1 + 4*u by unfold start; dsimp [u]; ring,
      (split he).1, (split he).2]
  unfold start
  dsimp [u]
  constructor <;> ring

/-- A local sufficient condition for an increasing expectation. -/
def Expands (g : ℕ → ℝ) : Prop :=
  ∀ u : ℕ, 0 < u → 2 * g (1+4*u) < g (1+6*u) + g (1+3*u)

lemma product_gap (x : ℝ) (hx : 0 < x) :
    (1+4*x)*(1+4*x) < (1+6*x)*(1+3*x) := by nlinarith

lemma power_expands {a : ℝ} (ha : 0 < a) :
    Expands (fun n => (n : ℝ) ^ a) := by
  intro u hu
  dsimp
  push_cast
  have h := Real.rpow_lt_rpow (by positivity) (product_gap u (by exact_mod_cast hu)) ha
  rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)] at h
  have hp : 0 < (1+4*(u:ℝ))^a := by positivity
  have hq : 0 < (1+6*(u:ℝ))^a := by positivity
  have hr : 0 < (1+3*(u:ℝ))^a := by positivity
  nlinarith [sq_nonneg ((1+6*(u:ℝ))^a - (1+3*(u:ℝ))^a)]

lemma log_expands : Expands (fun n => Real.log n) := by
  intro u hu
  dsimp
  push_cast
  have h := Real.log_lt_log (by positivity) (product_gap u (by exact_mod_cast hu))
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
  linarith

def weighted (K : ℕ) (c b g : ℕ → ℝ) (n : ℕ) :=
  c (n % 2^K) * g n + b (n % 2^K)

lemma local_gain {g c b : ℕ → ℝ} {K : ℕ} (hg : Expands g)
    (hc : 0 < c (1 % 2^K)) (m t : ℕ) (ht : 0 < t) :
    2 * weighted K c b g (start K (m+1) t) <
      weighted K c b g (start K m (6*t)) + weighted K c b g (start K m (3*t)) := by
  unfold weighted
  simp only [start_mod]
  let u := 2^(K+1) * 4^m * t
  have hu : 0 < u := by dsimp [u]; positivity
  rw [show start K (m+1) t = 1 + 4*u by unfold start; dsimp [u]; ring,
      show start K m (6*t) = 1 + 6*u by unfold start; dsimp [u]; ring,
      show start K m (3*t) = 1 + 3*u by unfold start; dsimp [u]; ring]
  linarith [mul_lt_mul_of_pos_left (hg u hu) hc]

lemma tree_gain {g c b : ℕ → ℝ} {K : ℕ} (hg : Expands g)
    (hc : 0 < c (1 % 2^K)) (m t : ℕ) (ht : 0 < t) :
    weighted K c b g (start K (m+1) t) <
      avg (weighted K c b g) (m+1) (start K (m+1) t) := by
  induction m generalizing t with
  | zero =>
    rw [avg, (start_split K 0 t).1, (start_split K 0 t).2, avg, avg]
    linarith [local_gain (b := b) hg hc 0 t ht]
  | succ m ih =>
    rw [avg, (start_split K (m+1) t).1, (start_split K (m+1) t).2]
    linarith [local_gain (b := b) hg hc (m+1) t ht,
      ih (6*t) (by positivity), ih (3*t) (by positivity)]

/-- Arbitrarily large odd witnesses. Only the weight at 1 matters. -/
theorem counterexamples {g c b : ℕ → ℝ} {K : ℕ} (hg : Expands g)
    (hc : 0 < c (1 % 2^K)) (m N : ℕ) :
    ∃ n : ℕ, N < n ∧ n % 2 = 1 ∧ n % 2^K = 1 % 2^K ∧
      weighted K c b g n < avg (weighted K c b g) (m+1) n := by
  refine ⟨start K (m+1) (N+1), ?_, start_odd .., start_mod .., tree_gain hg hc _ _ (by omega)⟩
  exact lt_trans (Nat.lt_succ_self N) (start_gt ..)

theorem no_power_drift (K m N : ℕ) (c : ℕ → ℝ) (hc : 0 < c (1 % 2^K))
    (a δ : ℝ) (ha : 0 < a) (hd : 0 < δ) :
    ¬ ∀ n : ℕ, N ≤ n → n % 2 = 1 →
      avg (fun x => c (x % 2^K) * (x : ℝ)^a) (m+1) n ≤
        (1-δ) * (c (n % 2^K) * (n : ℝ)^a) := by
  intro H
  obtain ⟨n, hn, ho, hr, h⟩ :=
    counterexamples (b := fun _ => 0) (power_expands ha) hc m N
  unfold weighted at h
  simp only [add_zero] at h
  have hp : 0 < c (n % 2^K) * (n : ℝ)^a := by
    have : 0 < n := by omega
    rw [hr]
    positivity
  linarith [H n hn.le ho, mul_pos hd hp]

theorem no_log_drift (K m N : ℕ) (c b : ℕ → ℝ) (hc : 0 < c (1 % 2^K)) :
    ¬ ∀ n : ℕ, N ≤ n → n % 2 = 1 →
      avg (weighted K c b (fun x => Real.log x)) (m+1) n ≤
      weighted K c b (fun x => Real.log x) n := by
  intro H
  obtain ⟨n, hn, ho, _, h⟩ := counterexamples (b := b) log_expands hc m N
  exact (H n hn.le ho).not_gt h

#print axioms counterexamples
#print axioms no_power_drift
#print axioms no_log_drift

/-! ## Pairing opposite sign sequences

This rules out uniform multiplicative contraction even without the
one-step expansion test, provided V cannot drop by an unbounded factor
as the argument increases in the progression 1 mod 2^(K+1).
-/

lemma paired {V : ℕ → ℝ} {K N a : ℕ} {b : ℝ}
    (hpos : ∀ t ≥ N, 0 ≤ V (start K 0 t))
    (hl : ∀ t ≥ N, a ≤ t → b ≤ V (start K 0 t))
    (m t s : ℕ) (ht : N ≤ t) (hs : N ≤ s)
    (ha : a*a ≤ (4^m*t)*(4^m*s)) :
    b ≤ avg V m (start K m t) + avg V m (start K m s) := by
  induction m generalizing t s with
  | zero =>
    simp only [pow_zero, one_mul] at ha
    rw [avg, avg]
    rcases le_or_gt a t with hat | hat
    · exact le_add_of_le_of_nonneg (hl t ht hat) (hpos s hs)
    · have has : a ≤ s := by
        by_contra! h
        exact ha.not_gt (Nat.mul_lt_mul_of_lt_of_lt hat h)
      exact le_add_of_nonneg_of_le (hpos t ht) (hl s hs has)
  | succ m ih =>
    rw [avg, avg, (start_split K m t).1, (start_split K m t).2,
      (start_split K m s).1, (start_split K m s).2]
    have hx : a*a ≤ (4^m*(6*t))*(4^m*(3*s)) :=
      ha.trans (by rw [pow_succ]; nlinarith [Nat.zero_le (4^m * 4^m * t * s)])
    have hy : a*a ≤ (4^m*(3*t))*(4^m*(6*s)) :=
      ha.trans (by rw [pow_succ]; nlinarith [Nat.zero_le (4^m * 4^m * t * s)])
    linarith [ih (6*t) (3*s) (by omega) (by omega) hx,
              ih (3*t) (6*s) (by omega) (by omega) hy]

lemma bound_tail {V : ℕ → ℝ} {K N s : ℕ} {p : ℝ}
    (h : ∀ t ≥ N, avg V s (start K s t) ≤ p * V (start K s t))
    (m t : ℕ) (ht : N ≤ t) :
    avg V (m+s) (start K (m+s) t) ≤ p * avg V m (start K (m+s) t) := by
  induction m generalizing t with
  | zero => simpa only [zero_add, avg] using h t ht
  | succ m ih =>
    rw [Nat.succ_add, avg, avg, (start_split K (m+s) t).1, (start_split K (m+s) t).2]
    linarith [ih (6*t) (by omega), ih (3*t) (by omega)]

lemma repeated {V : ℕ → ℝ} {N : ℕ} {q : ℝ} (hq : 0 ≤ q) (K m : ℕ)
    (h : ∀ n : ℕ, N ≤ n → n % 2 = 1 → avg V m n ≤ q * V n)
    (r t : ℕ) (ht : N ≤ t) :
    avg V (r*m) (start K (r*m) t) ≤ q^r * V (start K (r*m) t) := by
  induction r generalizing t with
  | zero => simp [avg]
  | succ r ih =>
    rw [Nat.succ_mul, Nat.add_comm (r*m), pow_succ, mul_assoc]
    exact (bound_tail ih m t ht).trans
      (mul_le_mul_of_nonneg_left (h _ (ht.trans (start_gt ..).le) (start_odd ..)) (by positivity))

/-- A necessary unbounded downward variation on every dyadic progression
through 1. This includes the no-go theorem for eventually increasing
positive potentials, or any bounded-factor perturbation of one. -/
theorem no_bounded_drop_drift (V : ℕ → ℝ) (K m N : ℕ) (C q : ℝ)
    (hC : 0 < C) (hq : 0 ≤ q) (hq' : q < 1)
    (hpos : ∀ t ≥ N, 0 < V (start K 0 t))
    (hcomp : ∀ a ≥ N, ∀ t ≥ a, V (start K 0 a) ≤ C * V (start K 0 t)) :
    ¬ ∀ n : ℕ, N ≤ n → n % 2 = 1 → avg V m n ≤ q * V n := by
  intro h
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1/(2*C)) hq'
  let a := 4^(r*m) * N
  have ha : N ≤ a := Nat.le_mul_of_pos_left _ (by positivity)
  have hl : ∀ t ≥ N, a ≤ t → V (start K 0 a)/C ≤ V (start K 0 t) := by
    intro t _ ht
    exact (div_le_iff₀ hC).mpr (by rw [mul_comm]; exact hcomp _ ha _ ht)
  have low := paired (fun t ht => (hpos t ht).le) hl (r*m) N N le_rfl le_rfl le_rfl
  have high := repeated hq K m h r N le_rfl
  rw [show start K (r*m) N = start K 0 a by dsimp [start, a]; ring] at low high
  have hlt := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity : 0 < 2*C)).mp hr)
    (hpos a ha)
  have hle := (div_le_iff₀ hC).mp low
  linarith [mul_le_mul_of_nonneg_right high hC.le]

#print axioms no_bounded_drop_drift

/-! ## Exact Foster reduction for the actual chain

We use the finite-tree definition of survival probability. Since 1 is
absorbing, the probability of avoiding 1 up to time t is the probability
of ending outside 1. Its limit is a bounded harmonic function.
-/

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

lemma harmonic_bound {V : ℕ → ℝ} {b e : ℝ}
    (h : ∀ n : ℕ, n % 2 = 1 → escape n ≤ b + e * V n)
    (m n : ℕ) (hn : n % 2 = 1) : escape n ≤ b + e * avg V m n := by
  induction m generalizing n with
  | zero => rw [avg]; exact h _ hn
  | succ m ih =>
    rw [avg, harmonic n]
    linarith [ih _ (next_odd hn).1, ih _ (next_odd hn).2]

/-- Uniform additive drift excludes an escape probability above the
maximum in the finite set. The error bound decreases by e*d per block. -/
lemma maximum_bound (V : ℕ → ℝ) (m N : ℕ) (d : ℝ) (hd : 0 < d)
    (hv : ∀ n : ℕ, n % 2 = 1 → 0 ≤ V n)
    (drift : ∀ n : ℕ, n % 2 = 1 → N < n → avg V m n ≤ V n - d)
    (b : ℝ) (hb : 0 ≤ b) (small : ∀ n : ℕ, n % 2 = 1 → n ≤ N → escape n ≤ b)
    (n : ℕ) (hn : n % 2 = 1) : escape n ≤ b := by
  by_contra! h
  let e := (escape n - b) / (V n + 1)
  have he : 0 < e := div_pos (sub_pos.mpr h) (by linarith [hv n hn])
  have aux (i : ℕ) : ∀ x : ℕ, x % 2 = 1 →
      escape x ≤ b + max 0 (1 - (i:ℝ)*e*d) + e * V x := by
    induction i with
    | zero =>
      intro x hx
      norm_num
      linarith [(escape_bounds x).2, mul_nonneg he.le (hv x hx)]
    | succ i ih =>
      intro x hx
      push_cast
      have hm := le_max_left (0:ℝ) (1-((i:ℝ)+1)*e*d)
      rcases le_or_gt x N with hle | hgt
      · linarith [small x hx hle, mul_nonneg he.le (hv x hx)]
      · have hu := harmonic_bound ih m x hx
        have hd' := mul_le_mul_of_nonneg_left (drift x hx hgt) he.le
        rcases le_total (1 - (i:ℝ)*e*d) 0 with hi | hi
        · rw [max_eq_left hi] at hu
          linarith [mul_pos he hd]
        · rw [max_eq_right hi] at hu
          linarith [le_max_right (0:ℝ) (1-((i:ℝ)+1)*e*d)]
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / (e*d))
  have hj := (div_lt_iff₀ (mul_pos he hd)).mp hi
  have hlast := aux i n hn
  rw [max_eq_left (by linarith : 1 - (i:ℝ)*e*d ≤ 0)] at hlast
  have heq : e * (V n + 1) = escape n - b :=
    div_mul_cancel₀ _ (by linarith [hv n hn])
  linarith

/-- Exact Foster criterion. For each odd start, the probability of
not having hit 1 by time t tends to zero. -/
theorem foster_additive (V : ℕ → ℝ) (m N : ℕ) (d : ℝ) (hd : 0 < d)
    (hv : ∀ n : ℕ, n % 2 = 1 → 0 ≤ V n)
    (drift : ∀ n : ℕ, n % 2 = 1 → N < n → avg V m n ≤ V n - d)
    (n : ℕ) (hn : n % 2 = 1) : Tendsto (fun t => avg outside t n) atTop (𝓝 0) := by
  classical
  let S := (Finset.range (N+2)).filter (fun x => x % 2 = 1)
  have hS : S.Nonempty := ⟨1, by simp [S]⟩
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image S escape hS
  have small (x : ℕ) (hx : x % 2 = 1) (hle : x ≤ N) : escape x ≤ escape a :=
    hm x (by simp [S, hx]; omega)
  have upper := maximum_bound V m N d hd hv drift _ (escape_bounds a).1 small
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

theorem foster_multiplicative (V : ℕ → ℝ) (m N : ℕ) (δ c : ℝ)
    (hd : 0 < δ) (hc : 0 < c) (hv : ∀ n : ℕ, n % 2 = 1 → 0 ≤ V n)
    (lower : ∀ n : ℕ, n % 2 = 1 → N < n → c ≤ V n)
    (drift : ∀ n : ℕ, n % 2 = 1 → N < n → avg V m n ≤ (1-δ)*V n)
    (n : ℕ) (hn : n % 2 = 1) : Tendsto (fun t => avg outside t n) atTop (𝓝 0) := by
  apply foster_additive V m N (δ*c) (mul_pos hd hc) hv _ n hn
  intro x hx hN
  linarith [drift x hx hN, mul_le_mul_of_nonneg_left (lower x hx hN) hd.le]

#print axioms foster_additive
#print axioms foster_multiplicative

/-! ## Exact optimum for the homogeneous residue inequalities

For positive y = 3n ± 1, the factor below is (3 / 2^v₂(y))^a.
The operator keeps the true trajectory for every sign string, ignoring
only the affine ±1 in the multiplicative factors.
-/

noncomputable def factor (a : ℝ) (y : ℕ) := (3 * (strip y : ℝ) / (y : ℝ)) ^ a

noncomputable def coeff (a : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => f n
  | m+1, n => (factor a (3*n-1) * coeff a f m (minus n) +
              factor a (3*n+1) * coeff a f m (plus n)) / 2

noncomputable def rate (a : ℝ) : ℝ := ((3/2:ℝ)^a + (3/4:ℝ)^a)/2

lemma rate_gt {a : ℝ} (ha : 0 < a) : 1 < rate a := by
  have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (1:ℝ) < (3/2)*(3/4)) ha
  rw [Real.one_rpow, Real.mul_rpow (by norm_num) (by norm_num)] at h
  have hp : 0 < (3/2:ℝ)^a := by positivity
  have hq : 0 < (3/4:ℝ)^a := by positivity
  unfold rate
  nlinarith [sq_nonneg ((3/2:ℝ)^a - (3/4:ℝ)^a)]

lemma factor_bound {d y : ℕ} (hd : 0 < d) (hy : 0 < y) (hb : d * strip y ≤ y)
    {a : ℝ} (ha : 0 < a) : factor a y ≤ (3/(d:ℝ))^a := by
  unfold factor
  apply Real.rpow_le_rpow (by positivity) _ ha.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : (d:ℝ) * (strip y : ℝ) ≤ y := by exact_mod_cast hb
  linarith

lemma compress2 {y : ℕ} (hy : 0 < y) (he : y % 2 = 0) : 2 * strip y ≤ y := by
  have h : y = 2*(y/2) := by omega
  conv => lhs; arg 2; arg 1; rw [h]
  rw [strip_twice (by omega)]
  have := (strip_properties (y/2) (by omega)).2
  omega

lemma compress4 {y : ℕ} (hy : 0 < y) (he : y % 4 = 0) : 4 * strip y ≤ y := by
  have h : y = 2*(y/2) := by omega
  conv => lhs; arg 2; arg 1; rw [h]
  rw [strip_twice (by omega)]
  have := compress2 (y := y/2) (by omega) (by omega)
  omega

lemma factor_sum {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : n % 2 = 1) :
    factor a (3*n-1) + factor a (3*n+1) ≤ 2 * rate a := by
  have hl : 0 < 3*n-1 := by omega
  have hr : 0 < 3*n+1 := by omega
  unfold rate
  by_cases h : (3*n-1) % 4 = 0
  · have h1 := factor_bound (by decide) hl (compress4 hl h) ha
    have h2 := factor_bound (by decide) hr (compress2 hr (by omega)) ha
    push_cast at h1 h2
    linarith
  · have h1 := factor_bound (by decide) hl (compress2 hl (by omega)) ha
    have h2 := factor_bound (by decide) hr (compress4 hr (by omega)) ha
    push_cast at h1 h2
    linarith

/-- Constant weights work at this factor on every residue. -/
lemma coeff_upper {a : ℝ} (ha : 0 < a) (m n : ℕ) (hn : n % 2 = 1) :
    coeff a (fun _ => 1) m n ≤ rate a ^ m := by
  induction m generalizing n with
  | zero => simp [coeff]
  | succ m ih =>
    have hl := mul_le_mul_of_nonneg_left (ih _ (next_odd hn).1)
      (by unfold factor; positivity : 0 ≤ factor a (3*n-1))
    have hr := mul_le_mul_of_nonneg_left (ih _ (next_odd hn).2)
      (by unfold factor; positivity : 0 ≤ factor a (3*n+1))
    have h : 0 < rate a := lt_trans zero_lt_one (rate_gt ha)
    rw [coeff, pow_succ]
    linarith [mul_le_mul_of_nonneg_right (factor_sum ha hn) (pow_pos h m).le]

lemma exact_factor {d y : ℕ} (hd : 0 < d) (hy : 0 < y) (he : d * strip y = y)
    (a : ℝ) : factor a y = (3/(d:ℝ))^a := by
  unfold factor
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have hc : (d:ℝ) * (strip y : ℝ) = y := by exact_mod_cast he
  linarith

lemma coeff_start (a : ℝ) (K m t : ℕ) (c : ℕ → ℝ) :
    coeff a (fun x => c (x % 2^K)) m (start K m t) = rate a ^ m * c (1 % 2^K) := by
  induction m generalizing t with
  | zero => simp [coeff, start_mod]
  | succ m ih =>
    have hd : 2 * minus (start K (m+1) t) = 3 * start K (m+1) t - 1 := by
      rw [(start_split K m t).1, Nat.eq_sub_of_add_eq (by unfold start; ring :
        2 * start K m (6*t) + 1 = 3 * start K (m+1) t)]
    have he : 4 * plus (start K (m+1) t) = 3 * start K (m+1) t + 1 := by
      rw [(start_split K m t).2]; unfold start; ring
    have hn := start_gt K (m+1) t
    have hl := exact_factor (by decide) (by omega) (show
      2 * strip (3*start K (m+1) t-1) = _ from hd) a
    have hr := exact_factor (by decide) (by omega) (show
      4 * strip (3*start K (m+1) t+1) = _ from he) a
    rw [coeff, hl, hr, (start_split K m t).1, (start_split K m t).2, ih, ih, pow_succ]
    push_cast
    unfold rate
    ring

/-- The least possible uniform factor, even when restricted to large n.
The start class alone forces the optimum, and constant weights achieve it. -/
theorem optimal_factor (K m N : ℕ) (a : ℝ) (ha : 0 < a) :
    IsLeast {q : ℝ | ∃ c : ℕ → ℝ, (∀ r, 0 < c r) ∧
      ∀ n ≥ N, n % 2 = 1 →
        coeff a (fun x => c (x % 2^K)) m n ≤ q * c (n % 2^K)} (rate a ^ m) := by
  constructor
  · exact ⟨fun _ => 1, fun _ => zero_lt_one, fun n _ hn => by simpa using coeff_upper ha m n hn⟩
  · rintro q ⟨c, hc, h⟩
    have hw := h _ (start_gt K m N).le (start_odd ..)
    rw [coeff_start, start_mod] at hw
    exact le_of_mul_le_mul_right hw (hc _)

#print axioms rate_gt
#print axioms optimal_factor

/-! ## A stronger obstruction for valuation-dependent weights

Even a weak supermartingale inequality is impossible if a potential has
a power lower bound on finitely many consecutive shells around 1 and a
matching upper bound on a neighborhood of 3. No comparison is required
on the deeper shells. We propagate a lower bound to those shells, then
pull it back by the minus branch from 3 mod 8.
-/

def offset (K k u : ℕ) := 2^(K+1+k) * u

lemma offset_odd (K k u : ℕ) : (1 + offset K k u) % 2 = 1 := by
  unfold offset
  rw [pow_add, pow_succ', mul_assoc, mul_assoc, Nat.add_mul_mod_self_left]

lemma offset_size {K k u : ℕ} (hu : u % 2 = 1) : K ≤ offset K k u := by
  have h : K+1+k < 2^(K+1+k) := Nat.lt_two_pow_self
  exact le_trans (by omega : K ≤ 2^(K+1+k)) (Nat.le_mul_of_pos_right _ (by omega))

lemma offset_split (K k u : ℕ) :
    minus (1 + offset K (k+2) u) = 1 + offset K (k+1) (3*u) ∧
    plus (1 + offset K (k+2) u) = 1 + offset K k (3*u) := by
  have h : offset K k u % 2 = 0 := by have := offset_odd K k u; omega
  rw [show offset K (k+2) u = 4 * offset K k u by unfold offset; ring,
    (split h).1, (split h).2]
  unfold offset
  constructor <;> ring

lemma shell_block {K : ℕ} {V : ℕ → ℝ} {a p : ℝ} (l k u : ℕ) (hu : u % 2 = 1)
    (hk : 2*l ≤ k)
    (hlow : ∀ j, j+l ≤ k → k ≤ j+2*l → ∀ v, v % 2 = 1 →
      p * (offset K j v : ℝ)^a ≤ V (1+offset K j v)) :
    p * rate a ^ l * (offset K k u : ℝ)^a ≤ avg V l (1+offset K k u) := by
  induction l generalizing k u with
  | zero =>
    simpa [avg] using hlow k (by omega) (by omega) u hu
  | succ l ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    have hl := ih (k+1) (3*u) (by omega) (by omega)
      (fun j hj hj' => hlow j (by omega) (by omega))
    have hr := ih k (3*u) (by omega) (by omega)
      (fun j hj hj' => hlow j (by omega) (by omega))
    have hx : (offset K (k+1) (3*u) : ℝ) = 3/2 * (offset K (k+2) u : ℝ) := by
      unfold offset; push_cast; ring
    have hy : (offset K k (3*u) : ℝ) = 3/4 * (offset K (k+2) u : ℝ) := by
      unfold offset; push_cast; ring
    rw [hx, Real.mul_rpow (by norm_num) (by positivity)] at hl
    rw [hy, Real.mul_rpow (by norm_num) (by positivity)] at hr
    rw [avg, (offset_split K k u).1, (offset_split K k u).2, pow_succ]
    unfold rate at *
    linarith

lemma shell_amplify {V : ℕ → ℝ} {K m : ℕ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (floorV : ∀ j < 2*(m+1), ∀ u, u % 2 = 1 →
      c * (offset K j u : ℝ)^a ≤ V (1+offset K j u))
    (drift : ∀ n : ℕ, K ≤ n → n % 2 = 1 → avg V (m+1) n ≤ V n)
    (k u r : ℕ) (hu : u % 2 = 1) (hk : 2*(m+1)*r ≤ k) :
    c * rate a ^ r * (offset K k u : ℝ)^a ≤ V (1+offset K k u) := by
  induction k using Nat.strong_induction_on generalizing u r with
  | h k ih =>
    by_cases h : k < 2*(m+1)
    · have hr : r = 0 := by
        by_contra! hne
        have := Nat.le_mul_of_pos_right (2*(m+1)) (by omega : 0 < r)
        omega
      simpa [hr] using floorV k h u hu
    have hj : 2*(m+1)*(r-1) ≤ k - 2*(m+1) := by
      rw [Nat.mul_sub, mul_one]
      omega
    have block := shell_block (K := K) (V := V) (a := a) (p := c * rate a ^ (r-1))
      (m+1) k u hu (by omega)
      (fun j hj1 hj2 v hv => ih j (by omega) v (r-1) hv (by omega))
    have hK : K ≤ 1 + offset K k u := (offset_size hu).trans (Nat.le_add_left ..)
    have hg := drift _ hK (offset_odd K k u)
    refine le_trans ?_ (block.trans hg)
    rw [mul_assoc c (rate a ^ (r-1)), ← pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (rate_gt ha).le (by omega)) hc.le) (by positivity)

lemma enter_shell (K k : ℕ) :
    minus (3 + 8*offset K k 1) = 1 + offset K k 3 := by
  unfold minus
  have he : 3 * (3 + 8*offset K k 1) - 1 = 2*(2*(2*(1 + offset K k 3))) := by
    have hh : offset K k 3 = 3*offset K k 1 := by unfold offset; ring
    omega
  rw [he, strip_twice (by omega), strip_twice (by omega), strip_twice (by omega),
    strip_odd (offset_odd ..)]

lemma avg_nonneg {V : ℕ → ℝ} (hv : ∀ n : ℕ, n % 2 = 1 → 0 ≤ V n)
    (l n : ℕ) (hn : n % 2 = 1) : 0 ≤ avg V l n := by
  induction l generalizing n with
  | zero => exact hv n hn
  | succ l ih =>
    rw [avg]
    exact div_nonneg (add_nonneg (ih _ (next_odd hn).1) (ih _ (next_odd hn).2)) (by norm_num)

/-- A matching upper bound is needed only at a particular sequence tending
2-adically to 3, and the lower bound only on 2(m+1) shallow shells. -/
theorem no_shell_drift {V : ℕ → ℝ} {K m : ℕ} {a c C : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (hv : ∀ n : ℕ, n % 2 = 1 → 0 ≤ V n)
    (floorV : ∀ j < 2*(m+1), ∀ u, u % 2 = 1 →
      c * (offset K j u : ℝ)^a ≤ V (1+offset K j u))
    (ceilV : ∀ k, V (3+8*offset K k 1) ≤ C * (offset K k 1 : ℝ)^a) :
    ¬ ∀ n : ℕ, K ≤ n → n % 2 = 1 → avg V (m+1) n ≤ V n := by
  intro drift
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (2*C/c) (rate_gt ha)
  let k := 2*(m+1)*r + 2*m
  have block := shell_block (K := K) (V := V) (a := a) (p := c * rate a ^ r)
    m k 3 (by decide) (by dsimp [k]; omega) (fun j _ hj v hvo =>
      shell_amplify ha hc floorV drift j v r hvo (by dsimp [k] at hj; omega))
  have hn : (3+8*offset K k 1) % 2 = 1 := by omega
  have hN : K ≤ 3+8*offset K k 1 := by
    have := offset_size (K := K) (k := k) (u := 1) (by decide)
    omega
  have h := (drift _ hN hn).trans (ceilV k)
  rw [avg, enter_shell] at h
  have hp := avg_nonneg hv m _ (next_odd hn).2
  have hrate : 1 ≤ rate a ^ m := one_le_pow₀ (rate_gt ha).le
  have hlo : (offset K k 1 : ℝ)^a ≤ (offset K k 3 : ℝ)^a := by
    apply Real.rpow_le_rpow (by positivity) _ ha.le
    exact_mod_cast (show offset K k 1 ≤ offset K k 3 from Nat.mul_le_mul_left _ (by decide : 1 ≤ 3))
  have hr' : 2 * C < c * rate a ^ r := by
    rw [mul_comm c]; exact (div_lt_iff₀ hc).mp hr
  have hlt : 2*C * (offset K k 1 : ℝ)^a <
      c * rate a ^ r * rate a ^ m * (offset K k 3 : ℝ)^a := by
    have hpos : 0 < (offset K k 1 : ℝ)^a := by unfold offset; positivity
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (hr'.trans_le (le_mul_of_one_le_right (by linarith) hrate)) hlo
      (by linarith) (hpos.trans_le hlo)
  linarith

#print axioms no_shell_drift

/-- A weight may depend arbitrarily on *both* exact valuations. The
factorizations with odd cofactors specify those valuations without
choosing a convention for v₂(0). Only the formula at large odd n matters. -/
theorem no_two_valuation_drift (V : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (a : ℝ) (m N : ℕ)
    (ha : 0 < a) (hw : ∀ i j, 0 < w i j)
    (hv : ∀ n : ℕ, n % 2 = 1 → 0 ≤ V n)
    (formula : ∀ n ≥ N, ∀ i j u v : ℕ, u % 2 = 1 → v % 2 = 1 →
      n = 1 + 2^i * u → n+1 = 2^j * v → V n = w i j * (n:ℝ)^a) :
    ¬ ∀ n : ℕ, N ≤ n → n % 2 = 1 → avg V (m+1) n ≤ V n := by
  intro H
  let K := N + 2
  let S := Finset.range (2*(m+1))
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image S (fun i => w (K+1+i) 1)
    (show S.Nonempty from ⟨0, Finset.mem_range.mpr (by omega)⟩)
  refine no_shell_drift (K := K) (m := m) (V := V) (C := w 1 2 * (11:ℝ)^a)
    ha (hw (K+1+j) 1) (mul_pos (hw 1 2) (by positivity)) hv ?_ ?_
    (fun n h => H n (by dsimp [K] at h; omega))
  · intro i hi u hu
    have hN : N ≤ 1 + offset K i u := by
      have := offset_size (K := K) (k := i) hu
      dsimp [K] at *
      omega
    have he : offset K i u = 4 * (2^(N+1+i) * u) := by
      unfold offset K
      ring
    have hform := formula _ hN (K+1+i) 1 u (1+2*(2^(N+1+i)*u)) hu (by omega)
      rfl (by norm_num; omega)
    rw [hform]
    exact mul_le_mul (hmin i (Finset.mem_range.mpr hi))
      (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) ha.le)
      (by positivity) (hw ..).le
  · intro k
    let t := offset K k 1
    have ht : K ≤ t := offset_size (by decide : 1%2=1)
    have hn : N ≤ 3+8*t := by dsimp [K] at ht; omega
    have hform := formula _ hn 1 2 (1+4*t) (1+2*t) (by omega) (by omega)
      (by norm_num; omega) (by norm_num; omega)
    change V (3+8*t) ≤ w 1 2 * (11:ℝ)^a * (t:ℝ)^a
    rw [hform, mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (hw ..).le
    have h1 : (1:ℝ) ≤ t := by exact_mod_cast (by dsimp [K] at ht; omega : 1 ≤ t)
    apply Real.rpow_le_rpow (by positivity) _ ha.le
    push_cast
    linarith

#print axioms no_two_valuation_drift

/-- A purely rational lower certificate for a sample exponent. -/
theorem eighth_rate : (4033:ℝ)/4000 < rate (1/8) := by
  have root {x p : ℝ} (hx : 0 < x) (hp : p^8 < x) : p < x^(1/8:ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 8 (by positivity)
    rw [← Real.rpow_natCast (x^(1/8:ℝ)), ← Real.rpow_mul hx.le, show (1/8:ℝ) * (8:ℕ) = 1 by norm_num, Real.rpow_one]
    exact hp
  have h1 := root (x := 3/2) (p := 10519/10000) (by norm_num) (by norm_num)
  have h2 := root (x := 3/4) (p := 9646/10000) (by norm_num) (by norm_num)
  unfold rate
  linarith

#print axioms eighth_rate
end Althofer
