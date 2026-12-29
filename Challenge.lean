/-! # Who will meet Dot? The claims, and nothing else

This page is all a reader has to judge. The proofs are in `Relay.lean`. `lake comparator` checks that they prove exactly
what is written here, and that they rest on no more than `propext` and `Quot.sound`, two of Lean's standard axioms.

To know the timetable is to make the rule for it: first the timetable, then the rule (claim 1). Not to know it is to have
one rule for every timetable: first the rule, then the timetable (claims 2, 3 and 5). In claim 4 the rule may be made for
the people whom `a` meets, but not for who then meets `d`. -/

namespace Relay

/-- A timetable: the meetings among some people, kept like a log, the newest first. `(u, v)` means that `u` can hand something
to `v` at that moment, so a two-way meeting is two entries. The people `P` can be anything; `Fin n` is exactly `n` people. -/
abbrev Timetable (P : Type) := List (P × P)

/-- A journey: a chain of meetings, in time order, that leads from `a` to `b`. -/
inductive Journey {P : Type} (a : P) : Timetable P → P → Prop
  | start : Journey a [] a
  | wait {s : Timetable P} {b : P} (m : P × P) : Journey a s b → Journey a (m :: s) b
  | hop {s : Timetable P} {u : P} (v : P) : Journey a s u → Journey a ((u, v) :: s) v

/-- A rule for passing on a message that `a` has. Who holds a copy may depend on all the meetings so far, anybody's, but not
on those still to come. A new holder must just have met an old one. Copies may be dropped at any time. Every entry of the
list is a copy. -/
structure Rule {P : Type} (a : P) where
  holders : Timetable P → List P
  start : ∀ w, w ∈ holders [] → w = a
  meet : ∀ u v s w, w ∈ holders ((u, v) :: s) → w ∈ holders s ∨ (w = v ∧ u ∈ holders s)

/-- Does `d` hold a copy at any moment of the timetable? -/
def Rule.reaches {P : Type} [DecidableEq P] {a : P} (R : Rule a) (d : P) : Timetable P → Bool
  | [] => d ∈ R.holders []
  | m :: s => d ∈ R.holders (m :: s) || R.reaches d s

/-- **1. With the timetable, one copy is enough.** Some rule, made for the timetable `s`, ends with its single copy at `b`
exactly when a journey leads from `a` to `b`. -/
theorem one_copy_is_enough {P : Type} [DecidableEq P] (a b : P) (s : Timetable P) :
    (∃ R : Rule a, (∀ t, (R.holders t).length ≤ 1) ∧ b ∈ R.holders s) ↔ Journey a s b := sorry

/-- **2. Without it, limited copies cannot promise.** Among `L + 2` people or more, take any rule that never has more than `L`
copies, made if you like for just this sender `a` and this addressee `d`: on some timetable of `L + 1` meetings a journey
leads to `d`, and `d` never holds a copy. -/
theorem limited_copies_cannot_promise {n L : Nat} (people : L + 2 ≤ n) {a d : Fin n} (different : a ≠ d) (R : Rule a)
    (limit : ∀ s, (R.holders s).length ≤ L) :
    ∃ s, s.length = L + 1 ∧ Journey a s d ∧ ¬ R.reaches d s := sorry

/-- **3. That number is exact.** Among `L + 1` people or fewer, `L` being at least 1, some rule that never has more than `L`
copies reaches everybody who can be reached, on every timetable. -/
theorem enough_for_a_small_group {n L : Nat} (people : n ≤ L + 1) (one : 1 ≤ L) (a : Fin n) :
    ∃ R : Rule a, (∀ s, (R.holders s).length ≤ L) ∧ ∀ s d, Journey a s d → R.reaches d s := sorry

/-- **4. With dice, the best chance is `L` in `k + 1`.** Let `a` meet the `k` people on the list `met`, one after another,
and then let one of these `k + 1` meet `d`. A rule that throws dice is a list of rules, one for each of the `N` ways they
can fall, all equally likely. With at most `L ≤ k + 1` copies, some such rule reaches `d` in at least `m` of the `N` ways,
whoever it is that meets `d` (the same one however the dice fall), exactly when `m / N ≤ L / (k + 1)`. -/
theorem the_best_chance {P : Type} [DecidableEq P] {a d : P} (met : List P) (different : (d :: a :: met).Nodup) {L : Nat}
    (few : L ≤ met.length + 1) (m N : Nat) :
    (∃ dice : List (Rule a), dice.length = N ∧ (∀ R ∈ dice, ∀ s, (R.holders s).length ≤ L) ∧
      ∀ u ∈ a :: met, m ≤ dice.countP (·.reaches d ((u, d) :: met.map (a, ·)))) ↔
    m * (met.length + 1) ≤ L * N := sorry

/-- **5. Until `d` can be reached, copying at every meeting is the only sure way.** Some rule always leaves a copy with
everybody who can be reached, and a rule that never misses `d` has to do the same for as long as `d` cannot be reached. -/
theorem copying_is_the_only_sure_way {P : Type} [DecidableEq P] (a : P) :
    (∃ R : Rule a, ∀ s u, u ∈ R.holders s ↔ Journey a s u) ∧
    ∀ (R : Rule a) (d : P), (∀ s, Journey a s d → R.reaches d s) →
      ∀ s u, ¬ Journey a s d → (u ∈ R.holders s ↔ Journey a s u) := sorry

end Relay
