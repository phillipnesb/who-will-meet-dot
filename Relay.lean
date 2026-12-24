/-! # When can a relay promise delivery?

A message moves only when two people meet. A timetable is a list of meetings. `(u, v)` means that `u` can
hand something to `v` at that moment, so a two-way meeting is two entries. Meetings are instants, one after
another. The list is kept like a log, newest meeting first.

With the timetable known, one copy is enough wherever a way exists (`promise_iff`). Without it, no rule that
keeps to a limited number of copies can promise delivery (`limited_copies_cannot_promise`).

Lean 4.14.0, core only: no library, no `sorry`, no axiom of choice. `python check.py` checks all of it. -/
namespace Relay

abbrev Meeting := Nat × Nat

/-- A chain of meetings, in time order, that leads from `a` to `b`. -/
inductive Journey (a : Nat) : List Meeting → Nat → Prop
  | start : Journey a [] a
  | wait {s : List Meeting} {b : Nat} (m : Meeting) : Journey a s b → Journey a (m :: s) b
  | hop {s : List Meeting} {u : Nat} (v : Nat) : Journey a s u → Journey a ((u, v) :: s) v

/-- The forecast: go through the timetable once, keeping a list of every device a copy could be on. -/
def reached (a : Nat) : List Meeting → List Nat
  | [] => [a]
  | (u, v) :: s =>
    let r := reached a s
    if u ∈ r then v :: r else r

theorem mem_reached_cons {a u v b : Nat} {s : List Meeting} :
    b ∈ reached a ((u, v) :: s) ↔ b ∈ reached a s ∨ (b = v ∧ u ∈ reached a s) := by
  simp only [reached]
  by_cases h : u ∈ reached a s
  · rw [if_pos h]
    constructor
    · intro hb
      cases hb with
      | head => exact Or.inr ⟨rfl, h⟩
      | tail _ hb => exact Or.inl hb
    · intro hb
      cases hb with
      | inl hb => exact List.mem_cons_of_mem _ hb
      | inr hb => rw [hb.1]; exact List.mem_cons_self _ _
  · rw [if_neg h]
    exact ⟨Or.inl, fun hb => hb.elim id (fun hb => absurd hb.2 h)⟩

/-- 1. The forecast says yes exactly when a chain of meetings in time order exists. -/
theorem forecast_iff (a : Nat) : ∀ (s : List Meeting) (b : Nat), b ∈ reached a s ↔ Journey a s b
  | [], b => by
    constructor
    · intro h
      have e : b = a := List.mem_singleton.1 h
      subst e; exact .start
    · intro h; cases h; exact List.mem_singleton.2 rfl
  | (u, v) :: s, b => by
    constructor
    · intro h
      cases mem_reached_cons.1 h with
      | inl h => exact .wait _ ((forecast_iff a s b).1 h)
      | inr h => rw [h.1]; exact .hop _ ((forecast_iff a s u).1 h.2)
    · intro h
      cases h with
      | wait _ h => exact mem_reached_cons.2 (Or.inl ((forecast_iff a s b).2 h))
      | hop _ h => exact mem_reached_cons.2 (Or.inr ⟨rfl, (forecast_iff a s u).2 h⟩)

/-- Any way at all of passing a message on. After each meeting a device may hold it only if it held it
already, or if it has just met a holder. Planning, guessing, dropping copies and knowing the future are
all allowed. -/
inductive Run (a : Nat) : List Meeting → (Nat → Prop) → Prop
  | start : Run a [] (fun w => w = a)
  | meet {s : List Meeting} {H : Nat → Prop} (u v : Nat) (H' : Nat → Prop) : Run a s H →
      (∀ w, H' w → H w ∨ (w = v ∧ H u)) → Run a ((u, v) :: s) H'

/-- 2. Where the forecast says no, no way of passing the message on can deliver it. -/
theorem nothing_beats_the_forecast {a : Nat} {s : List Meeting} {H : Nat → Prop} (r : Run a s H) :
    ∀ b, H b → b ∈ reached a s := by
  induction r with
  | start => intro b h; exact List.mem_singleton.2 h
  | meet u v H' _ law ih =>
    intro b h
    cases law b h with
    | inl h => exact mem_reached_cons.2 (Or.inl (ih b h))
    | inr h => exact mem_reached_cons.2 (Or.inr ⟨h.1, ih u h.2⟩)

/-- One single copy, handed over at the meetings marked `true`. The value is who holds it at the end. -/
def carry (a : Nat) : List (Meeting × Bool) → Nat
  | [] => a
  | ((u, v), go) :: p =>
    let x := carry a p
    if go = true ∧ x = u then v else x

/-- The plan the forecast gives: which meetings to use so that the copy ends at `b`. -/
def route (a : Nat) : List Meeting → Nat → List (Meeting × Bool)
  | [], _ => []
  | (u, v) :: s, b =>
    if b ∈ reached a s then ((u, v), false) :: route a s b else ((u, v), true) :: route a s u

theorem route_keeps_timetable (a : Nat) : ∀ (s : List Meeting) (b : Nat), (route a s b).map Prod.fst = s
  | [], _ => rfl
  | (u, v) :: s, b => by
    simp only [route]
    by_cases h : b ∈ reached a s
    · rw [if_pos h, List.map_cons, route_keeps_timetable a s b]
    · rw [if_neg h, List.map_cons, route_keeps_timetable a s u]

/-- 3. Where the forecast says yes, one single copy following the plan is certain to arrive. -/
theorem one_copy_is_enough (a : Nat) : ∀ (s : List Meeting) (b : Nat), b ∈ reached a s →
    carry a (route a s b) = b
  | [], b, h => (List.mem_singleton.1 h).symm
  | (u, v) :: s, b, h => by
    simp only [route]
    by_cases hb : b ∈ reached a s
    · rw [if_pos hb]
      simp only [carry]
      rw [if_neg (fun c => Bool.noConfusion c.1)]
      exact one_copy_is_enough a s b hb
    · rw [if_neg hb]
      cases mem_reached_cons.1 h with
      | inl h => exact absurd h hb
      | inr h =>
        show (if true = true ∧ carry a (route a s u) = u then v else carry a (route a s u)) = b
        rw [if_pos ⟨rfl, one_copy_is_enough a s u h.2⟩]
        exact h.1.symm

theorem one_copy_stays_inside (a : Nat) : ∀ p : List (Meeting × Bool),
    carry a p ∈ reached a (p.map Prod.fst)
  | [] => List.mem_singleton.2 rfl
  | ((u, v), go) :: p => by
    have ih := one_copy_stays_inside a p
    simp only [carry, List.map_cons]
    by_cases h : go = true ∧ carry a p = u
    · rw [if_pos h]
      exact mem_reached_cons.2 (Or.inr ⟨rfl, h.2 ▸ ih⟩)
    · rw [if_neg h]
      exact mem_reached_cons.2 (Or.inl ih)

/-- 4. The two together: delivery can be promised ahead of time exactly when the forecast says yes. -/
theorem promise_iff (a : Nat) (s : List Meeting) (b : Nat) :
    (∃ p : List (Meeting × Bool), p.map Prod.fst = s ∧ carry a p = b) ↔ b ∈ reached a s := by
  constructor
  · intro ⟨p, hs, hb⟩
    rw [← hs, ← hb]; exact one_copy_stays_inside a p
  · intro h
    exact ⟨route a s b, route_keeps_timetable a s b, one_copy_is_enough a s b h⟩

/-! ## Without the timetable -/

/-- A rule that does not know the timetable: who holds a copy may depend on every meeting so far, and
on nothing that is still to come. The limits below count the entries of `holders`, so a holder listed twice
counts twice. -/
structure Blind (a : Nat) where
  holders : List Meeting → List Nat
  start : ∀ w, w ∈ holders [] → w = a
  meet : ∀ u v s w, w ∈ holders ((u, v) :: s) → w ∈ holders s ∨ (w = v ∧ u ∈ holders s)

theorem Blind.inside {a : Nat} (R : Blind a) : ∀ (s : List Meeting) (b : Nat),
    b ∈ R.holders s → b ∈ reached a s
  | [], b, h => List.mem_singleton.2 (R.start b h)
  | (u, v) :: s, b, h => by
    cases R.meet u v s b h with
    | inl h => exact mem_reached_cons.2 (Or.inl (R.inside s b h))
    | inr h => exact mem_reached_cons.2 (Or.inr ⟨h.1, R.inside s u h.2⟩)

/-- Device 0 meets devices 1, 2, …, k in turn. -/
def rounds : Nat → List Meeting
  | 0 => []
  | k+1 => (0, k+1) :: rounds k

theorem rounds_reached : ∀ k j : Nat, j ∈ reached 0 (rounds k) ↔ j ≤ k
  | 0, j => by
    constructor
    · intro h; have := List.mem_singleton.1 h; omega
    · intro h; exact List.mem_singleton.2 (by omega)
  | k+1, j => by
    constructor
    · intro h
      cases mem_reached_cons.1 h with
      | inl h => have := (rounds_reached k j).1 h; omega
      | inr h => have := h.1; omega
    · intro h
      by_cases e : j = k + 1
      · exact mem_reached_cons.2 (Or.inr ⟨e, (rounds_reached k 0).2 (Nat.zero_le k)⟩)
      · exact mem_reached_cons.2 (Or.inl ((rounds_reached k j).2 (by omega)))

/-- The test: device 0 meets 1, …, k; then only device `j` meets the addressee, `k + 1`. -/
def test (k j : Nat) : List Meeting := (j, k+1) :: rounds k

theorem test_can_be_done (k j : Nat) (h : j ≤ k) : Journey 0 (test k j) (k+1) :=
  .hop _ ((forecast_iff 0 _ _).1 ((rounds_reached k j).2 h))

/-- `l` without the first `n` in it. -/
def without (n : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = n then xs else x :: without n xs

theorem without_length (n : Nat) : ∀ l : List Nat, n ∈ l → (without n l).length + 1 = l.length
  | x :: xs, h => by
    simp only [without]
    by_cases e : x = n
    · rw [if_pos e]; rfl
    · rw [if_neg e]
      cases h with
      | head => exact absurd rfl e
      | tail _ h => simp only [List.length_cons, without_length n xs h]

theorem mem_without {n i : Nat} (hi : ¬ i = n) : ∀ l : List Nat, i ∈ l → i ∈ without n l
  | x :: xs, h => by
    simp only [without]
    by_cases e : x = n
    · rw [if_pos e]
      cases h with
      | head => exact absurd e hi
      | tail _ h => exact h
    · rw [if_neg e]
      cases h with
      | head => exact List.mem_cons_self _ _
      | tail _ h => exact List.mem_cons_of_mem _ (mem_without hi xs h)

/-- `f 0 + f 1 + … + f (n-1)`. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

/-- How many of `0, …, n-1` pass. -/
def tally (p : Nat → Bool) : Nat → Nat := total (fun i => if p i = true then 1 else 0)

theorem tally_le (p : Nat → Bool) : ∀ (n : Nat) (l : List Nat),
    (∀ i, i < n → p i = true → i ∈ l) → tally p n ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | n+1, l, h => by
    show tally p n + (if p n = true then 1 else 0) ≤ l.length
    by_cases hp : p n = true
    · have hl := without_length n l (h n (Nat.lt_succ_self n) hp)
      have ih := tally_le p n (without n l) (fun i hi hpi =>
        mem_without (by omega) l (h i (by omega) hpi))
      rw [if_pos hp]; omega
    · have ih := tally_le p n l (fun i hi hpi => h i (by omega) hpi)
      rw [if_neg hp]; omega

theorem tally_gap (p : Nat → Bool) : ∀ n : Nat, tally p n < n → ∃ i, i < n ∧ ¬ p i = true
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n+1, h => by
    have h : tally p n + (if p n = true then 1 else 0) < n + 1 := h
    by_cases hp : p n = true
    · rw [if_pos hp] at h
      let ⟨i, hi, hpi⟩ := tally_gap p n (by omega)
      exact ⟨i, by omega, hpi⟩
    · exact ⟨n, Nat.lt_succ_self n, hp⟩

/-- Does the rule deliver on test `(k, j)`? -/
def delivers (R : Blind 0) (k j : Nat) : Bool := decide ((k+1) ∈ R.holders (test k j))

/-- 5. Of the `k + 1` tests, each of which could be done, a rule with at most `L` holders when the addressee
is met passes at most `L`. So with many devices about, it fails nearly all of them. -/
theorem few_tests_passed (R : Blind 0) (L k : Nat) (cap : (R.holders (rounds k)).length ≤ L) :
    tally (delivers R k) (k+1) ≤ L := by
  refine Nat.le_trans (tally_le _ (k+1) (R.holders (rounds k)) ?_) cap
  intro j _ hj
  have h : (k+1) ∈ R.holders (test k j) := of_decide_eq_true hj
  cases R.meet j (k+1) (rounds k) (k+1) h with
  | inl h => have := (rounds_reached k (k+1)).1 (R.inside _ _ h); omega
  | inr h => exact h.2

/-- 6. So no rule that works without the timetable and keeps at most `L` copies can promise delivery once
there are `L + 2` devices: some timetable of `L + 1` meetings has a chain to the addressee and the rule
misses it. -/
theorem no_promise_without_timetable (R : Blind 0) (L : Nat) (cap : (R.holders (rounds L)).length ≤ L) :
    ∃ j, j ≤ L ∧ Journey 0 (test L j) (L+1) ∧ ¬ (L+1) ∈ R.holders (test L j) := by
  let ⟨j, hj, hn⟩ := tally_gap (delivers R L) (L+1) (Nat.lt_succ_of_le (few_tests_passed R L L cap))
  exact ⟨j, by omega, test_can_be_done L j (by omega), fun h => hn (decide_eq_true h)⟩

/-- The same in one line. Keep to at most `L` copies on every timetable, without knowing what is still to come,
and there is a timetable with a way through that you miss. -/
theorem limited_copies_cannot_promise (R : Blind 0) (L : Nat) (cap : ∀ s, (R.holders s).length ≤ L) :
    ∃ s b, Journey 0 s b ∧ ¬ b ∈ R.holders s :=
  let ⟨j, _, way, miss⟩ := no_promise_without_timetable R L (cap _)
  ⟨test L j, L+1, way, miss⟩

/-! Dice make no promise either. A rule that uses dice is a list of blind rules, one for each way the dice can
fall, all equally likely. -/

/-- In how many of the falls does it deliver on test `(k, j)`? -/
def passes : List (Blind 0) → Nat → Nat → Nat
  | [], _, _ => 0
  | R :: Rs, k, j => passes Rs k j + (if delivers R k j = true then 1 else 0)

theorem total_add (f g : Nat → Nat) : ∀ n : Nat,
    total (fun i => f i + g i) n = total f n + total g n
  | 0 => rfl
  | n+1 => by simp only [total, total_add f g n]; omega

theorem total_zero : ∀ n : Nat, total (fun _ => 0) n = 0
  | 0 => rfl
  | n+1 => by simp only [total, total_zero n]

theorem passes_total (L k : Nat) : ∀ Rs : List (Blind 0),
    (∀ R, R ∈ Rs → (R.holders (rounds k)).length ≤ L) → total (passes Rs k) (k+1) ≤ L * Rs.length
  | [], _ => by
    show total (fun _ => 0) (k+1) ≤ _
    rw [total_zero]; exact Nat.zero_le _
  | R :: Rs, cap => by
    have ih := passes_total L k Rs (fun R' h => cap R' (List.mem_cons_of_mem _ h))
    have h1 := few_tests_passed R L k (cap R (List.mem_cons_self _ _))
    have e : total (passes (R :: Rs) k) (k+1) = total (passes Rs k) (k+1) + tally (delivers R k) (k+1) :=
      total_add (passes Rs k) (fun j => if delivers R k j = true then 1 else 0) (k+1)
    rw [e, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add ih h1

theorem some_small (f : Nat → Nat) (n B : Nat) : ∀ m : Nat,
    (∃ i, i < m ∧ f i * n ≤ B) ∨ m * (B + 1) ≤ total f m * n
  | 0 => Or.inr (by rw [Nat.zero_mul]; exact Nat.zero_le _)
  | m+1 => by
    cases some_small f n B m with
    | inl h => let ⟨i, hi, h⟩ := h; exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, h⟩
    | inr h =>
      by_cases c : f m * n ≤ B
      · exact Or.inl ⟨m, Nat.lt_succ_self m, c⟩
      · refine Or.inr ?_
        show (m + 1) * (B + 1) ≤ (total f m + f m) * n
        rw [Nat.succ_mul, Nat.add_mul]
        exact Nat.add_le_add h (Nat.lt_of_not_le c)

/-- 7. For any dice there is a test that could be done and that the rule passes in at most `L` out of
every `k + 1` falls. With `k` large that chance is as near to nothing as you like. -/
theorem dice_do_not_help (Rs : List (Blind 0)) (L k : Nat)
    (cap : ∀ R, R ∈ Rs → (R.holders (rounds k)).length ≤ L) :
    ∃ j, j ≤ k ∧ Journey 0 (test k j) (k+1) ∧ passes Rs k j * (k+1) ≤ L * Rs.length := by
  cases some_small (passes Rs k) (k+1) (L * Rs.length) (k+1) with
  | inl h =>
    let ⟨j, hj, h⟩ := h
    exact ⟨j, Nat.le_of_lt_succ hj, test_can_be_done k j (Nat.le_of_lt_succ hj), h⟩
  | inr h =>
    have h1 := Nat.mul_le_mul_right (k+1) (passes_total L k Rs cap)
    have h2 : (k+1) * (L * Rs.length + 1) = L * Rs.length * (k+1) + (k+1) := by
      rw [Nat.mul_succ, Nat.mul_comm]
    exfalso; omega

/-! What does work without the timetable is to copy at every meeting. The price is that everyone reached ends up
holding a copy, and nobody can say beforehand who that will be. -/

def copyAlways (a : Nat) : Blind a where
  holders := reached a
  start := fun _ h => List.mem_singleton.1 h
  meet := fun _ _ _ _ h => mem_reached_cons.1 h

/-- 8. Copying at every meeting reaches everyone who can be reached. -/
theorem copyAlways_misses_nobody (a : Nat) (s : List Meeting) (b : Nat) :
    b ∈ (copyAlways a).holders s ↔ Journey a s b := forecast_iff a s b

/-- 9. And if nothing at all is known about the timetable, it is the only way: a rule that never misses `d` must
leave a copy with every device that could have one, until `d` is reached. -/
theorem only_way {a d : Nat} (R : Blind a) (never : ∀ s, d ∈ reached a s → d ∈ R.holders s)
    (s : List Meeting) (hd : ¬ d ∈ reached a s) (u : Nat) (hu : u ∈ reached a s) : u ∈ R.holders s := by
  have h : d ∈ reached a ((u, d) :: s) := mem_reached_cons.2 (Or.inr ⟨rfl, hu⟩)
  cases R.meet u d s d (never _ h) with
  | inl h => exact absurd (R.inside s d h) hd
  | inr h => exact h.2

end Relay
